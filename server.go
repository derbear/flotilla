package main

import (
	"crypto/ed25519"
	"encoding/json"
	"flag"
	"fmt"
	"math/rand" // note: unsuited for production use!
	"net"
	"os"
	"runtime/pprof"
	"time"

	"pbft/ByzantineBroadcastRequestImplementation"

	apiMod "pbft/API"
	execMod "pbft/ByzantineBroadcastProtocolImplementation"
	codecsMod "pbft/Codecs"
	optionMod "pbft/Option"
	sharedMod "pbft/SharedCode"
	dafny "pbft/dafny"
)

const chatty = false

const startupDelay = 1 * time.Second
const leader = 0
const duration = 1 * time.Second
const delta = 250 * time.Millisecond

var codecs = codecsMod.Companion_Default___
var shared = sharedMod.Companion_AuxCodec_
var api = apiMod.Companion_Default___
var exec = execMod.Companion_Default___
var receive = apiMod.Companion_Receive_

var timeoutFlag = flag.Int("timeout", 0, "if nonzero, always timeout after this many seconds")
var portFlag = flag.Int("port", -1, "base local port number")
var fFlag = flag.Int("f", -1, "number of faults")
var idFlag = flag.Int("id", -1, "node ID")

var clientValFlag = flag.Int("val", 42, "propose this value as a client (default 42)")
var corruptValFlag = flag.Int("corrupt", 0, "if nonzero, corrupt client value in votes with this one")

var filterCommit0Flag = flag.Bool("filterc0", false, "if set, filter commit messages from view 0")

// var addrFlag = flag.String("addr", "", "listen on this address")

type Transmission struct {
	Msg  []byte
	Sig  []byte
	Src  int
	Dest int
}

type UnpackedMessageType int

const (
	request UnpackedMessageType = iota
	response
	preprepare
	prepare
	commit
	viewchange
	unknown
)

func (umt UnpackedMessageType) String() string {
	switch umt {
	case request:
		return "request"
	case response:
		return "response"
	case preprepare:
		return "preprepare"
	case prepare:
		return "prepare"
	case commit:
		return "commit"
	case viewchange:
		return "viewchange"
	default:
		return "unknown"
	}
}

type UnpackedMessage struct {
	msgtype UnpackedMessageType
	view    int
	payload int
}

// TODO this is a heuristic; should implement in Dafny
func Unpack(msg []byte) UnpackedMessage {
	if len(msg) == 2 {
		return UnpackedMessage{msgtype: response, payload: int(msg[1])}
	} else if len(msg) == 4 {
		return UnpackedMessage{msgtype: request, payload: int(msg[3])}
	} else if len(msg) > 8 && msg[5] == 1 && msg[6] == 0 {
		// [0 1 2 0 0 1 0 0 42]
		// [0 1 2 0 1 1 0 1 6 0 0 1 0 1 1 42 1 1 0 1 1 1 2 0 64 144 84 67 44 141]
		//  0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 15

		if msg[7] == 0 {
			return UnpackedMessage{msgtype: preprepare, view: int(msg[4]), payload: int(msg[8])}
		} else if msg[7] == 1 && len(msg) > 15 {
			return UnpackedMessage{msgtype: preprepare, view: int(msg[4]), payload: int(msg[15])}
		} else {
			return UnpackedMessage{msgtype: unknown, view: -1} // TODO view
		}
	} else if len(msg) > 9 && msg[5] == 1 && msg[6] == 1 && msg[7] == 0 && msg[8] == 0 {
		// [0 1 2 0 0 1 1 0 0 1 42]
		// [0 1 2 0 2 1 1 0 0 0]
		//  0 1 2 3 4 5 6 7 8 9 10
		if len(msg) > 10 {
			return UnpackedMessage{msgtype: prepare, view: int(msg[4]), payload: int(msg[10])}
		} else {
			return UnpackedMessage{msgtype: prepare, view: int(msg[4]), payload: 0}
		}
	} else if len(msg) > 8 && msg[5] == 1 && msg[6] == 1 && msg[7] == 1 {
		// [0 1 2 0 0 1 1 1 1 42]
		// [0 1 2 0 1 1 1 1 1 42]
		// [0 1 2 0 2 1 1 1 0]
		//  0 1 2 3 4 5 6 7 8  9
		if len(msg) > 9 {
			return UnpackedMessage{msgtype: commit, view: int(msg[4]), payload: int(msg[9])}
		} else {
			return UnpackedMessage{msgtype: commit, view: int(msg[4]), payload: 0}
		}
	} else if len(msg) >= 16 {
		// [0 1 2 0 0 1 1 0 1 1 3 0 0 1 0 1 42 1 1 4 1 64 168 81 76 201 201 79 186 57]...
		//  0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 16
		return UnpackedMessage{msgtype: viewchange, view: int(msg[4]), payload: int(msg[16])}
	} else {
		// [0 1 2 0 0 1 1 0 1 1 3 0 0 1 0 1 42 1 1 4 1 64 168 81 76 201 201 79 186 57]...
		return UnpackedMessage{msgtype: unknown, view: -1} // TODO view
	}
}

func serve(prog apiMod.Program, addrbook []string, pubkeys []ed25519.PublicKey, id int, port int) chan Transmission {
	inch := make(chan Transmission)
	auth := prog.Dtor_auth()

	go func() {
		fmt.Printf("node%d: listening for TCP conns at %s\n", *idFlag, addrbook[id])

		ln, err := net.Listen("tcp", addrbook[id])
		if err != nil {
			panic(err)
		}
		defer ln.Close()

		for {
			conn, err := ln.Accept()
			if err != nil {
				panic(err)
			}

			go func(conn net.Conn) {
				defer conn.Close()
				dec := json.NewDecoder(conn)

				// fmt.Println("conn", conn)

			Top:
				for {
					var tx Transmission
					err := dec.Decode(&tx)
					if err != nil {
						fmt.Printf("serve loop err: %v\n", err)
						return
					}
					if chatty {
						fmt.Println("got msg", tx)
					}

					// note: bug found where main msg not verified
					src := tx.Src
					msg := tx.Msg
					sig := tx.Sig
					if src >= len(pubkeys) {
						fmt.Printf("error: bad src: %d >= %d\n", src, len(pubkeys))
						return
					}

					ok := ed25519.Verify(pubkeys[src], msg, sig)
					if !ok {
						fmt.Printf("error: sig failure from %v: %v with %v\n", src, msg, sig)
						continue Top
						// return
					}

					sub := auth(dafny.SeqOfBytes(tx.Msg))
					for i := uint32(0); i < sub.Cardinality(); i++ {
						item := sub.Select(i).(dafny.Tuple)
						src := (*item.Index(dafny.IntOf(0))).(dafny.Int).Int()
						msg := dafny.ToByteArray((*item.Index(dafny.IntOf(1))).(dafny.Sequence))
						sig := dafny.ToByteArray((*item.Index(dafny.IntOf(2))).(dafny.Sequence))

						if src >= len(pubkeys) {
							fmt.Printf("error: bad src: %d >= %d\n", src, len(pubkeys))
							return
						}

						ok := ed25519.Verify(pubkeys[src], msg, sig)
						if !ok {
							fmt.Printf("error: sig failure from %v: %v with %v\n", src, msg, sig)
							continue Top
							// return
						}
					}

					unpacked := Unpack(tx.Msg)
					// if len(tx.Msg) > 30 {
					// 	fmt.Printf("%v...\n", tx.Msg[:30])
					// } else {
					// 	fmt.Printf("%v\n", tx.Msg)
					// }
					// fmt.Printf("%v -> %+v\n", tx.Src, unpacked)

					if *filterCommit0Flag && unpacked.msgtype == commit && unpacked.view == 0 {
						// pass
					} else {
						inch <- tx
					}
				}

			}(conn)
		}
	}()

	return inch
}

var result chan interface{}

func notify(val interface{}) bool {
	result <- val
	return true
}

func run(prog apiMod.Program, id int, privkey ed25519.PrivateKey, ich chan Transmission, outconns []net.Conn) {
	client := len(outconns) - 1

	update := prog.Dtor_run()

	init := func(i dafny.Int) interface{} { return true }
	dhonest := dafny.SeqCreate(uint32(len(outconns)), init)
	dclient := dafny.IntOf(client)
	dleader := dafny.IntOf(leader)
	dduration := dafny.IntOf(int(duration))
	params := exec.NewParameters(dhonest, dclient, dleader, dduration)
	// if !exec.Check(params) {
	// 	fmt.Printf("bad parameters %v\n", params)
	// 	panic("abort: bad parameters")
	// }

	nodes := make([]*dafny.Tuple, len(outconns))
	dres := exec.SampleGlobal(params)
	for i := uint32(0); i < dres.Cardinality(); i++ {
		item := dres.Select(i)
		if item.(optionMod.T).Is_Some() {
			obj := exec.NewNode(item.(optionMod.T).Dtor_v().(ByzantineBroadcastRequestImplementation.NodeParameters))
			nodes[i] = &obj
		}
	}
	if nodes[id] == nil {
		fmt.Printf("faulty node %d exiting (params %v)\n", id, params)
		os.Exit(0)
	}
	node := *nodes[id]

	first := true
	start := time.Now()
	for {
		var recv apiMod.Receive

		if first {
			recv = receive.Create_Call_(dafny.IntOf(*clientValFlag))
			first = false
		} else {
			timeout := time.After(delta)
			select {
			case <-timeout:
				offset := time.Now().Sub(start)
				if chatty {
					fmt.Println("<-", id, "timeout", offset)
				}
				recv = receive.Create_Timeout_(dafny.IntOf(int(offset)))
			case tx, ok := <-ich:
				if !ok {
					return
				}
				if chatty {
					fmt.Println("<-", id, "message", tx.Src, tx.Msg)
				}
				recv = receive.Create_Message_(dafny.IntOf(tx.Src), dafny.SeqOfBytes(tx.Msg), dafny.SeqOfBytes(tx.Sig))
			}
		}
		res := update(node, recv)

		node = (*res.Index(dafny.IntOf(0))).(dafny.Tuple)
		txs := (*res.Index(dafny.IntOf(1))).(dafny.Sequence)

		for j := uint32(0); j < txs.Cardinality(); j++ {
			otx := txs.Select(j).(apiMod.Transmit)
			data := dafny.ToByteArray(otx.Dtor_msg().(dafny.Sequence))
			dest := otx.Dtor_dest().Int()

			unpacked := Unpack(data)

			if *corruptValFlag != 0 {
				corrupted := false
				corrupt := byte(*corruptValFlag)
				if unpacked.payload == *clientValFlag {
					if unpacked.msgtype == request {
						data[3] = corrupt
						corrupted = true
					} else if unpacked.msgtype == response {
						data[1] = corrupt
						corrupted = true
					} else if unpacked.msgtype == preprepare {
						if data[7] == 0 {
							data[8] = corrupt
							corrupted = true
						} else if data[7] == 1 && len(data) > 15 {
							data[15] = corrupt
							corrupted = true
						}
					} else if unpacked.msgtype == prepare {
						data[10] = corrupt
						corrupted = true
					} else if unpacked.msgtype == commit {
						data[9] = corrupt
						corrupted = true
					} else if unpacked.msgtype == viewchange {
						data[16] = corrupt
						corrupted = true
					}
				}


				if unpacked.msgtype == preprepare && !corrupted {
					// corrupt entire message
					for i := range data {
						if data[i] == byte(*clientValFlag) {
							data[i] = corrupt
						}
					}
				}

			}

			// // if len(tx.Msg) > 30 {
			// // 	fmt.Printf("%v...\n", tx.Msg[:30])
			// // } else {
			// // 	fmt.Printf("%v\n", tx.Msg)
			// // }
			// fmt.Printf("%+v -> %+v\n", unpacked, Unpack(data))

			go func() {
				tx := Transmission{Msg: data, Dest: dest, Src: id, Sig: ed25519.Sign(privkey, data)}
				if dest == id {
					ich <- tx
					return
				}

				if dest >= len(outconns) {
					fmt.Printf("note: dropped msg to dest %d >= %d\n", dest, len(outconns))
					return
				}

				enc := json.NewEncoder(outconns[dest])
				err := enc.Encode(&tx)
				if err != nil {
					panic(err)
				}

			}()
		}
	}
}

func main() {
	flag.Parse()

	if *portFlag < 0 {
		fmt.Println("port:", *portFlag)
		panic("missing/negative port number!")
	}
	if *idFlag < 0 {
		fmt.Println("id:", *idFlag)
		panic("missing/negative node ID!")
	}
	if *fFlag <= 0 {
		fmt.Println("f:", *fFlag)
		panic("missing/nonpositive number of faults!")
	}
	N := 3*(*fFlag) + 1

	if *idFlag >= N {
		fmt.Println("id:", *idFlag, "N:", N)
		panic("ID out of range!")
	}

	port := *portFlag + *idFlag
	addr := fmt.Sprintf(":%d", port)
	addrbook := make([]string, N)
	for i := 0; i < N; i++ {
		addrbook[i] = fmt.Sprintf(":%d", *portFlag+i)
	}

	fmt.Printf("node%d: running %s on addr ':%s' with timeout=%d, peers: %v\n", *idFlag, os.Args[0], addr, *timeoutFlag, addrbook)

	pubkeys := make([]ed25519.PublicKey, N)
	privkeys := make([]ed25519.PrivateKey, N)
	rand := rand.New(rand.NewSource(0))
	for i := range pubkeys {
		pub, priv, err := ed25519.GenerateKey(rand)
		if err != nil {
			panic(err)
		}
		pubkeys[i] = pub
		privkeys[i] = priv
	}
	fmt.Printf("node%d: finished keygen\n", *idFlag)

	result = make(chan interface{}, 1)

	numcodec := codecs.Nat()
	sigcodec := codecs.Blob()
	codec := shared.Create_AuxCodec_(numcodec, sigcodec)

	client := N - 1

	init := func(i dafny.Int) interface{} { return true }
	dhonest := dafny.SeqCreate(uint32(N), init)
	dclient := dafny.IntOf(client)
	dleader := dafny.IntOf(leader)
	dduration := dafny.IntOf(int(duration))

	params := exec.NewParameters(dhonest, dclient, dleader, dduration)
	prog0 := exec.Program(notify, params)
	prog := api.ProgramWithCodec(exec.MessageCodec(codec), prog0)
	ich := serve(prog, addrbook, pubkeys, *idFlag, port)

	fmt.Printf("node%d: main goroutine sleeping for %v\n", *idFlag, startupDelay)
	time.Sleep(startupDelay)

	outconns := make([]net.Conn, len(addrbook))
	for i := range addrbook {
		if i == *idFlag {
			// do not dial self
			continue
		}
		addr := addrbook[i]

		conn, err := net.Dial("tcp", addr)
		if err != nil {
			panic(err)
		}
		fmt.Printf("node%d: successfully dialed %v\n", *idFlag, addr)
		defer conn.Close()
		outconns[i] = conn
	}
	fmt.Printf("node%d: finished setup\n", *idFlag)

	pfname := fmt.Sprintf("bench/node%d.prof", *idFlag)
	f, err := os.Create(pfname)
	if err != nil {
		fmt.Println("failed to create profile output file", pfname)
		panic("could not create profile output file")
	}
	pprof.StartCPUProfile(f)
	defer pprof.StopCPUProfile()

	privkey := privkeys[*idFlag]
	start := time.Now()
	go run(prog, *idFlag, privkey, ich, outconns)

	var delta time.Duration
	go func() {
		val := <-result
		delta = time.Since(start)
		println(delta)
		fmt.Printf("node%d: obtained val %v after delta %v\n", *idFlag, val, delta)
	}()

	mainDelay := time.Second * time.Duration(*timeoutFlag)
	time.Sleep(mainDelay)
	fmt.Printf("node%d: exiting given unconditional timeout after %v\n", *idFlag, mainDelay)
}
