package pbft

import (
	"crypto/ed25519"
	"encoding/json"
	"fmt"
	"testing"
	"time"

	"pbft/ByzantineBroadcastRequestImplementation"

	apiMod "pbft/API"
	execMod "pbft/ByzantineBroadcastProtocolImplementation"
	optionMod "pbft/Option"
	dafny "pbft/dafny"
)

var option = optionMod.Companion_T_
var exec = execMod.Companion_Default___
// var params = execMod.Companion_Parameters_
var receive = apiMod.Companion_Receive_

const duration = time.Second
const numNodes = 4

func setup(honest [numNodes]bool, indicator *interface{}, client int, leader int, duration int) [numNodes]*dafny.Tuple {
	var nodes [numNodes]*dafny.Tuple

	init := func(i dafny.Int) interface{} { return honest[i.Int()] }
	dhonest := dafny.SeqCreate(numNodes, init)

	dclient := dafny.IntOf(client)
	dleader := dafny.IntOf(leader)
	dduration := dafny.IntOf(duration)

	// callback := func(val interface{}) bool {
	// 	*indicator = val
	// 	return true
	// }

	params := exec.NewParameters(dhonest, dclient, dleader, dduration)

	// if !exec.Check(params) {
	// 	fmt.Printf("bad parameters %v\n", params)
	// 	panic("abort: bad parameters")
	// }

	dres := exec.SampleGlobal(params)
	for i := uint32(0); i < dres.Cardinality(); i++ {
		item := dres.Select(i)
		if item.(optionMod.T).Is_Some() {
			obj := exec.NewNode(item.(optionMod.T).Dtor_v().(ByzantineBroadcastRequestImplementation.NodeParameters))
			nodes[i] = &obj
		}
	}

	return nodes
}

type Transmission struct {
	// tx  apiMod.Transmit
	msg  interface{}
	sig  interface{}
	src  int
	dest int
}

// precondition: nodes[i] != nil
func DeliverNode(prog apiMod.Program, pubkeys []ed25519.PublicKey, privkey ed25519.PrivateKey, t time.Duration, nodes []*dafny.Tuple, i int, recv apiMod.Receive, nqueue []Transmission) []Transmission {
	update := prog.Dtor_run()
	node := *nodes[i]

	// TODO: need to do signature verification at this point using prog.Dtor_auth()!
	auth := prog.Dtor_auth()
	if recv.Is_Message() {
		// ok := ed25519.Verify(pubkeys[src.(dafny.Int).Int()], recv.Dtor_msg(), recv.Dtor_sig())
		// if !ok {
		// 	fmt.Printf("error: sig failure from %v: %v with %v\n", src, msg, sig)
		// 	return
		// 	// panic("could not verify signature")
		// }

		sub := auth(recv.Dtor_msg())
		for i := uint32(0); i < sub.Cardinality(); i++ {
			item := sub.Select(i).(dafny.Tuple)
			src := *item.Index(dafny.IntOf(0))
			msg := *item.Index(dafny.IntOf(1))
			sig := *item.Index(dafny.IntOf(2))

			data, err := json.Marshal(msg)
			if err != nil {
				panic("could not encode payload for verification")
			}

			ok := ed25519.Verify(pubkeys[src.(dafny.Int).Int()], data, sig.([]byte))
			if !ok {
				fmt.Printf("error: sig failure from %v: %v with %v\n", src, data, sig)
				panic("could not verify signature")
			}
		}
	}

	res := update(node, recv)
	newnode, ok := (*res.Index(dafny.IntOf(0))).(dafny.Tuple)
	if !ok {
		panic("could not cast")
	}
	nodes[i] = &newnode

	// val := nodes[i].Dtor_val().(byzrbc.Node)
	// recv := recvF.Create_Receive_(evt)
	// res := broadcast.NodeUpdate(val, recv)
	// node := (*res.Index(dafny.IntOf(0))).(byzrbc.Node)
	// nodes[i] = optionF.Create_Some_(node)

	txs := (*res.Index(dafny.IntOf(1))).(dafny.Sequence)
	// fmt.Println(i, itx, "->", txs.Len())
	for j := uint32(0); j < txs.Cardinality(); j++ {
		otx := txs.Select(j).(apiMod.Transmit)
		msg := otx.Dtor_msg()
		dest := otx.Dtor_dest().Int()
		// fmt.Println("[", t, "]", i, otx)
		// nqueue = append(nqueue, Transmission{tx: otx, src: i})
		data, err := json.Marshal(msg)
		if err != nil {
			panic("could not encode payload for signing")
		}
		nqueue = append(nqueue, Transmission{msg: msg, dest: dest, src: i, sig: ed25519.Sign(privkey, data)})
	}

	return nqueue
}

// precondition: nodes[i] != nil
func oneround(prog apiMod.Program, pubkeys []ed25519.PublicKey, privkeys []ed25519.PrivateKey, t time.Duration, i int, nodes []*dafny.Tuple, dqueue []Transmission, nqueue []Transmission) []Transmission {
	for _, itx := range dqueue {
		// dest := itx.tx.Dtor_dest().Int()
		dest := itx.dest
		if dest != i {
			continue
		}
		recv := receive.Create_Message_(dafny.IntOf(itx.src), itx.msg, itx.sig)
		nqueue = DeliverNode(prog, pubkeys, privkeys[i], t, nodes[:], i, recv, nqueue)
	}

	crecv := receive.Create_Call_(42)
	nqueue = DeliverNode(prog, pubkeys, privkeys[i], t, nodes[:], i, crecv, nqueue)

	// TODO remove int(t) cast later
	// evt := timeoutF.Create_TimeoutEvent_(dafny.IntOf(i), dafny.IntOf(int(t)))
	fmt.Println(i, "t =", t)
	recv := receive.Create_Timeout_(dafny.IntOf(int(t)))
	nqueue = DeliverNode(prog, pubkeys, privkeys[i], t, nodes[:], i, recv, nqueue)
	return nqueue
}

const iters = 20
const delta = time.Second / 4

// const portoff = 50000

func local(prog apiMod.Program, pubkeys []ed25519.PublicKey, privkeys []ed25519.PrivateKey, indicator *interface{}, nodes []*dafny.Tuple) {
	var dqueue []Transmission
	var nqueue []Transmission
	for k := 0; k < iters; k++ {
		t := time.Duration(k) * delta
		for i := 0; i < numNodes; i++ {
			if nodes[i] != nil {
				old := *indicator
				nqueue = oneround(prog, pubkeys, privkeys, t, i, nodes[:], dqueue, nqueue)

				if old == nil && *indicator != nil {
					fmt.Printf("................ received val %+v\n", *indicator)
				}
			}
		}

		for _, tx := range nqueue {
			fmt.Println(tx.src, tx.dest, tx.msg)
			// enc, err := json.Marshal(tx.Stage(tx.src, privkeys[tx.src]))
			// if err != nil {
			// 	panic(err)
			// }
			// fmt.Println(string(enc))
		}

		temp := dqueue
		dqueue = nqueue
		nqueue = temp[:0]
	}
}

func TestNoNetwork(t *testing.T) {
	var honest [numNodes]bool
	honest[0] = true
	honest[1] = true
	honest[2] = false
	honest[3] = true

	leader := 1
	client := 3

	pubkeys := make([]ed25519.PublicKey, numNodes)
	privkeys := make([]ed25519.PrivateKey, numNodes)
	for i := range pubkeys {
		pub, priv, err := ed25519.GenerateKey(nil)
		if err != nil {
			panic(err)
		}
		pubkeys[i] = pub
		privkeys[i] = priv
	}

	var mem interface{} = nil
	indicator := &mem
	nodes := setup(honest, indicator, client, leader, int(duration))

	init := func(i dafny.Int) interface{} { return honest[i.Int()] }
	dhonest := dafny.SeqCreate(numNodes, init)
	dclient := dafny.IntOf(client)
	dleader := dafny.IntOf(leader)
	dduration := dafny.IntOf(int(duration))

	callback := func(val interface{}) bool {
		*indicator = val
		return true
	}

	params := exec.NewParameters(dhonest, dclient, dleader, dduration)
	prog := exec.Program(callback, params)
	local(prog, pubkeys, privkeys, indicator, nodes[:])

	t.Logf("test result %v\n", *indicator)

	if *indicator == nil {
		panic("got nil test result!")
	}
}
