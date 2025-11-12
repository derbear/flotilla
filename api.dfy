include "std.dfy"
include "codec.dfy"

module API {
  import Codec
  import Option

  datatype Receive<Message, Argument, Signature> =
    | Timeout(time: nat)
    | Call(arg: Argument)
    | Message(src: nat, msg: Message, sig: Signature)

  datatype Transmit<Message> = Transmit(dest: nat, msg: Message)

  type Run<!Node, !Message, !Argument, !Signature> = (Node, Receive<Message, Argument, Signature>) -> (Node, seq<Transmit<Message>>)

  type Init<!Node> = seq<Option.T<Node>> -> bool

  predicate EmptyInit<Node>(x: seq<Option.T<Node>>) {
    true
  }

  type Auth<!Message, !Signature> = Message -> seq<(nat, Message, Signature)>

  function EmptyAuth<Message, Signature>(x: Message) : seq<(nat, Message, Signature)> {
    []
  }

  datatype Program<!Node, !Message, !Argument, !Signature> = Program(
    auth: Auth<Message, Signature>,
    init: Init<Node>,
    run: Run<Node, Message, Argument, Signature>)

  function AuthWithCodec<Message, Signature>(codec: Codec.Codec<Message>, auth: Auth<Message, Signature>) : Auth<seq<Codec.byte>, Signature> {
    (msgdata: seq<Codec.byte>) =>
      var msg := codec.dec(msgdata).0;
      var subs := auth(msg);
      seq(|subs|, (i: nat) requires i < |subs| => (subs[i].0, codec.enc(subs[i].1), subs[i].2))
  }

  function ReceiveWithCodec<Message, Argument, Signature>(codec: Codec.Codec<Message>, recv: Receive<seq<Codec.byte>, Argument, Signature>) : Receive<Message, Argument, Signature> {
    if recv.Timeout? then
      Timeout(recv.time)
    else if recv.Call? then
      Call(recv.arg)
    else
      Message(recv.src, codec.dec(recv.msg).0, recv.sig)
  }

  function RunWithCodec<Node, Message, Argument, Signature>(codec: Codec.Codec<Message>, run: Run<Node, Message, Argument, Signature>) : Run<Node, seq<Codec.byte>, Argument, Signature> {
    (node0: Node, recv: Receive<seq<Codec.byte>, Argument, Signature>) =>
      // note: fixed liveness bug: must check that decoder output is canonical!
      if recv.Message? && !Codec.Canonical(codec, recv.msg) then
        (node0, [])
      else
        var recv' := ReceiveWithCodec(codec, recv);
        var (node, txs') := run(node0, recv');
        var txs := seq(|txs'|, (i: nat) requires i < |txs'| => Transmit(txs'[i].dest, codec.enc(txs'[i].msg)));
        (node, txs)
  }

  function ProgramWithCodec<Node, Message, Argument, Signature>(codec: Codec.Codec<Message>, prog: Program) : Program<Node, seq<Codec.byte>, Argument, Signature> {
    Program(AuthWithCodec(codec, prog.auth), prog.init, RunWithCodec(codec, prog.run))
  }

  type Zero<!Parameters, Node> = Parameters -> Node

  function {:opaque} Instantiate<Parameters, Node>(zero: Zero, params: seq<Option.T<Parameters>>) : seq<Option.T<Node>> {
    seq(|params|, (i: nat) requires i < |params| => if params[i].Some? then Option.Some(zero(params[i].v)) else Option.None)
  }
}
