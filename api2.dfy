include "std.dfy"
include "api.dfy"

module API2 {
  import Copair
  import Option
  import API

  function ToAuth0<Message0, Message1, Signature>(auth: (nat, Message0, Signature)) : (nat, Copair.T<Message0, Message1>, Signature) {
    (auth.0, Copair.I0(auth.1), auth.2)
  }

  function ToAuth1<Message0, Message1, Signature>(auth: (nat, Message1, Signature)) : (nat, Copair.T<Message0, Message1>, Signature) {
    (auth.0, Copair.I1(auth.1), auth.2)
  }

  function {:opaque} AuthProductSelf<Message0, Message1, Nondet>(
    auth0: API.Auth<Message0, Nondet>,
    auth1: API.Auth<Message1, Nondet>,
    msg: Copair.T<Message0, Message1>)
    : seq<(nat, Copair.T<Message0, Message1>, Nondet)>
  {
    if msg.I0? then
      seq(|auth0(msg.0)|, (i: nat) requires i < |auth0(msg.0)| => ToAuth0(auth0(msg.0)[i]))
    else
      seq(|auth1(msg.1)|, (i: nat) requires i < |auth1(msg.1)| => ToAuth1(auth1(msg.1)[i]))
  }

  function AuthProduct<Message0, Message1, Nondet>(
    auth: API.Auth<Copair.T<Message0, Message1>, Nondet>,
    auth0: API.Auth<Message0, Nondet>,
    auth1: API.Auth<Message1, Nondet>)
    : API.Auth<Copair.T<Message0, Message1>, Nondet>
  {
    (msg: Copair.T<Message0,Message1>) => AuthProductSelf(auth0, auth1, msg) + auth(msg)
  }

  function {:opaque} SplitNodes0<Node0, Node1>(nodes: seq<Option.T<(Node0, Node1)>>) : (nodes0: seq<Option.T<Node0>>)
    ensures |nodes| == |nodes0|
  {
    seq(|nodes|, (i: nat) requires i < |nodes| => if nodes[i].Some? then Option.Some(nodes[i].v.0) else Option.None)
  }

  function {:opaque} SplitNodes1<Node0, Node1>(nodes: seq<Option.T<(Node0, Node1)>>) : (nodes1: seq<Option.T<Node1>>)
    ensures |nodes| == |nodes1|
  {
    seq(|nodes|, (i: nat) requires i < |nodes| => if nodes[i].Some? then Option.Some(nodes[i].v.1) else Option.None)
  }

  function InitProduct<Node0, Node1>(
    init: API.Init<(Node0, Node1)>,
    init0: API.Init<Node0>,
    init1: API.Init<Node1>)
    : API.Init<(Node0, Node1)>
  {
    (nodes: seq<Option.T<(Node0, Node1)>>) => init(nodes) && init0(SplitNodes0(nodes)) && init1(SplitNodes1(nodes))
  }

  type Interface<!Node0, !Node1, !Message0, !Message1, !Argument01, !Nondet, Interface01> =
    ((Node0, Node1), API.Receive<Copair.T<Message0, Message1>, Argument01, Nondet>) -> Option.T<Interface01>

  type Dispatch<!Message0, !Message1, !Argument01, Argument0, Argument1, !Nondet, !Interface01> =
    (API.Receive<Copair.T<Message0, Message1>, Argument01, Nondet>, Option.T<Interface01>) ->
    (Option.T<Argument0>, Option.T<Argument1>)

  function DispatchReceive0<Message0, Message1, Argument01, Argument0, Nondet>(
    recv: API.Receive<Copair.T<Message0, Message1>, Argument01, Nondet>,
    srecv0: Option.T<Argument0>)
    : Option.T<API.Receive<Message0, Argument0, Nondet>>
  {
    if recv.Timeout? then
      Option.Some(API.Timeout(recv.time))
    else if recv.Call? then
      if srecv0.Some? then
        Option.Some(API.Call(srecv0.v))
      else
        Option.None
    else
      assert recv.Message?;
      if recv.msg.I0? then
        Option.Some(API.Message(recv.src, recv.msg.0, recv.sig))
      else
        if srecv0.Some? then
          Option.Some(API.Call(srecv0.v))
        else
          Option.None
  }

  function DispatchReceive1<Message0, Message1, Argument01, Argument1, Nondet>(
    recv: API.Receive<Copair.T<Message0, Message1>, Argument01, Nondet>,
    srecv1: Option.T<Argument1>)
    : Option.T<API.Receive<Message1, Argument1, Nondet>>
  {
    if recv.Timeout? then
      Option.Some(API.Timeout(recv.time))
    else if recv.Call? then
      if srecv1.Some? then
        Option.Some(API.Call(srecv1.v))
      else
        Option.None
    else
      assert recv.Message?;
      if recv.msg.I1? then
        Option.Some(API.Message(recv.src, recv.msg.1, recv.sig))
      else
        if srecv1.Some? then
          Option.Some(API.Call(srecv1.v))
        else
          Option.None
  }

  function RunProduct<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>(
    interface: Interface<Node0, Node1, Message0, Message1, Argument01, Nondet, Interface01>,
    dispatch: Dispatch<Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    run0: API.Run<Node0, Message0, Argument0, Nondet>,
    run1: API.Run<Node1, Message1, Argument1, Nondet>)
    : API.Run<(Node0, Node1), Copair.T<Message0, Message1>, Argument01, Nondet>
  {
    (node: (Node0, Node1), recv: API.Receive<Copair.T<Message0, Message1>, Argument01, Nondet>) =>
      var (xrecv0, xrecv1) := dispatch(recv, interface(node, recv));
      var srecv0 := DispatchReceive0(recv, xrecv0);
      var srecv1 := DispatchReceive1(recv, xrecv1);
      var res0 := if srecv0.Some? then run0(node.0, srecv0.v) else (node.0, []);
      var res1 := if srecv1.Some? then run1(node.1, srecv1.v) else (node.1, []);
      var txs0 := seq(|res0.1|, (i:nat) requires i < |res0.1| => API.Transmit(res0.1[i].dest, Copair.I0(res0.1[i].msg)));
      var txs1 := seq(|res1.1|, (i:nat) requires i < |res1.1| => API.Transmit(res1.1[i].dest, Copair.I1(res1.1[i].msg)));
      ((res0.0, res1.0), txs0 + txs1)
  }

  datatype Sync<!Node0, !Node1, !Message0, !Message1, !Argument01, Argument0, Argument1, !Nondet, !Interface> = Sync(
    auth: API.Auth<Copair.T<Message0, Message1>, Nondet>,
    init: API.Init<(Node0, Node1)>,
    dispatch: Dispatch<Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface>)

  datatype Coupling<!Node0, !Node1, !Message0, !Message1, !Argument01, !Argument0, !Argument1, !Nondet, !Interface> = Coupling(
    0: API.Program<Node0, Message0, Argument0, Nondet>,
    1: API.Program<Node1, Message1, Argument1, Nondet>,
    joint: Sync<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface>)

  type ProgramT<!Node0, !Node1, !Message0, !Message1, !Argument01, !Nondet> = API.Program<(Node0, Node1), Copair.T<Message0, Message1>, Argument01, Nondet>

  function Program<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>(
    impl: Coupling,
    interface: Interface<Node0, Node1, Message0, Message1, Argument01, Nondet, Interface01>)
    : ProgramT<Node0, Node1, Message0, Message1, Argument01, Nondet>
  {
    API.Program(
      auth := AuthProduct(impl.joint.auth, impl.0.auth, impl.1.auth),
      init := InitProduct(impl.joint.init, impl.0.init, impl.1.init),
      run := RunProduct(interface, impl.joint.dispatch, impl.0.run, impl.1.run))
  }
}
