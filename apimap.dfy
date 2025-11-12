include "std.dfy"
include "api.dfy"

module APIMap {
  import API
  import Option
  import Set

  function ToAuth<Tag, Message, Signature>(tag: Tag, auth: (nat, Message, Signature)) : (nat, (Tag, Message), Signature) {
    (auth.0, (tag, auth.1), auth.2)
  }

  function {:opaque} AuthSelf<Tag, Message, Nondet>(
    auth: API.Auth<Message, Nondet>,
    msg: (Tag, Message))
    : seq<(nat, (Tag, Message), Nondet)>
  {
    seq(|auth(msg.1)|, (i: nat) requires i < |auth(msg.1)| => ToAuth(msg.0, auth(msg.1)[i]))
  }

  function Auth<Tag, Message, Nondet>(
    auth: API.Auth<(Tag, Message), Nondet>,
    authl: API.Auth<Message, Nondet>)
    : API.Auth<(Tag, Message), Nondet>
  {
    (msg: (Tag, Message)) => AuthSelf(authl, msg) + auth(msg)
  }

  datatype DefaultMap<Tag, Node, Aux> = DefaultMap(m: map<Tag, Node>, aux: Aux)
  type Zero<!Tag, Node, !Aux> = API.Zero<(Tag, Aux), Node>
  type Choice<!Tag> = set<Tag> -> Tag

  function Lookup<Tag, Node, Aux>(zero: Zero, dict: DefaultMap, tag: Tag) : Node {
    if tag in dict.m then
      dict.m[tag]
    else
      zero((tag, dict.aux))
  }

  ghost predicate {:opaque} ValidChoice<Tag(!new)>(choice: Choice) {
    forall tagset: set | |tagset| > 0 :: choice(tagset) in tagset
  }

  ghost function {:opaque} Serialize(choice: Choice, xs: set) : seq
    decreases |xs|
  {
    var x := choice(xs);
    if x in xs then
      [x] + Serialize(choice, xs - {x})
    else
      []
  }

  function {:opaque} SplitNodes<Tag, Node, Aux>(zero: Zero, nodes: seq<Option.T<DefaultMap>>, tag: Tag) : seq<Option.T<Node>> {
    seq(|nodes|, (i: nat) requires i < |nodes| => if nodes[i].Some? then Option.Some(Lookup(zero, nodes[i].v, tag)) else Option.None)
  }
    
  predicate {:opaque} InitAllAt<Tag, Node, Aux>(zero: Zero, init: API.Init<Node>, tag: Tag, nodes: seq<Option.T<DefaultMap>>) {
    init(SplitNodes(zero, nodes, tag))
  }

  predicate {:opaque} InitAllFor<Tag, Node, Aux>(zero: Zero, init: API.Init<Node>, nodes: seq<Option.T<DefaultMap>>, i: nat) {
    if i < |nodes| && nodes[i].Some? then
      var node := nodes[i].v;
      forall tag | tag in node.m :: InitAllAt(zero, init, tag, nodes)
    else
      true
  }

  predicate {:opaque} InitAll<Tag, Node, Aux>(zero: Zero, init: API.Init<Node>, nodes: seq<Option.T<DefaultMap>>) {
    forall i: nat | i < |nodes| :: InitAllFor(zero, init, nodes, i)
  }

  function Init<Tag, Node, Aux>(
    zero: Zero,
    init: API.Init<DefaultMap>,
    initl: API.Init<Node>)
    : API.Init<DefaultMap>
  {
    (nodes: seq<Option.T<DefaultMap>>) =>
      && init(nodes)
      && InitAll(zero, initl, nodes)
  }

  type Interface<!Tag, !Node, !Aux, !Message, !ArgumentM, !Nondet, InterfaceM> =
    (DefaultMap<Tag, Node, Aux>, API.Receive<(Tag, Message), ArgumentM, Nondet>) -> Option.T<InterfaceM>

  type Dispatch<!Tag, !Message, !ArgumentM, Argument, !Nondet, !InterfaceM> =
    (API.Receive<(Tag, Message), ArgumentM, Nondet>, Option.T<InterfaceM>) ->
    map<Tag, Argument>

  function {:opaque} DispatchReceive<Tag(==), Message, ArgumentM, Argument, Nondet>(
    recv: API.Receive<(Tag, Message), ArgumentM, Nondet>,
    xrecv: map<Tag, Argument>,
    ntags: set<Tag>)
    : map<Tag, API.Receive<Message, Argument, Nondet>>
  {
    if recv.Timeout? then
      map tag | tag in ntags :: API.Timeout(recv.time)
    else
      var calls := map tag | tag in xrecv :: API.Call(xrecv[tag]);
      if recv.Message? then
        calls[recv.msg.0 := API.Message(recv.src, recv.msg.1, recv.sig)]
      else
        calls
  }

  function ApplyReceiveAt<Tag, Node, Aux, Message, Argument, Nondet>(
    zero: Zero<Tag, Node, Aux>,
    run: API.Run<Node, Message, Argument, Nondet>,
    node: DefaultMap<Tag, Node, Aux>,
    mrecv: map<Tag, API.Receive<Message, Argument, Nondet>>,
    tag: Tag)
    : (Node, seq<API.Transmit<Message>>)
  {
    var nodel := if tag in node.m then node.m[tag] else zero((tag, node.aux));
    if tag in mrecv then
      run(nodel, mrecv[tag])
    else
      (nodel, [])
  }

  predicate ApplyReceiveTagOk<Tag, Node(==), Aux, Message, Argument, Nondet>(
    zero: Zero<Tag, Node, Aux>,
    run: API.Run<Node, Message, Argument, Nondet>,
    node: DefaultMap<Tag, Node, Aux>,
    aux': Aux,
    mrecv: map<Tag, API.Receive<Message, Argument, Nondet>>,
    tag: Tag)
  {
    ApplyReceiveAt(zero, run, node, mrecv, tag).0 != zero((tag, aux'))
  }
    
  function {:opaque} ApplyReceiveAll<Tag, Node(==), Aux, Message, Argument, Nondet>(
    zero: Zero<Tag, Node, Aux>,
    run: API.Run<Node, Message, Argument, Nondet>,
    node: DefaultMap<Tag, Node, Aux>,
    aux': Aux,
    mrecv: map<Tag, API.Receive<Message, Argument, Nondet>>)
    : map<Tag, Node>
  {
    var tags := node.m.Keys + mrecv.Keys;
    map tag | tag in tags && ApplyReceiveTagOk(zero, run, node, aux', mrecv, tag) :: ApplyReceiveAt(zero, run, node, mrecv, tag).0
  }

  function {:opaque} ApplyTag<Tag, Message>(tag: Tag, txs: seq<API.Transmit<Message>>) : seq<API.Transmit<(Tag, Message)>> {
    seq(|txs|, (i: nat) requires i < |txs| => API.Transmit(txs[i].dest, (tag, txs[i].msg)))
  }

  lemma ConcatContains<Tag(!new), Node, Aux, Message, Argument, Nondet>(
    zero: Zero<Tag, Node, Aux>,
    choice: Choice<Tag>,
    run: API.Run<Node, Message, Argument, Nondet>,
    node: DefaultMap<Tag, Node, Aux>,
    mrecv: map<Tag, API.Receive<Message, Argument, Nondet>>,
    tx: API.Transmit<(Tag, Message)>)

    requires ValidChoice(choice)
    requires tx.msg.0 in mrecv
    requires tx in ApplyTag(tx.msg.0, ApplyReceiveAt(zero, run, node, mrecv, tx.msg.0).1)
    ensures tx in Concat(zero, choice, run, node, mrecv)
  {
    reveal Concat();
    reveal ValidChoice();
  }

  lemma ConcatContainsReverse<Tag(!new), Node, Aux, Message, Argument, Nondet>(
    zero: Zero<Tag, Node, Aux>,
    choice: Choice<Tag>,
    run: API.Run<Node, Message, Argument, Nondet>,
    node: DefaultMap<Tag, Node, Aux>,
    mrecv: map<Tag, API.Receive<Message, Argument, Nondet>>,
    tx: API.Transmit<(Tag, Message)>)

    requires ValidChoice(choice)
    requires tx in Concat(zero, choice, run, node, mrecv)
    ensures tx.msg.0 in mrecv
    ensures tx in ApplyTag(tx.msg.0, ApplyReceiveAt(zero, run, node, mrecv, tx.msg.0).1)
  {
    reveal Concat();
    reveal ApplyTag();
  }

  function {:opaque} Concat<Tag, Node, Aux, Message, Argument, Nondet>(
    zero: Zero<Tag, Node, Aux>,
    choice: Choice<Tag>,
    run: API.Run<Node, Message, Argument, Nondet>,
    node: DefaultMap<Tag, Node, Aux>,
    mrecv: map<Tag, API.Receive<Message, Argument, Nondet>>)
    : seq<API.Transmit<(Tag, Message)>>
  {
    if |mrecv| == 0 then
      []
    else
      var tag := choice(mrecv.Keys);
      if tag !in mrecv.Keys then
        []
      else
        var mrecv' := mrecv - {tag};
        var txs := ApplyTag(tag, ApplyReceiveAt(zero, run, node, mrecv, tag).1);
        txs + Concat(zero, choice, run, node, mrecv')
  }
  
  function ApplyReceive<Tag, Node(==), Aux, Message, Argument, Nondet>(
    zero: Zero<Tag, Node, Aux>,
    choice: Choice<Tag>,
    run: API.Run<Node, Message, Argument, Nondet>,
    node: DefaultMap<Tag, Node, Aux>,
    aux': Aux,
    mrecv: map<Tag, API.Receive<Message, Argument, Nondet>>)
    : (DefaultMap<Tag, Node, Aux>, seq<API.Transmit<(Tag, Message)>>)
  {
    var nodem' := ApplyReceiveAll(zero, run, node, aux', mrecv);
    (DefaultMap(m := nodem', aux := aux'), Concat(zero, choice, run, node, mrecv))
  }

  type AuxUpdate<!Tag, !Node, !Aux, !Message, !ArgumentM, !Nondet> = (DefaultMap<Tag, Node, Aux>, API.Receive<(Tag, Message), ArgumentM, Nondet>) -> Aux

  function Run<Tag(==), Node(==), Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>(
    zero: Zero<Tag, Node, Aux>,
    choice: Choice<Tag>,
    interface: Interface<Tag, Node, Aux, Message, ArgumentM, Nondet, InterfaceM>,
    dispatch: Dispatch<Tag, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    update: AuxUpdate<Tag, Node, Aux, Message, ArgumentM, Nondet>,
    run: API.Run<Node, Message, Argument, Nondet>)
    : API.Run<DefaultMap<Tag, Node, Aux>, (Tag, Message), ArgumentM, Nondet>
  {
    (node: DefaultMap<Tag, Node, Aux>, recv: API.Receive<(Tag, Message), ArgumentM, Nondet>) =>
      var xrecv := dispatch(recv, interface(node, recv));
      var mrecv := DispatchReceive(recv, xrecv, node.m.Keys);
      var aux' := update(node, recv);
      ApplyReceive(zero, choice, run, node, aux', mrecv)
  }

  datatype Sync<!Tag, !Node, !Aux, !Message(==), !ArgumentM, !Argument, !Nondet, !InterfaceM> = Sync(
    zero: Zero<Tag, Node, Aux>,
    choice: Choice<Tag>,
    auth: API.Auth<(Tag, Message), Nondet>,
    init: API.Init<DefaultMap<Tag, Node, Aux>>,
    dispatch: Dispatch<Tag, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    update: AuxUpdate<Tag, Node, Aux, Message, ArgumentM, Nondet>)

  datatype Coupling<!Tag, !Node, !Aux, !Message(==), !ArgumentM, !Argument, !Nondet, !InterfaceM> = Coupling(
    local: API.Program<Node, Message, Argument, Nondet>,
    joint: Sync<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>)

  type ProgramT<!Tag, !Node, !Aux, !Message(==), !ArgumentM, !Nondet> = API.Program<DefaultMap<Tag, Node, Aux>, (Tag, Message), ArgumentM, Nondet>

  function Program<Tag(==), Node(==), Aux, Message(==), ArgumentM, Argument, Nondet, InterfaceM>(
    impl: Coupling,
    interface: Interface<Tag, Node, Aux, Message, ArgumentM, Nondet, InterfaceM>)
    : ProgramT<Tag, Node, Aux, Message, ArgumentM, Nondet>
  {
    API.Program(
      auth := Auth(impl.joint.auth, impl.local.auth),
      init := Init(impl.joint.zero, impl.joint.init, impl.local.init),
      run := Run(impl.joint.zero, impl.joint.choice, interface, impl.joint.dispatch, impl.joint.update, impl.local.run))
  }
}
