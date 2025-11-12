include "std.dfy"
include "api.dfy"
include "apimap.dfy"
include "net.dfy"
include "label.dfy"
include "specop.dfy"

module VirtualAPIMap {
  import Option
  import Set
  import InfiniteMap

  import API
  import APIMap

  type Map<!Tag, Node> = imap<Tag, Node>

  function {:opaque} SplitNodes<Tag, Node>(tag: Tag, nodes: seq<Option.T<Map>>) : (res: seq<Option.T<Node>>)
    ensures |nodes| == |res|
  {
    seq(|nodes|, (i: nat) requires i < |nodes| =>
      if nodes[i].Some? && tag in nodes[i].v then
        Option.Some(nodes[i].v[tag])
      else
        Option.None)
  }

  predicate {:opaque} TagInAll<Tag, Node>(tag: Tag, nodes: seq<Option.T<Map>>) {
    forall i: nat | i < |nodes| && nodes[i].Some? :: tag in nodes[i].v
  }

  ghost predicate {:opaque} InitAll<Tag(!new), Node>(init: API.Init<Node>, nodes: seq<Option.T<Map>>) {
    forall tag: Tag ::
      && TagInAll(tag, nodes)
      && init(SplitNodes(tag, nodes))
  }

  ghost function Init<Tag(!new), Node>(
    init: API.Init<Map>,
    initl: API.Init<Node>)
    : API.Init<Map>
  {
    (nodes: seq<Option.T<Map>>) =>
      && init(nodes)
      && InitAll(initl, nodes)
  }

  ghost function {:opaque} DispatchReceive<Tag(!new), Node, Message, ArgumentM, Argument, Nondet, InterfaceM>(
    interface: Interface<Tag, Node, Message, ArgumentM, Nondet, InterfaceM>,
    dispatch: APIMap.Dispatch<Tag, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    run: API.Run<Node, Message, Argument, Nondet>,
    node: Map<Tag, Node>,
    recv: API.Receive<(Tag, Message), ArgumentM, Nondet>)
    : imap<Tag, (Node, seq<API.Transmit<Message>>)>
  {
    if forall tag :: tag in node then
      if recv.Timeout? then
        imap tag :: run(node[tag], API.Timeout(recv.time))
      else
        var xrecv := dispatch(recv, interface(node, recv));
        var mcall := imap tag ::
          if recv.Message? && tag == recv.msg.0 then
            run(node[tag], API.Message(recv.src, recv.msg.1, recv.sig))
          else if tag in xrecv then
            run(node[tag], API.Call(xrecv[tag]))
          else
            (node[tag], []);

        mcall
    else
      imap[]
  }

  ghost predicate {:opaque} FiniteTimeoutReceivesFor<Tag(!new), Node, Message, Argument, Nondet>(
    run: API.Run<Node, Message, Argument, Nondet>,
    node: Map<Tag, Node>)
  {
    forall time :: FiniteTimeoutReceivesAt(run, node, time)
  }

  ghost predicate FiniteTimeoutReceivesAt<Tag(!new), Node, Message, Argument, Nondet>(
    run: API.Run<Node, Message, Argument, Nondet>,
    node: Map<Tag, Node>,
    time: nat)
  {
    (forall tag :: tag in node)
    ==>
    var txs := imap tag :: |run(node[tag], API.Timeout(time)).1| > 0;
    exists repr :: InfiniteMap.FiniteRepresentation(txs, repr)
  }

  ghost function {:opaque} TransmitMap<Tag(!new), Node, Transmit>(txs: imap<Tag, (Node, seq<Transmit>)>) : imap<Tag, bool> {
    imap tag | tag in txs :: |txs[tag].1| > 0
  }

  lemma DispatchReceiveFinite<Tag(!new), Node, Message, ArgumentM, Argument, Nondet, InterfaceM>(
    interface: Interface<Tag, Node, Message, ArgumentM, Nondet, InterfaceM>,
    dispatch: APIMap.Dispatch<Tag, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    run: API.Run<Node, Message, Argument, Nondet>,
    node: Map<Tag, Node>,
    recv: API.Receive<(Tag, Message), ArgumentM, Nondet>)

    requires FiniteTimeoutReceivesFor(run, node)
    requires TransmitMap(DispatchReceive(interface, dispatch, run, node, recv)) != imap[]
    ensures exists repr :: InfiniteMap.FiniteRepresentation(TransmitMap(DispatchReceive(interface, dispatch, run, node, recv)), repr)
  {
    reveal TransmitMap();
    reveal DispatchReceive();
    reveal InfiniteMap.FiniteRepresentation();

    var txs := TransmitMap(DispatchReceive(interface, dispatch, run, node, recv));
    var xrecv := dispatch(recv, interface(node, recv));
    if forall tag :: tag in node {
      if recv.Timeout? {
        assert FiniteTimeoutReceivesAt(run, node, recv.time) by {
          reveal FiniteTimeoutReceivesFor();
        }
        var txs' := imap tag :: |run(node[tag], API.Timeout(recv.time)).1| > 0;
        assert exists repr :: InfiniteMap.FiniteRepresentation(txs', repr);
        var repr :| InfiniteMap.FiniteRepresentation(txs', repr);
        assert InfiniteMap.FiniteRepresentation(txs, repr);
      } else if recv.Message? {
        var repr0 := set tag | tag in xrecv && tag != recv.msg.0 && |run(node[tag], API.Call(xrecv[tag])).1| > 0;
        var repr1 := set tag | tag == recv.msg.0 && |run(node[tag], API.Message(recv.src, recv.msg.1, recv.sig)).1| > 0;
        var repr := repr0 + repr1;
        assert InfiniteMap.FiniteRepresentation(txs, repr);
      } else {
        assert recv.Call?;
        var repr := set tag | tag in xrecv && |run(node[tag], API.Call(xrecv[tag])).1| > 0;
        assert InfiniteMap.FiniteRepresentation(txs, repr);
      }
    }
  }

  ghost function {:opaque} AsNode<Tag, Node, Message>(up: imap<Tag, (Node, seq<API.Transmit<Message>>)>) : Map<Tag, Node> {
    imap t | t in up :: up[t].0
  }

  lemma DispatchReceiveExistsAtTag<Tag(!new), Node, Message, ArgumentM, Argument, Nondet, InterfaceM>(
    interface: Interface<Tag, Node, Message, ArgumentM, Nondet, InterfaceM>,
    dispatch: APIMap.Dispatch<Tag, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    run: API.Run<Node, Message, Argument, Nondet>,
    node: Map<Tag, Node>,
    node': Map<Tag, Node>,
    recv: API.Receive<(Tag, Message), ArgumentM, Nondet>,
    tag: Tag)

    requires tag in node
    requires tag in node'
    requires node' == AsNode(DispatchReceive(interface, dispatch, run, node, recv))
    ensures node'[tag] == node[tag] || (exists trecv :: node'[tag] == run(node[tag], trecv).0)
  {
    assert node'[tag] == DispatchReceive(interface, dispatch, run, node, recv)[tag].0 by {
      reveal AsNode();
    }
    reveal DispatchReceive();
  }

  ghost function {:opaque} TransmitWithTag<Tag(!new), Message>(tag: Tag, txs: seq<API.Transmit<Message>>) : seq<API.Transmit<(Tag, Message)>> {
    seq(|txs|, (i: nat) requires i < |txs| => API.Transmit(dest := txs[i].dest, msg := (tag, txs[i].msg)))
  }

  lemma ConcatTagSetContains<Tag(!new), Node, Message>(
    tags: set<Tag>,
    mtxs: imap<Tag, (Node, seq<API.Transmit<Message>>)>,
    tx: API.Transmit<(Tag, Message)>)

    requires tx in ConcatTagSet(tags, mtxs)
    ensures tx.msg.0 in tags
    ensures tx.msg.0 in mtxs
    ensures API.Transmit(dest := tx.dest, msg := tx.msg.1) in mtxs[tx.msg.0].1
  {
    reveal ConcatTagSet();
    var tag := Set.Pick(tags);
    var tags' := tags - {tag};
    var txs := if tag in mtxs then TransmitWithTag(tag, mtxs[tag].1) else [];

    var ftxs := ConcatTagSet(tags, mtxs);
    var i: nat :| i < |ftxs| && ftxs[i] == tx;

    if i < |txs| {
      assert txs[i] == tx;
      reveal TransmitWithTag();
      assert txs[i].msg.0 == tag;
      assert txs[i].msg.1 == mtxs[tag].1[i].msg;
      assert txs[i].dest == mtxs[tag].1[i].dest;
    } else {
      // induction
    }
  }

  lemma ConcatTagSetContainsReverse<Tag(!new), Node, Message>(
    tags: set<Tag>,
    mtxs: imap<Tag, (Node, seq<API.Transmit<Message>>)>,
    tx: API.Transmit<(Tag, Message)>)

    requires tx.msg.0 in tags
    requires tx.msg.0 in mtxs
    requires API.Transmit(dest := tx.dest, msg := tx.msg.1) in mtxs[tx.msg.0].1

    ensures tx in ConcatTagSet(tags, mtxs)
  {
    reveal ConcatTagSet();
    reveal TransmitWithTag();

    var rtx := API.Transmit(dest := tx.dest, msg := tx.msg.1);
    var i: nat :| i < |mtxs[tx.msg.0].1| && mtxs[tx.msg.0].1[i] == rtx;
    if |tags| == 0 {
      assert false;
    } else {
      var tag := Set.Pick(tags);
      var tags' := tags - {tag};
      var txs := if tag in mtxs then TransmitWithTag(tag, mtxs[tag].1) else [];
      if tx.msg.0 in tags' {
        ConcatTagSetContainsReverse(tags', mtxs, tx);
        assert tx in ConcatTagSet(tags', mtxs);
        assert tx in ConcatTagSet(tags, mtxs);
      } else {
        assert tx.msg.0 == tag;
        assert i < |txs|;
        assert txs[i] == tx;
        // assert rtx in mtxs[tx.msg.0].1;
        assert tx in txs;
        assert tx in ConcatTagSet(tags, mtxs);
      }
    }
  }

  ghost function {:opaque} ConcatTagSet<Tag(!new), Node, Message>(
    tags: set<Tag>,
    mtxs: imap<Tag, (Node, seq<API.Transmit<Message>>)>)
    : seq<API.Transmit<(Tag, Message)>>
  {
    if tags == {} then
      []
    else
      var tag := Set.Pick(tags);
      var tags' := tags - {tag};
      var txs := if tag in mtxs then TransmitWithTag(tag, mtxs[tag].1) else [];
      txs + ConcatTagSet(tags', mtxs)
  }

  type Interface<!Tag, !Node, !Message, !ArgumentM, !Nondet, InterfaceM> =
    (Map<Tag, Node>, API.Receive<(Tag, Message), ArgumentM, Nondet>) -> Option.T<InterfaceM>

  ghost function Run<Tag(!new), Node, Message, ArgumentM, Argument, Nondet, InterfaceM>(
    interface: Interface<Tag, Node, Message, ArgumentM, Nondet, InterfaceM>,
    dispatch: APIMap.Dispatch<Tag, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    run: API.Run<Node, Message, Argument, Nondet>)
    : API.Run<Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet>
  {
    (node: Map<Tag, Node>, recv: API.Receive<(Tag, Message), ArgumentM, Nondet>) =>
      var subs := DispatchReceive(interface, dispatch, run, node, recv);
      var itags := imap tag | tag in subs :: |subs[tag].1| > 0;
      var tags := InfiniteMap.FiniteKeys(itags);
      (AsNode(subs), ConcatTagSet(tags, subs))
  }

  datatype Sync<!Tag, !Node, !Message(==), !ArgumentM, !Argument, !Nondet, !InterfaceM> = Sync(
    auth: API.Auth<(Tag, Message), Nondet>,
    init: API.Init<Map<Tag, Node>>,
    dispatch: APIMap.Dispatch<Tag, Message, ArgumentM, Argument, Nondet, InterfaceM>)

  datatype Coupling<!Tag, !Node, !Message(==), !ArgumentM, !Argument, !Nondet, !InterfaceM> = Coupling(
    local: API.Program<Node, Message, Argument, Nondet>,
    joint: Sync<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>)

  type ProgramT<!Tag, !Node, !Message(==), !ArgumentM, !Nondet> = API.Program<Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet>

  ghost function Program<Tag(!new), Node, Message, ArgumentM, Argument, Nondet, InterfaceM>(
    impl: Coupling,
    interface: Interface<Tag, Node, Message, ArgumentM, Nondet, InterfaceM>)
    : ProgramT<Tag, Node, Message, ArgumentM, Nondet>
  {
    API.Program(
      auth := APIMap.Auth(impl.joint.auth, impl.local.auth),
      init := Init(impl.joint.init, impl.local.init),
      run := Run(interface, impl.joint.dispatch, impl.local.run))
  }
}

module APIMapInfiniteExtension {
  import Fn = Function
  import Option
  import InfiniteMap

  import Order
  import Abstraction = SimpleSpecAbstraction
  import Inductive = SimpleInductive

  import API
  import Physical = APIMap
  import Virtual = VirtualAPIMap

  import Net = Network
  import NetS = SimpleNetwork

  predicate True<Tag>(tag: Tag) {
    true
  }

  ghost function {:opaque} AllTags<Tag(!new)>() : iset<Tag> {
    iset tag | True(tag)
  }

  ghost function {:opaque} ZeroExtendNode<Tag(!new), Node, Aux>(
    zero: Physical.Zero<Tag, Node, Aux>,
    node: Physical.DefaultMap<Tag, Node, Aux>)
    : Virtual.Map<Tag, Node>
  {
    imap tag :: Physical.Lookup(zero, node, tag)
  }

  ghost function {:opaque} ZeroExtend<Tag(!new), Node, Aux>(
    zero: Physical.Zero<Tag, Node, Aux>,
    nodes: seq<Option.T<Physical.DefaultMap<Tag, Node, Aux>>>)
    : (vnodes: seq<Option.T<Virtual.Map<Tag, Node>>>)
    ensures |nodes| == |vnodes|
  {
    seq(|nodes|, (i: nat) requires i < |nodes| => if nodes[i].Some? then Option.Some(ZeroExtendNode(zero, nodes[i].v)) else Option.None)
  }

  ghost function {:opaque} ZeroTruncateNode<Tag(!new), Node, Aux>(
    zero: Physical.Zero<Tag, Node, Aux>,
    aux: Aux,
    node: Virtual.Map<Tag, Node>)
    : map<Tag, Node>
  {
    var nonzero := imap tag | tag in node :: zero((tag, aux)) != node[tag];
    var nztags := InfiniteMap.FiniteKeys(nonzero);
    map tag | tag in nztags && tag in node :: node[tag]
  }

  ghost function {:opaque} ZeroTruncate<Tag(!new), Node, Aux>(
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    nodes: seq<Option.T<Virtual.Map<Tag, Node>>>)
    : (pnodes: seq<Option.T<Physical.DefaultMap<Tag, Node, Aux>>>)
    ensures |nodes| == |pnodes|
  {
    seq(|nodes|, (i: nat) requires i < |nodes| =>
      if nodes[i].Some? then
        var pm := ZeroTruncateNode(zero, auxf(nodes[i].v), nodes[i].v);
        Option.Some(Physical.DefaultMap(m := pm, aux := auxf(nodes[i].v)))
      else
        Option.None)
  }

  lemma ZeroTruncateInvertsExtendNode<Tag(!new), Node, Aux>(
    zero: Physical.Zero<Tag, Node, Aux>,
    node: Physical.DefaultMap<Tag, Node, Aux>)

    requires NoTagsZeroFor(zero, node)
    ensures ZeroTruncateNode(zero, node.aux, ZeroExtendNode(zero, node)) == node.m
  {
    reveal ZeroExtendNode();
    reveal ZeroTruncateNode();

    var zext := imap tag :: Physical.Lookup(zero, node, tag);
    var nonzero := imap tag | tag in zext :: zero((tag, node.aux)) != zext[tag];
    assert InfiniteMap.Embed(node.m.Keys) == nonzero by {
      reveal InfiniteMap.Embed();
      forall k | k in nonzero
        ensures nonzero[k] == InfiniteMap.Embed(node.m.Keys)[k]
      {
        assert nonzero[k] == (zero((k, node.aux)) != zext[k]);
        assert InfiniteMap.Embed(node.m.Keys)[k] == (k in node.m.Keys);
        assert zext[k] == if k in node.m then node.m[k] else zero((k, node.aux));
        if k in node.m {
          assert (zero((k, node.aux)) != node.m[k]) by {
            reveal NoTagsZeroFor();
          }
          assert (zero((k, node.aux)) != zext[k]);
          assert (k in node.m.Keys) == (zero((k, node.aux)) != zext[k]);
        } else {
          assert (k in node.m.Keys) == (zero((k, node.aux)) != zext[k]);
        }
      }
    }
    InfiniteMap.EmbedFiniteKeys(node.m.Keys);
    assert InfiniteMap.FiniteKeys(InfiniteMap.Embed(node.m.Keys)) == node.m.Keys;
    assert InfiniteMap.FiniteKeys(nonzero) == node.m.Keys;
  }

  ghost predicate {:opaque} NoTagsZeroFor<Tag(!new), Node, Aux>(zero: Physical.Zero<Tag, Node, Aux>, node: Physical.DefaultMap<Tag, Node, Aux>) {
    forall k | k in node.m :: zero((k, node.aux)) != node.m[k]
  }

  ghost predicate {:opaque} NoTagsZeroAt<Tag(!new), Node(!new), Aux>(
    zero: Physical.Zero,
    nodes: seq<Option.T<Physical.DefaultMap<Tag, Node, Aux>>>)
  {
    forall i: nat | i < |nodes| && nodes[i].Some? :: NoTagsZeroFor(zero, nodes[i].v)
  }

  ghost predicate AuxInversionFor<Tag(!new), Node(!new), Aux(!new)>(
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    node: Physical.DefaultMap<Tag, Node, Aux>)
  {
    auxf(ZeroExtendNode(zero, node)) == node.aux
  }

  ghost predicate {:opaque} AuxInversionAt<Tag(!new), Node(!new), Aux(!new)>(
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    nodes: seq<Option.T<Physical.DefaultMap<Tag, Node, Aux>>>)
  {
    forall i: nat | i < |nodes| && nodes[i].Some? :: AuxInversionFor(zero, auxf, nodes[i].v)
  }

  lemma ZeroTruncateInvertsExtend<Tag(!new), Node(!new), Aux(!new)>(
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    nodes: seq<Option.T<Physical.DefaultMap<Tag, Node, Aux>>>)

    requires NoTagsZeroAt(zero, nodes)
    requires AuxInversionAt(zero, auxf, nodes)

    ensures ZeroTruncate(zero, auxf, ZeroExtend(zero, nodes)) == nodes
  {
    forall i: nat | i < |nodes|
      ensures ZeroTruncate(zero, auxf, ZeroExtend(zero, nodes))[i] == nodes[i]
    {
      reveal ZeroExtend();
      reveal ZeroTruncate();
      if nodes[i].Some? {
        reveal NoTagsZeroAt();
        ZeroTruncateInvertsExtendNode(zero, nodes[i].v);
        assert ZeroTruncateNode(zero, nodes[i].v.aux, ZeroExtendNode(zero, nodes[i].v)) == nodes[i].v.m;
        assert auxf(ZeroExtendNode(zero, nodes[i].v)) == nodes[i].v.aux by {
          reveal AuxInversionAt();
          assert AuxInversionFor(zero, auxf, nodes[i].v);
        }
        assert ZeroTruncate(zero, auxf, ZeroExtend(zero, nodes))[i].v.m == nodes[i].v.m;
        assert ZeroTruncate(zero, auxf, ZeroExtend(zero, nodes))[i].v.aux == nodes[i].v.aux;
        assert ZeroTruncate(zero, auxf, ZeroExtend(zero, nodes))[i].v == nodes[i].v;
        assert ZeroTruncate(zero, auxf, ZeroExtend(zero, nodes))[i] == nodes[i];
      }
      assert ZeroTruncate(zero, auxf, ZeroExtend(zero, nodes))[i] == nodes[i];
    }
  }

  ghost function ExtendInit<Tag(!new), Node, Aux>(
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    init: API.Init<Physical.DefaultMap<Tag, Node, Aux>>)
    : API.Init<Virtual.Map<Tag, Node>>
  {
    (nodes: seq<Option.T<Virtual.Map<Tag, Node>>>) =>
      var pnodes := ZeroTruncate<Tag, Node, Aux>(zero, auxf, nodes);
      init(pnodes)
  }

  function {:opaque} ZeroProjectionParams<Tag(!new), Node, Aux>(
    tag: Tag,
    nodes: seq<Option.T<Physical.DefaultMap<Tag, Node, Aux>>>)
    : seq<Option.T<(Tag, Aux)>>
  {
    seq(|nodes|, (i: nat) requires i < |nodes| => if nodes[i].Some? then Option.Some((tag, nodes[i].v.aux)) else Option.None)
  }

  function ZeroProjection<Tag(!new), Node, Aux>(
    tag: Tag,
    zero: Physical.Zero<Tag, Node, Aux>,
    nodes: seq<Option.T<Physical.DefaultMap<Tag, Node, Aux>>>)
    : seq<Option.T<Node>>
  {
    API.Instantiate(zero, ZeroProjectionParams(tag, nodes))
  }

  ghost predicate {:opaque} ZeroInitValid<Tag(!new), Node, Aux>(
    zero: Physical.Zero<Tag, Node, Aux>,
    initl: API.Init<Node>,
    nodes: seq<Option.T<Physical.DefaultMap<Tag, Node, Aux>>>)
  {
    forall tag :: initl(ZeroProjection(tag, zero, nodes))
  }

  lemma Init<Tag(!new), Node(!new), Aux(!new)>(
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    init: API.Init<Physical.DefaultMap<Tag, Node, Aux>>,
    initl: API.Init<Node>,
    nodes: seq<Option.T<Physical.DefaultMap<Tag, Node, Aux>>>)

    requires NoTagsZeroAt(zero, nodes)
    requires AuxInversionAt(zero, auxf, nodes)
    requires ZeroInitValid(zero, initl, nodes)
    requires Physical.Init(zero, init, initl)(nodes)
    ensures Virtual.Init(ExtendInit(zero, auxf, init), initl)(ZeroExtend(zero, nodes))
  {
    var vinit := ExtendInit(zero, auxf, init);
    var vnodes := ZeroExtend(zero, nodes);

    assert Virtual.InitAll(initl, vnodes) by {
      reveal Virtual.InitAll();

      forall tag: Tag
        ensures Virtual.TagInAll(tag, vnodes)
      {
        reveal Virtual.TagInAll();
        forall i: nat | i < |vnodes| && vnodes[i].Some?
          ensures tag in vnodes[i].v
        {
          reveal ZeroExtend();
          assert vnodes[i].v == ZeroExtendNode(zero, nodes[i].v);
          reveal ZeroExtendNode();
        }
      }
      forall tag: Tag
        ensures initl(Virtual.SplitNodes(tag, vnodes))
      {
        reveal Virtual.SplitNodes();
        assert Virtual.TagInAll(tag, vnodes);
        reveal Virtual.TagInAll();

        assert Physical.InitAll(zero, initl, nodes);

        assert Virtual.SplitNodes(tag, vnodes) == Physical.SplitNodes(zero, nodes, tag) by {
          reveal Virtual.SplitNodes();
          reveal Physical.SplitNodes();
          forall i: nat | i < |nodes|
            ensures Virtual.SplitNodes(tag, vnodes)[i] == Physical.SplitNodes(zero, nodes, tag)[i]
          {
            reveal ZeroExtend();
            if vnodes[i].Some? {
              assert vnodes[i].v == ZeroExtendNode(zero, nodes[i].v);
              reveal ZeroExtendNode();
            }
          }
        }

        var tagSomewhere := exists i: nat :: i < |nodes| && nodes[i].Some? && tag in nodes[i].v.m;
        if tagSomewhere {
          assert initl(Physical.SplitNodes(zero, nodes, tag)) by {
            reveal Physical.InitAll();
            var i: nat :| i < |nodes| && nodes[i].Some? && tag in nodes[i].v.m;
            assert Physical.InitAllFor(zero, initl, nodes, i);
            reveal Physical.InitAllFor();
            assert Physical.InitAllAt(zero, initl, tag, nodes);
            reveal Physical.InitAllAt();
          }
          assert initl(Virtual.SplitNodes(tag, vnodes));
        } else {
          assert forall i: nat | i < |nodes| && nodes[i].Some? :: tag !in nodes[i].v.m;
          assert initl(ZeroProjection(tag, zero, nodes)) by {
            reveal ZeroInitValid();
          }
          reveal Physical.SplitNodes();
          assert ZeroProjection(tag, zero, nodes) == Physical.SplitNodes(zero, nodes, tag) by {
            reveal ZeroProjectionParams();
            reveal API.Instantiate();
          }
          assert initl(Physical.SplitNodes(zero, nodes, tag));
          assert initl(Virtual.SplitNodes(tag, vnodes));
        }
      }
    }

    ZeroTruncateInvertsExtend(zero, auxf, nodes);

    assert Virtual.Init(vinit, initl)(vnodes);
  }

  ghost function CSpec<Tag(!new), Node, Aux, Message(!new), ArgumentM, Argument, Nondet(!new), InterfaceM>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    impl: Physical.Coupling,
    interface: Physical.Interface<Tag, Node, Aux, Message, ArgumentM, Nondet, InterfaceM>)
    : NetS.T<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message), ArgumentM, Nondet>
  {
    NetS.New(delay, sign, Physical.Program(impl, interface))
  }

  ghost function {:opaque} FiniteTimeoutReceives<Tag(!new), Node, Message, Argument, Nondet>(
    run: API.Run<Node, Message, Argument, Nondet>)
    : (Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>) -> bool
  {
    (st: Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>) =>
      forall i: nat | i < |st.nodes| && st.nodes[i].Some? :: Virtual.FiniteTimeoutReceivesFor(run, st.nodes[i].v)
  }

  ghost predicate ZeroExtendTruncateInversion<Tag(!new), Node, Aux>(
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    nodes: seq<Option.T<Virtual.Map<Tag, Node>>>)
  {
    ZeroExtend(zero, ZeroTruncate(zero, auxf, nodes)) == nodes
  }

  ghost function AInvar<Tag(!new), Node, Aux, Message, Argument, ArgumentM, Nondet>(
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    run: API.Run<Node, Message, Argument, Nondet>,
    next: (Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>, Net.Transition<(Tag, Message), ArgumentM, Nondet>) -> Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>,
    invar: (Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>, Net.Transition<(Tag, Message), ArgumentM, Nondet>) -> bool)
    : (Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>, Net.Transition<(Tag, Message), ArgumentM, Nondet>) -> bool
  {
    (st: Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>, trans: Net.Transition<(Tag, Message), ArgumentM, Nondet>) =>
      var st' := next(st, trans);
      && FiniteTimeoutReceives(run)(st)
      && ZeroExtendTruncateInversion(zero, auxf, st.nodes)
      && ZeroExtendTruncateInversion(zero, auxf, st'.nodes)
      && invar(st, trans)
  }

  ghost function AInit<Tag(!new), Node, Aux, Message>(
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    init: Net.State<Virtual.Map<Tag, Node>, (Tag, Message)> -> bool)
    : Net.State<Virtual.Map<Tag, Node>, (Tag, Message)> -> bool
  {
    (st: Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>) =>
      && ZeroExtendTruncateInversion(zero, auxf, st.nodes)
      && init(st)
  }

  ghost function ASpec<Tag(!new), Node, Aux, Message(!new), ArgumentM, Argument, Nondet(!new), InterfaceM>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    impl: Physical.Coupling,
    interface: Physical.Interface<Tag, Node, Aux, Message, ArgumentM, Nondet, InterfaceM>)
    : NetS.T<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet>
  {
    var vimpl := VirtualizeProgram(impl, auxf);
    var vinterface := VirtualizeInterface(impl.joint.zero, auxf, interface);
    var aspec := NetS.New(delay, sign, Virtual.Program(vimpl, vinterface));
    aspec.(init := AInit(impl.joint.zero, auxf, aspec.init), invar := AInvar<Tag, Node, Aux, Message, Argument, ArgumentM, Nondet>(impl.joint.zero, auxf, impl.local.run, aspec.next, aspec.invar))
  }

  ghost function InterpretState<Tag(!new), Node, Aux, Message>(zero: Physical.Zero<Tag, Node, Aux>)
    : Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)> -> Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>
  {
    (st: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)>) =>
      Net.State(sched := st.sched, nodes := ZeroExtend(zero, st.nodes))
  }

  ghost function InterpretTransition<Tag, Message, Argument, Nondet>(trans: Net.Transition<(Tag, Message), Argument, Nondet>) : Net.Transition<(Tag, Message), Argument, Nondet> {
    trans
  }

  ghost function Measure<Tag, Node, Aux, Message, Argument, Nondet, Carrier>(
    less: Order.T<Carrier>,
    task: Net.Task<(Tag, Message)>,
    st: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)>,
    trans: Net.Transition<(Tag, Message), Argument, Nondet>,
    mu: Net.Task<(Tag, Message)> -> Carrier)
    : Carrier
  {
    mu(task)
  }

  type Refinement<!Tag, !Node, !Aux, !Message(==), !Argument, !Nondet, !Carrier> = Inductive.Refinement<
    Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)>,
    Net.Transition<(Tag, Message), Argument, Nondet>,
    Net.Task<(Tag, Message)>,
    Carrier,
    Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>,
    Net.Transition<(Tag, Message), Argument, Nondet>,
    Net.Task<(Tag, Message)>,
    Carrier>

  // ghost predicate {:opaque} NoTagsZeroInvar<Tag(!new), Node(!new), Aux>(zero: Physical.Zero<Tag, Node, Aux>, nodes: seq<Option.T<Physical.DefaultMap<Tag, Node, Aux>>>) {
  //   forall i: nat | i < |nodes| && nodes[i].Some? :: NoTagsZeroFor(zero, nodes[i].v)
  // }

  ghost function Invar<Tag(!new), Node(!new), Aux, Message>(
    zero: Physical.Zero<Tag, Node, Aux>,
    invar: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)> -> bool)
    : Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)> -> bool
  {
    (st: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)>) =>
      && NoTagsZeroAt(zero, st.nodes)
      && invar(st)
  }

  ghost function New<Tag(!new), Node(!new), Aux, Message(!new), ArgumentM(!new), Nondet(!new), Carrier(!new)>(
    zero: Physical.Zero<Tag, Node, Aux>,
    invar: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)> -> bool)
    : Refinement
  {
    Inductive.Refinement(
      lessf := Fn.Identity<Order.T<Carrier>>,
      interp := Abstraction.T(st := InterpretState(zero), trans := InterpretTransition),
      measure := Measure,
      invar := Invar(zero, invar))
  }

  ghost function VirtualizeInterface<Tag(!new), Node, Aux, Message, ArgumentM, Nondet, InterfaceM>(
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    interface: Physical.Interface<Tag, Node, Aux, Message, ArgumentM, Nondet, InterfaceM>)
    : Virtual.Interface<Tag, Node, Message, ArgumentM, Nondet, InterfaceM>
  {
    (node: Virtual.Map<Tag, Node>, recv: API.Receive<(Tag, Message), ArgumentM, Nondet>) =>
      var aux := auxf(node);
      var pm := Physical.DefaultMap(ZeroTruncateNode(zero, aux, node), aux);
      interface(pm, recv)
  }

  ghost function VirtualizeProgram<Tag(!new), Node, Aux, Message, Argument, ArgumentM, Nondet, InterfaceM>(
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    auxf: Virtual.Map<Tag, Node> -> Aux)
    : Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>
  {
    var sync := Virtual.Sync(
      init := ExtendInit(impl.joint.zero, auxf, impl.joint.init),
      auth := impl.joint.auth,
      dispatch := impl.joint.dispatch);
    Virtual.Coupling(
      local := impl.local,
      joint := sync)
  }

  ghost predicate {:opaque} VirtualTimeoutUpdateFor<Tag(!new), Node(!new), Aux(!new), Message(!new), Argument(!new), ArgumentM(!new), Nondet(!new), InterfaceM(!new)>(
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    node: Physical.DefaultMap<Tag, Node, Aux>)
  {
    forall tag, time :: VirtualTimeoutUpdateAt(impl, node, tag, time)
  }

  ghost predicate VirtualTimeoutUpdateAt<Tag(!new), Node(!new), Aux(!new), Message(!new), Argument(!new), ArgumentM(!new), Nondet(!new), InterfaceM(!new)>(
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    node: Physical.DefaultMap<Tag, Node, Aux>,
    tag: Tag,
    time: nat)
  {
    tag !in node.m ==>
      impl.local.run(Physical.Lookup(impl.joint.zero, node, tag), API.Timeout(time)).0 == Physical.Lookup(impl.joint.zero, node.(aux := impl.joint.update(node, API.Timeout(time))), tag)
  }

  ghost predicate {:opaque} FiniteTransmitsOnTimeoutFor<Tag(!new), Node(!new), Aux(!new), Message(!new), Argument(!new), ArgumentM(!new), Nondet(!new), InterfaceM(!new)>(
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    node: Physical.DefaultMap<Tag, Node, Aux>)
  {
    forall tag, time :: FiniteTransmitsOnTimeoutAt(impl, node, tag, time)
  }

  ghost predicate FiniteTransmitsOnTimeoutAt<Tag(!new), Node(!new), Aux(!new), Message(!new), Argument(!new), ArgumentM(!new), Nondet(!new), InterfaceM(!new)>(
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    node: Physical.DefaultMap<Tag, Node, Aux>,
    tag: Tag,
    time: nat)
  {
    |impl.local.run(Physical.Lookup(impl.joint.zero, node, tag), API.Timeout(time)).1| > 0 ==>
      tag in node.m
  }

  lemma VirtualPhysicalTransmits<Tag(!new), Node(!new), Aux(!new), Message(!new), Argument(!new), ArgumentM(!new), Nondet(!new), InterfaceM(!new)>(
    sign: Net.Signer<(Tag, Message), Nondet>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    interface: Physical.Interface<Tag, Node, Aux, Message, ArgumentM, Nondet, InterfaceM>,
    st: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)>,
    trans: Net.Transition<(Tag, Message), ArgumentM, Nondet>,
    tx: API.Transmit<(Tag, Message)>)

    requires trans.Local?
    requires Net.Receivable(trans.l)
    requires Net.Honest(st, trans.dest)
    requires NoTagsZeroFor(impl.joint.zero, st.nodes[trans.dest].v)

    requires AuxInversionFor(impl.joint.zero, auxf, st.nodes[trans.dest].v)
    requires Physical.ValidChoice(impl.joint.choice)
    requires FiniteTransmitsOnTimeoutFor(impl, st.nodes[trans.dest].v)

    ensures
      var node := st.nodes[trans.dest].v;
      var recv := Net.AsReceive(sign, trans.l);
      var xrecv := impl.joint.dispatch(recv, interface(node, recv));
      var mrecv := Physical.DispatchReceive(recv, xrecv, node.m.Keys);
      var vsubs := Virtual.DispatchReceive(VirtualizeInterface(impl.joint.zero, auxf, interface), impl.joint.dispatch, impl.local.run, ZeroExtendNode(impl.joint.zero, node), recv);
      var vitags := imap tag | tag in vsubs :: |vsubs[tag].1| > 0;
      var vtags := InfiniteMap.FiniteKeys(vitags);
      tx in Virtual.ConcatTagSet(vtags, vsubs) <==> tx in Physical.Concat(impl.joint.zero, impl.joint.choice, impl.local.run, node, mrecv)
  {
    var node := st.nodes[trans.dest].v;
    var vnode := ZeroExtendNode(impl.joint.zero, node);
    var recv := Net.AsReceive(sign, trans.l);
    var xrecv := impl.joint.dispatch(recv, interface(node, recv));
    var mrecv := Physical.DispatchReceive(recv, xrecv, node.m.Keys);
    var vsubs := Virtual.DispatchReceive(VirtualizeInterface(impl.joint.zero, auxf, interface), impl.joint.dispatch, impl.local.run, vnode, recv);
    var vitags := imap tag | tag in vsubs :: |vsubs[tag].1| > 0;
    var vtags := InfiniteMap.FiniteKeys(vitags);

    var zero := impl.joint.zero;
    var aux := st.nodes[trans.dest].v.aux;

    var vinterface := VirtualizeInterface(zero, auxf, interface);

    assert Physical.DefaultMap(ZeroTruncateNode(zero, aux, ZeroExtendNode(zero, node)), aux) == st.nodes[trans.dest].v by {
      ZeroTruncateInvertsExtendNode(zero, st.nodes[trans.dest].v);
    }

    assert VirtualizeInterface(zero, auxf, interface)(ZeroExtendNode(zero, st.nodes[trans.dest].v), recv) == interface(st.nodes[trans.dest].v, recv) by {
      ZeroTruncateInvertsExtendNode(zero, node);
      assert ZeroTruncateNode(zero, node.aux, ZeroExtendNode(zero, node)) == node.m;

      var vnode := ZeroExtendNode(zero, st.nodes[trans.dest].v);
      var aux := auxf(vnode);
      var pm := Physical.DefaultMap(ZeroTruncateNode(zero, aux, vnode), aux);

      assert aux == node.aux;
      assert ZeroTruncateNode(zero, aux, vnode) == node.m;
    }

    if tx in Physical.Concat(impl.joint.zero, impl.joint.choice, impl.local.run, node, mrecv) {
      Physical.ConcatContainsReverse(impl.joint.zero, impl.joint.choice, impl.local.run, node, mrecv, tx);
      assert tx.msg.0 in mrecv;
      assert tx in Physical.ApplyTag(tx.msg.0, Physical.ApplyReceiveAt(impl.joint.zero, impl.local.run, node, mrecv, tx.msg.0).1);

      var rtx := API.Transmit(dest := tx.dest, msg := tx.msg.1);
      assert rtx in Physical.ApplyReceiveAt(impl.joint.zero, impl.local.run, node, mrecv, tx.msg.0).1 by {
        reveal Physical.ApplyTag();
      }

      assert forall tag :: tag in vnode by {
        reveal ZeroExtendNode();
      }

      var vxrecv := impl.joint.dispatch(recv, vinterface(vnode, recv));
      if (!recv.Timeout? && tx.msg.0 in vxrecv) || (recv.Message? && tx.msg.0 == recv.msg.0) || (recv.Timeout? && tx.msg.0 in node.m) {
        assert tx.msg.0 in vsubs by {
          reveal Virtual.DispatchReceive();
        }
        assert vsubs[tx.msg.0].1 == Physical.ApplyReceiveAt(impl.joint.zero, impl.local.run, node, mrecv, tx.msg.0).1 by {
          reveal Virtual.DispatchReceive();
          reveal ZeroExtendNode();
          reveal Physical.DispatchReceive();
        }
        assert |vsubs[tx.msg.0].1| > 0;
        assert vitags[tx.msg.0];

        if !recv.Timeout? {
          var mcall := imap tag ::
            if recv.Message? && tag == recv.msg.0 then
              impl.local.run(vnode[tag], API.Message(recv.src, recv.msg.1, recv.sig))
            else if tag in xrecv then
              impl.local.run(vnode[tag], API.Call(xrecv[tag]))
            else
              (vnode[tag], []);
          var xtags0 := set tag | tag in vxrecv && |mcall[tag].1| > 0;
          var xtags := if recv.Message? && |mcall[recv.msg.0].1| > 0 then xtags0 + {recv.msg.0} else xtags0;
          assert mcall == vsubs by {
            reveal Virtual.DispatchReceive();
          }

          assert vitags == InfiniteMap.Embed(xtags) by {
            reveal InfiniteMap.Embed();
          }
          InfiniteMap.EmbedFiniteKeys(xtags);
          assert xtags == vtags;
          assert tx.msg.0 in vtags;
        } else {
          var tcall := imap tag :: impl.local.run(vnode[tag], API.Timeout(recv.time));
          var ttags := set tag | tag in node.m && tag in tcall && |tcall[tag].1| > 0;

          assert tcall == vsubs by {
            reveal Virtual.DispatchReceive();
          }

          assert vitags == InfiniteMap.Embed(ttags) by {
            reveal InfiniteMap.Embed();

            assert forall tag :: Physical.Lookup(zero, node, tag) == vnode[tag] by {
              reveal ZeroExtendNode();
            }

            forall tag, time | |impl.local.run(Physical.Lookup(impl.joint.zero, node, tag), API.Timeout(time)).1| > 0
              ensures tag in node.m
            {
              reveal FiniteTransmitsOnTimeoutFor();
              assert FiniteTransmitsOnTimeoutAt(impl, node, tag, time);
            }
          }
          InfiniteMap.EmbedFiniteKeys(ttags);
          assert ttags == vtags;
          assert tx.msg.0 in node.m;
          assert tx.msg.0 in tcall;
          assert |tcall[tx.msg.0].1| > 0;
          assert tx.msg.0 in vtags;
        }
        Virtual.ConcatTagSetContainsReverse(vtags, vsubs, tx);
        assert tx in Virtual.ConcatTagSet(vtags, vsubs);

      } else {
        reveal Physical.DispatchReceive();
        assert false;
      }
      assert tx in Virtual.ConcatTagSet(vtags, vsubs);
    }

    if tx in Virtual.ConcatTagSet(vtags, vsubs) {
      Virtual.ConcatTagSetContains(vtags, vsubs, tx);
      assert tx.msg.0 in vtags;
      assert tx.msg.0 in vsubs;
      var rtx := API.Transmit(dest := tx.dest, msg := tx.msg.1);
      assert rtx in vsubs[tx.msg.0].1;

      reveal Virtual.DispatchReceive();

      assert Physical.DefaultMap(ZeroTruncateNode(zero, aux, ZeroExtendNode(zero, node)), aux) == st.nodes[trans.dest].v by {
        ZeroTruncateInvertsExtendNode(zero, st.nodes[trans.dest].v);
      }

      if (!recv.Timeout? && tx.msg.0 in xrecv) || (recv.Message? && tx.msg.0 == recv.msg.0) || (recv.Timeout? && tx.msg.0 in node.m) {
        assert vnode[tx.msg.0] == Physical.Lookup(zero, node, tx.msg.0) by {
          reveal ZeroExtendNode();
        }
        reveal Physical.DispatchReceive();
        assert tx.msg.0 in mrecv;

        var ptxs := Physical.ApplyReceiveAt(impl.joint.zero, impl.local.run, node, mrecv, tx.msg.0).1;
        assert tx in Physical.ApplyTag(tx.msg.0, ptxs) by {
          reveal Physical.ApplyTag();
          assert rtx in ptxs;
          var i: nat :| i < |ptxs| && ptxs[i] == rtx;
          assert tx == Physical.ApplyTag(tx.msg.0, ptxs)[i];
        }
        Physical.ConcatContains(impl.joint.zero, impl.joint.choice, impl.local.run, node, mrecv, tx);
        assert tx in Physical.Concat(impl.joint.zero, impl.joint.choice, impl.local.run, node, Physical.DispatchReceive(recv, xrecv, node.m.Keys));
      } else {
        if recv.Timeout? {
          reveal FiniteTransmitsOnTimeoutFor();
          assert FiniteTransmitsOnTimeoutAt(impl, node, tx.msg.0, recv.time);
          assert tx.msg.0 !in node.m;
          reveal ZeroExtendNode();
          assert |impl.local.run(Physical.Lookup(impl.joint.zero, node, tx.msg.0), API.Timeout(recv.time)).1| == 0;
          assert vsubs[tx.msg.0].1 == [];
          assert false;
        } else {
          assert false;
        }
      }

      assert |vsubs[tx.msg.0].1| > 0;

      assert tx in Physical.Concat(impl.joint.zero, impl.joint.choice, impl.local.run, node, mrecv);
    }
  }

  ghost predicate UnaffectedUpdatesAt<Tag(!new), Node(!new), Aux(!new), Message(!new), Argument(!new), ArgumentM(!new), Nondet(!new), InterfaceM(!new)>(
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    interface: Physical.Interface<Tag, Node, Aux, Message, ArgumentM, Nondet, InterfaceM>,
    node: Physical.DefaultMap<Tag, Node, Aux>,
    tag: Tag,
    recv: API.Receive<(Tag, Message), ArgumentM, Nondet>)
  {
    && tag !in impl.joint.dispatch(recv, interface(node, recv))
    && !recv.Timeout?
    && (recv.Message? ==> tag != recv.msg.0)
    ==>
    Physical.Lookup(impl.joint.zero, Physical.Program(impl, interface).run(node, recv).0, tag) == Physical.Lookup(impl.joint.zero, node, tag)
  }

  ghost predicate {:opaque} UnaffectedUpdatesFor<Tag(!new), Node(!new), Aux(!new), Message(!new), Argument(!new), ArgumentM(!new), Nondet(!new), InterfaceM(!new)>(
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    interface: Physical.Interface<Tag, Node, Aux, Message, ArgumentM, Nondet, InterfaceM>,
    node: Physical.DefaultMap<Tag, Node, Aux>)
  {
    forall tag, recv :: UnaffectedUpdatesAt(impl, interface, node, tag, recv)
  }

  lemma SoundnessCompatibleTag<Tag(!new), Node(!new), Aux(!new), Message(!new), Argument(!new), ArgumentM(!new), Nondet(!new), InterfaceM(!new)>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    interface: Physical.Interface<Tag, Node, Aux, Message, ArgumentM, Nondet, InterfaceM>,
    invar: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)> -> bool,
    st: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)>,
    st': Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)>,
    trans: Net.Transition<(Tag, Message), ArgumentM, Nondet>,
    tag: Tag)

    requires Physical.ValidChoice(impl.joint.choice)
    requires SoundnessConditionsNodes(auxf, impl, interface, st)

    requires st' == CSpec(delay, sign, impl, interface).next(st, trans)

    requires Invar(impl.joint.zero, invar)(st)
    requires CSpec(delay, sign, impl, interface).invar(st, trans)

    requires trans.Local?
    requires Net.Receivable(trans.l)
    requires Net.Honest(st, trans.dest)
    requires trans.dest < |InterpretState(impl.joint.zero)(st').nodes|
    requires InterpretState(impl.joint.zero)(st').nodes[trans.dest].Some?
    requires ASpec(delay, sign, auxf, impl, interface).next(InterpretState(impl.joint.zero)(st), trans).nodes[trans.dest].Some?

    ensures tag in InterpretState(impl.joint.zero)(st').nodes[trans.dest].v
    ensures tag in ASpec(delay, sign, auxf, impl, interface).next(InterpretState(impl.joint.zero)(st), trans).nodes[trans.dest].v
    ensures InterpretState(impl.joint.zero)(st').nodes[trans.dest].v[tag] == ASpec(delay, sign, auxf, impl, interface).next(InterpretState(impl.joint.zero)(st), trans).nodes[trans.dest].v[tag]
  {
    var vimpl := VirtualizeProgram(impl, auxf);
    var vinterface := VirtualizeInterface(impl.joint.zero, auxf, interface);

    var zero := impl.joint.zero;
    var cspec := CSpec(delay, sign, impl, interface);
    var aspec := ASpec(delay, sign, auxf, impl, interface);

    var st' := cspec.next(st, trans);
    var ast := InterpretState(zero)(st);
    var ast' := InterpretState(zero)(st');
    var atrans := InterpretTransition(trans);

    assert ast.nodes[trans.dest].Some? && ast.nodes[trans.dest].v == ZeroExtendNode(zero, st.nodes[trans.dest].v) by {
      reveal ZeroExtend();
    }
    assert ast'.nodes[trans.dest].Some? && ast'.nodes[trans.dest].v == ZeroExtendNode(zero, st'.nodes[trans.dest].v) by {
      reveal ZeroExtend();
    }

    assert ast.nodes[atrans.dest].v == ZeroExtendNode(zero, st.nodes[trans.dest].v) by {
      reveal ZeroExtend();
    }

    assert ast'.nodes[atrans.dest].v.Keys == AllTags() by {
      reveal ZeroExtendNode();
      reveal AllTags();
    }
    assert ast.nodes[atrans.dest].v.Keys == AllTags() by {
      reveal ZeroExtendNode();
      reveal AllTags();
    }
    assert aspec.next(ast, atrans).nodes[atrans.dest].v.Keys == AllTags() by {
      reveal Virtual.DispatchReceive();
      reveal Virtual.AsNode();
      reveal AllTags();
    }

    assert ast'.nodes[atrans.dest].v.Keys == aspec.next(ast, atrans).nodes[atrans.dest].v.Keys;

    var aux := st.nodes[trans.dest].v.aux;
    var node := st.nodes[trans.dest].v;

    assert Physical.DefaultMap(ZeroTruncateNode(zero, aux, ZeroExtendNode(zero, node)), aux) == st.nodes[trans.dest].v by {
      assert NoTagsZeroFor(zero, node) by {
        reveal NoTagsZeroAt();
      }
      ZeroTruncateInvertsExtendNode(zero, st.nodes[trans.dest].v);
    }

    var recv := Net.AsReceive(sign, trans.l);
    var xrecv := impl.joint.dispatch(recv, interface(st.nodes[trans.dest].v, recv));
    var mrecv := Physical.DispatchReceive(recv, xrecv, st.nodes[trans.dest].v.m.Keys);

    var vsubs := Virtual.DispatchReceive(VirtualizeInterface(zero, auxf, interface), impl.joint.dispatch, impl.local.run, ZeroExtendNode(zero, st.nodes[trans.dest].v), recv);

    reveal AllTags();
    reveal ZeroExtendNode();

    assert ast'.nodes[atrans.dest].v[tag] == if tag in st'.nodes[trans.dest].v.m then st'.nodes[trans.dest].v.m[tag] else zero((tag, st'.nodes[trans.dest].v.aux));


    reveal Virtual.AsNode();
    assert tag in vsubs by {
      reveal Virtual.DispatchReceive();
    }

    assert forall tag :: tag in ast.nodes[trans.dest].v;
    var vxrecv := impl.joint.dispatch(recv, vinterface(ast.nodes[trans.dest].v, recv));

    reveal Physical.DispatchReceive();
    reveal Physical.ApplyReceiveAll();

    var node' := st'.nodes[trans.dest].v;
    if recv.Message? && tag == recv.msg.0 {
      assert vsubs[tag] == impl.local.run(ast.nodes[trans.dest].v[tag], API.Message(recv.src, recv.msg.1, recv.sig)) by {
        reveal Virtual.DispatchReceive();
      }

      assert Physical.Lookup(zero, node', tag) == impl.local.run(Physical.Lookup(zero, node, tag), API.Message(recv.src, recv.msg.1, recv.sig)).0 by {
        reveal Physical.DispatchReceive();
        reveal Physical.ApplyReceiveAll();
      }

    } else if (!recv.Timeout? && tag in vxrecv) {
      assert vxrecv[tag] == impl.joint.dispatch(recv, vinterface(ast.nodes[trans.dest].v, recv))[tag];

      assert vinterface(ast.nodes[trans.dest].v, recv) == VirtualizeInterface(zero, auxf, interface)(ZeroExtendNode(zero, st.nodes[trans.dest].v), recv);

      assert VirtualizeInterface(zero, auxf, interface)(ZeroExtendNode(zero, st.nodes[trans.dest].v), recv) == interface(st.nodes[trans.dest].v, recv) by {
        assert NoTagsZeroFor(zero, node) by {
          reveal NoTagsZeroAt();
        }

        ZeroTruncateInvertsExtendNode(zero, node);
        assert ZeroTruncateNode(zero, node.aux, ZeroExtendNode(zero, node)) == node.m;

        var vnode := ZeroExtendNode(zero, st.nodes[trans.dest].v);
        var aux := auxf(vnode);
        var pm := Physical.DefaultMap(ZeroTruncateNode(zero, aux, vnode), aux);

        assert aux == node.aux by {
          reveal SoundnessConditionsNodes();
          assert AuxInversionFor(zero, auxf, node);
        }
        assert ZeroTruncateNode(zero, aux, vnode) == node.m;
      }

      assert vsubs[tag] == impl.local.run(ast.nodes[trans.dest].v[tag], API.Call(vxrecv[tag])) by {
        reveal Virtual.DispatchReceive();
      }

      assert vxrecv[tag] == impl.joint.dispatch(recv, interface(st.nodes[trans.dest].v, recv))[tag];

    } else if recv.Timeout? {
      assert vsubs[tag] == impl.local.run(ast.nodes[trans.dest].v[tag], API.Timeout(recv.time)) by {
        reveal Virtual.DispatchReceive();
      }
      if tag in node.m {
        assert Physical.Lookup(zero, node', tag) == impl.local.run(Physical.Lookup(zero, node, tag), API.Timeout(recv.time)).0;
      } else {

        assert VirtualTimeoutUpdateAt(impl, node, tag, recv.time) by {
          reveal SoundnessConditionsNodes();
          reveal VirtualTimeoutUpdateFor();
          assert VirtualTimeoutUpdateFor(impl, node);
        }

        assert tag !in node.m;

        assert Physical.Lookup(zero, node', tag) == impl.local.run(Physical.Lookup(zero, node, tag), API.Timeout(recv.time)).0;
      }
    } else {
      assert vsubs[tag] == (ast.nodes[trans.dest].v[tag], []) by {
        reveal Virtual.DispatchReceive();
      }

      assert VirtualizeInterface(zero, auxf, interface)(ZeroExtendNode(zero, st.nodes[trans.dest].v), recv) == interface(st.nodes[trans.dest].v, recv) by {
        assert NoTagsZeroFor(zero, node) by {
          reveal NoTagsZeroAt();
        }

        ZeroTruncateInvertsExtendNode(zero, node);
        assert ZeroTruncateNode(zero, node.aux, ZeroExtendNode(zero, node)) == node.m;

        var vnode := ZeroExtendNode(zero, st.nodes[trans.dest].v);
        var aux := auxf(vnode);
        var pm := Physical.DefaultMap(ZeroTruncateNode(zero, aux, vnode), aux);

        assert aux == node.aux by {
          reveal SoundnessConditionsNodes();
          reveal AuxInversionAt();
          assert AuxInversionFor(zero, auxf, node);
        }
        assert ZeroTruncateNode(zero, aux, vnode) == node.m;
      }

      assert tag !in vxrecv;
      assert tag !in mrecv;
      assert tag !in xrecv;

      assert Physical.Lookup(zero, node', tag) == Physical.Lookup(zero, node, tag) by {
        reveal UnaffectedUpdatesFor();
        reveal SoundnessConditionsNodes();
        assert UnaffectedUpdatesAt(impl, interface, node, tag, recv);
      }
      if tag in node.m {
        assert Physical.Lookup(zero, node', tag) == Physical.Lookup(zero, node, tag);
      } else {
        assert tag !in node'.m;
        assert Physical.Lookup(zero, node, tag) == zero((tag, node.aux));
        assert Physical.Lookup(zero, node', tag) == zero((tag, node'.aux));
        assert Physical.Lookup(zero, node', tag) == Physical.Lookup(zero, node, tag);
      }
    }
  }

  ghost predicate {:opaque} TransmitsCorrespond<Tag(!new), Node, Aux, Message(!new), ArgumentM, Argument, InterfaceM, Nondet(!new)>(
    sign: Net.Signer<(Tag, Message), Nondet>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    interface: Physical.Interface<Tag, Node, Aux, Message, ArgumentM, Nondet, InterfaceM>,
    st: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)>,
    trans: Net.Transition<(Tag, Message), ArgumentM, Nondet>)
  {
    var vst := InterpretState(impl.joint.zero)(st);
    var prog := Physical.Program(impl, interface);
    var vprog := Virtual.Program(VirtualizeProgram(impl, auxf), VirtualizeInterface(impl.joint.zero, auxf, interface));
    if trans.Local? && trans.dest < |vst.nodes| && Net.Receivable(trans.l) then
      var txs := Net.NextRun(sign, prog.auth, prog.run, st, trans).1;
      var vtxs := Net.NextRun(sign, vprog.auth, vprog.run, vst, trans).1;
      forall tx :: tx in txs <==> tx in vtxs
    else
      true
  }

  lemma SoundnessCompatible<Tag(!new), Node(!new), Aux(!new), Message(!new), Argument(!new), ArgumentM(!new), Nondet(!new), InterfaceM(!new)>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    interface: Physical.Interface<Tag, Node, Aux, Message, ArgumentM, Nondet, InterfaceM>,
    invar: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)> -> bool,
    st: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)>,
    st': Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)>,
    trans: Net.Transition<(Tag, Message), ArgumentM, Nondet>)

    requires Physical.ValidChoice(impl.joint.choice)
    requires SoundnessConditionsNodes(auxf, impl, interface, st)

    requires st' == CSpec(delay, sign, impl, interface).next(st, trans)

    requires Invar(impl.joint.zero, invar)(st)
    requires CSpec(delay, sign, impl, interface).invar(st, trans)

    ensures TransmitsCorrespond(sign, auxf, impl, interface, st, trans)
    ensures InterpretState(impl.joint.zero)(st') == ASpec(delay, sign, auxf, impl, interface).next(InterpretState(impl.joint.zero)(st), trans)
  {
    reveal TransmitsCorrespond();

    var vimpl := VirtualizeProgram(impl, auxf);
    var vinterface := VirtualizeInterface(impl.joint.zero, auxf, interface);

    var zero := impl.joint.zero;
    var cspec := CSpec(delay, sign, impl, interface);
    var aspec := ASpec(delay, sign, auxf, impl, interface);

    var st' := cspec.next(st, trans);
    var ast := InterpretState(zero)(st);
    var ast' := InterpretState(zero)(st');
    var atrans := InterpretTransition(trans);

    if trans.Local? {
      if trans.l.Fault? {
        assert st'.nodes == st.nodes;
        assert ast'.nodes == aspec.next(ast, atrans).nodes;
        assert ast'.sched == aspec.next(ast, atrans).sched by {
          reveal ZeroExtend();
        }
      } else if trans.l.Call? || trans.l.Message? || trans.l.Timeout? {
        if Net.Honest(st, trans.dest) {
          assert ast.nodes[trans.dest].Some? && ast.nodes[trans.dest].v == ZeroExtendNode(zero, st.nodes[trans.dest].v) by {
            reveal ZeroExtend();
          }
          assert ast'.nodes[trans.dest].Some? && ast'.nodes[trans.dest].v == ZeroExtendNode(zero, st'.nodes[trans.dest].v) by {
            reveal ZeroExtend();
          }
          assert aspec.next(ast, atrans).nodes[atrans.dest].v == Virtual.Program(vimpl, vinterface).run(ast.nodes[atrans.dest].v, Net.AsReceive(sign, atrans.l)).0;
          assert st'.nodes[trans.dest].v == Physical.Program(impl, interface).run(st.nodes[trans.dest].v, Net.AsReceive(sign, trans.l)).0;
          assert Physical.Program(impl, interface).run == Physical.Run(impl.joint.zero, impl.joint.choice, interface, impl.joint.dispatch, impl.joint.update, impl.local.run);
          assert Virtual.Program(vimpl, vinterface).run == Virtual.Run(vinterface, vimpl.joint.dispatch, vimpl.local.run);

          var recv := Net.AsReceive(sign, trans.l);
          var xrecv := impl.joint.dispatch(recv, interface(st.nodes[trans.dest].v, recv));
          var mrecv := Physical.DispatchReceive(recv, xrecv, st.nodes[trans.dest].v.m.Keys);
          var aux' := impl.joint.update(st.nodes[trans.dest].v, recv);
          assert st'.nodes[trans.dest].v == Physical.ApplyReceive(impl.joint.zero, impl.joint.choice, impl.local.run, st.nodes[trans.dest].v, aux', mrecv).0;

          var vrecv := Net.AsReceive(sign, atrans.l);
          assert vrecv == recv;
          assert ast.nodes[atrans.dest].v == ZeroExtendNode(zero, st.nodes[trans.dest].v) by {
            reveal ZeroExtend();
          }
          var vsubs := Virtual.DispatchReceive(VirtualizeInterface(zero, auxf, interface), impl.joint.dispatch, impl.local.run, ZeroExtendNode(zero, st.nodes[trans.dest].v), recv);
          var vitags := imap tag | tag in vsubs :: |vsubs[tag].1| > 0;
          var vtags := InfiniteMap.FiniteKeys(vitags);
          assert aspec.next(ast, atrans).nodes[atrans.dest].v == Virtual.AsNode(vsubs);

          assert ast'.nodes[atrans.dest].v.Keys == AllTags() by {
            reveal ZeroExtendNode();
            reveal AllTags();
          }
          assert ast.nodes[atrans.dest].v.Keys == AllTags() by {
            reveal ZeroExtendNode();
            reveal AllTags();
          }
          assert aspec.next(ast, atrans).nodes[atrans.dest].v.Keys == AllTags() by {
            reveal Virtual.DispatchReceive();
            reveal Virtual.AsNode();
            reveal AllTags();
          }

          assert ast'.nodes[atrans.dest].v.Keys == aspec.next(ast, atrans).nodes[atrans.dest].v.Keys;

          var aux := st.nodes[trans.dest].v.aux;
          var node := st.nodes[trans.dest].v;
          assert Physical.DefaultMap(ZeroTruncateNode(zero, aux, ZeroExtendNode(zero, node)), aux) == st.nodes[trans.dest].v by {
            assert NoTagsZeroFor(zero, node) by {
              reveal NoTagsZeroAt();
            }
            ZeroTruncateInvertsExtendNode(zero, st.nodes[trans.dest].v);
          }

          var vcat := Virtual.ConcatTagSet(vtags, vsubs);
          var vtxs := Net.TransmitsAsMessages(vcat, sign, Physical.Auth(impl.joint.auth, impl.local.auth), st.sched.pendingm, st.sched.time, trans.dest);
          assert ast.sched == st.sched;

          assert aspec.next(ast, atrans) == Net.Next(sign, Physical.Auth(impl.joint.auth, impl.local.auth), Virtual.Run(vinterface, vimpl.joint.dispatch, vimpl.local.run))(ast, trans);

          assert aspec.next(ast, atrans).sched.pendingm == ast.sched.pendingm + vtxs;

          var pcat := Physical.Concat(zero, impl.joint.choice, impl.local.run, node, mrecv);
          var ptxs := Net.TransmitsAsMessages(pcat, sign, Physical.Auth(impl.joint.auth, impl.local.auth), st.sched.pendingm, st.sched.time, trans.dest);
          assert st'.sched.pendingm == st.sched.pendingm + ptxs;

          assert NoTagsZeroFor(impl.joint.zero, st.nodes[trans.dest].v) by {
            reveal NoTagsZeroAt();
          }

          forall tx
            ensures tx in vcat <==> tx in pcat
          {
            reveal SoundnessConditionsNodes();
            assert AuxInversionFor(impl.joint.zero, auxf, st.nodes[trans.dest].v);
            assert FiniteTransmitsOnTimeoutFor(impl, st.nodes[trans.dest].v);
            VirtualPhysicalTransmits(sign, auxf, impl, interface, st, trans, tx);
          }
          assert TransmitsCorrespond(sign, auxf, impl, interface, st, trans);
          forall msg
            ensures msg in vtxs <==> msg in ptxs
          {
            var auth := Physical.Auth(impl.joint.auth, impl.local.auth);
            if msg in vtxs {
              var i: nat :| i < |vcat| && Net.ValidAuth(sign, auth, st.sched.pendingm, vcat[i]) && msg == Net.TransmitToMessage(vcat, i, st.sched.time, trans.dest);
              assert vcat[i] in vcat;
              assert vcat[i] in pcat;
              var j: nat :| j < |pcat| && pcat[j] == vcat[i];
              assert msg in ptxs;
            }
            if msg in ptxs {
              var j: nat :| j < |pcat| && Net.ValidAuth(sign, auth, st.sched.pendingm, pcat[j]) && msg == Net.TransmitToMessage(pcat, j, st.sched.time, trans.dest);
              assert pcat[j] in pcat;
              assert pcat[j] in vcat;
              var i: nat :| i < |vcat| && vcat[i] == pcat[j];
              assert msg in vtxs;
            }
          }

          assert ast'.sched.pendingm == aspec.next(ast, atrans).sched.pendingm;
          assert ast'.sched == aspec.next(ast, atrans).sched;

          forall tag
            ensures tag in ast'.nodes[atrans.dest].v
            ensures tag in aspec.next(ast, atrans).nodes[atrans.dest].v
            ensures ast'.nodes[atrans.dest].v[tag] == aspec.next(ast, atrans).nodes[atrans.dest].v[tag]
          {
            SoundnessCompatibleTag(delay, sign, auxf, impl, interface, invar, st, st', trans, tag);
          }

          assert ast'.nodes[atrans.dest].v == aspec.next(ast, atrans).nodes[atrans.dest].v;
          assert ast'.nodes == aspec.next(ast, atrans).nodes by {
            reveal ZeroExtend();
          }
        } else {
          assert st.nodes[trans.dest].None?;
          assert st'.nodes[trans.dest].None?;
          assert st'.nodes == st.nodes;
          assert ast'.nodes == aspec.next(ast, atrans).nodes by {
            reveal ZeroExtend();
          }
          assert ast'.sched == aspec.next(ast, atrans).sched by {
            reveal ZeroExtend();
          }
          assert TransmitsCorrespond(sign, auxf, impl, interface, st, trans) by {
            reveal ZeroExtend();
          }
        }
        assert ast'.nodes == aspec.next(ast, atrans).nodes;
        assert ast'.sched == aspec.next(ast, atrans).sched;
      } else {
        assert ast'.nodes == aspec.next(ast, atrans).nodes;
        assert ast'.sched == aspec.next(ast, atrans).sched;
      }
      assert ast'.sched == aspec.next(ast, atrans).sched;
    } else {
      if trans.g.Stabilize? {
        assert ast'.sched == aspec.next(ast, atrans).sched;
      } else {
        assert ast'.sched == aspec.next(ast, atrans).sched;
      }
      assert ast'.sched == aspec.next(ast, atrans).sched;
    }

    assert ast'.sched == aspec.next(ast, atrans).sched;
    assert ast' == aspec.next(ast, atrans);
  }

  ghost predicate {:opaque} SoundnessConditionsInvar<Tag(!new), Node(!new), Aux(!new), Message(!new), Argument(!new), ArgumentM(!new), Nondet(!new), InterfaceM(!new)>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    interface: Physical.Interface<Tag, Node, Aux, Message, ArgumentM, Nondet, InterfaceM>,
    invar: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)> -> bool)
  {
    var cspec := CSpec(delay, sign, impl, interface);
    && (forall st | cspec.init(st) :: invar(st))
    && (forall st, trans | cspec.invar(st, trans) && invar(st) :: invar(cspec.next(st, trans)))
  }

  ghost predicate {:opaque} SoundnessConditionsNodes<Tag(!new), Node(!new), Aux(!new), Message(!new), Argument(!new), ArgumentM(!new), Nondet(!new), InterfaceM(!new)>(
    auxf: Virtual.Map<Tag, Node> -> Aux,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    interface: Physical.Interface<Tag, Node, Aux, Message, ArgumentM, Nondet, InterfaceM>,
    st: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)>)
  {
    var zero := impl.joint.zero;
    forall i: nat | i < |st.nodes| && st.nodes[i].Some? ::
      var node := st.nodes[i].v;
      && AuxInversionFor(zero, auxf, node)
      && FiniteTransmitsOnTimeoutFor(impl, node)
      && VirtualTimeoutUpdateFor(impl, node)
      && UnaffectedUpdatesFor(impl, interface, node)
  }

  ghost predicate {:opaque} SoundnessConditionsStrength<Tag(!new), Node(!new), Aux(!new), Message(!new), Argument(!new), ArgumentM(!new), Nondet(!new), InterfaceM(!new)>(
    auxf: Virtual.Map<Tag, Node> -> Aux,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    interface: Physical.Interface<Tag, Node, Aux, Message, ArgumentM, Nondet, InterfaceM>,
    invar: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)> -> bool)
  {
    forall st | invar(st) :: SoundnessConditionsNodes(auxf, impl, interface, st)
  }

  ghost predicate {:opaque} SoundnessConditionsInit<Tag(!new), Node(!new), Aux(!new), Message(!new), Argument(!new), ArgumentM(!new), Nondet(!new), InterfaceM(!new)>(
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>)
  {
    var zero := impl.joint.zero;
    var init := impl.joint.init;
    var initl := impl.local.init;
    forall nodes | Physical.Init(zero, init, initl)(nodes) ::
      && NoTagsZeroAt(zero, nodes)
      && ZeroInitValid(zero, initl, nodes)
  }

  ghost predicate SoundnessConditions<Tag(!new), Node(!new), Aux(!new), Message(!new), Argument(!new), ArgumentM(!new), Nondet(!new), InterfaceM(!new)>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    interface: Physical.Interface<Tag, Node, Aux, Message, ArgumentM, Nondet, InterfaceM>,
    invar: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)> -> bool)
  {
    && Physical.ValidChoice(impl.joint.choice)

    && SoundnessConditionsInvar(delay, sign, impl, interface, invar)
    && SoundnessConditionsInit(impl)
    && SoundnessConditionsStrength(auxf, impl, interface, invar)
  }

  lemma SoundnessFiniteTimeoutReceives<Tag(!new), Node(!new), Aux(!new), Message(!new), Argument(!new), ArgumentM(!new), Nondet(!new), InterfaceM(!new)>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    interface: Physical.Interface<Tag, Node, Aux, Message, ArgumentM, Nondet, InterfaceM>,
    invar: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)> -> bool,
    st: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)>,
    st': Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)>,
    trans: Net.Transition<(Tag, Message), ArgumentM, Nondet>)

    requires Physical.ValidChoice(impl.joint.choice)
    requires SoundnessConditionsNodes(auxf, impl, interface, st)

    requires st' == CSpec(delay, sign, impl, interface).next(st, trans)

    requires Invar(impl.joint.zero, invar)(st)
    requires CSpec(delay, sign, impl, interface).invar(st, trans)

    ensures FiniteTimeoutReceives(impl.local.run)(InterpretState(impl.joint.zero)(st))
  {
    var ast := InterpretState(impl.joint.zero)(st);
    forall i: nat | i < |ast.nodes| && ast.nodes[i].Some?
      ensures Virtual.FiniteTimeoutReceivesFor(impl.local.run, ast.nodes[i].v)
    {
      var anode := ast.nodes[i].v;
      assert st.nodes[i].Some? by {
        reveal ZeroExtend();
      }
      var node := st.nodes[i].v;
      assert anode == ZeroExtendNode(impl.joint.zero, node) by {
        reveal ZeroExtend();
      }
      reveal ZeroExtendNode();
      forall time: nat
        ensures Virtual.FiniteTimeoutReceivesAt(impl.local.run, anode, time)
      {
        if (forall tag :: tag in anode) {
          var txs := imap tag :: |impl.local.run(anode[tag], API.Timeout(time)).1| > 0;
          var repr := set tag | tag in node.m && |impl.local.run(Physical.Lookup(impl.joint.zero, node, tag), API.Timeout(time)).1| > 0;
          assert InfiniteMap.FiniteRepresentation(txs, repr) by {
            assert FiniteTransmitsOnTimeoutFor(impl, st.nodes[i].v) by {
              reveal SoundnessConditionsNodes();
            }
            forall tag
              ensures tag in txs && (txs[tag] <==> tag in repr)
            {
              assert FiniteTransmitsOnTimeoutAt(impl, st.nodes[i].v, tag, time) by {
                reveal FiniteTransmitsOnTimeoutFor();
              }
            }
            reveal InfiniteMap.FiniteRepresentation();
          }
          assert exists repr :: InfiniteMap.FiniteRepresentation(txs, repr);
        }
      }
      reveal Virtual.FiniteTimeoutReceivesFor();
    }
    reveal FiniteTimeoutReceives();
  }

  lemma Soundness<Tag(!new), Node(!new), Aux(!new), Message(!new), Argument(!new), ArgumentM(!new), Nondet(!new), InterfaceM(!new), Carrier(!new)>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    interface: Physical.Interface<Tag, Node, Aux, Message, ArgumentM, Nondet, InterfaceM>,
    invar: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)> -> bool)

    requires SoundnessConditions(delay, sign, auxf, impl, interface, invar)

    ensures Inductive.Refines(
      New<Tag, Node, Aux, Message, ArgumentM, Nondet, Carrier>(impl.joint.zero, invar),
      CSpec(delay, sign, impl, interface),
      ASpec(delay, sign, auxf, impl, interface))
  {
    var vimpl := VirtualizeProgram(impl, auxf);
    var vinterface := VirtualizeInterface(impl.joint.zero, auxf, interface);

    reveal Inductive.Refines();

    var zero := impl.joint.zero;
    var ref := New<Tag, Node, Aux, Message, ArgumentM, Nondet, Carrier>(zero, invar);
    var cspec := CSpec(delay, sign, impl, interface);
    var aspec := ASpec(delay, sign, auxf, impl, interface);

    assert (forall less :: Order.WellFounded(less) ==> Order.WellFounded(ref.lessf(less)));
    forall st
      ensures Inductive.RefinesInit(Inductive.SafeCore(ref), cspec, aspec, st)
    {
      if cspec.init(st) {
        var ast := InterpretState(zero)(st);
        assert Net.Init(delay, Physical.Program(impl, interface).init)(st);
        var init := impl.joint.init;
        var initl := impl.local.init;
        assert Net.Init(delay, Physical.Init(zero, init, initl))(st);
        assert Net.InitSched(delay, st.sched);
        assert Net.InitSched(delay, ast.sched);
        assert Physical.Init(zero, init, initl)(st.nodes);

        reveal SoundnessConditionsInit();
        reveal SoundnessConditionsInvar();
        reveal SoundnessConditionsNodes();
        reveal SoundnessConditionsStrength();
        reveal AuxInversionAt();
        reveal NoTagsZeroAt();

        forall i: nat | i < |st.nodes| && st.nodes[i].Some?
          ensures AuxInversionFor(zero, auxf, st.nodes[i].v)
        {
        }

        Init(zero, auxf, init, initl, st.nodes);
        assert Virtual.Init(ExtendInit(zero, auxf, init), initl)(ZeroExtend(zero, st.nodes));
        ZeroTruncateInvertsExtend(zero, auxf, st.nodes);
        assert aspec.init(ast);

        reveal NoTagsZeroAt();
      }
    }
    forall st, trans
      ensures Inductive.RefinesLocal(Inductive.SafeCore(ref), cspec, aspec, st, trans)
    {
      if ref.invar(st) && cspec.invar(st, trans) {
        var st' := cspec.next(st, trans);
        var ast := InterpretState(zero)(st);
        var ast' := InterpretState(zero)(st');
        var atrans := InterpretTransition(trans);

        reveal SoundnessConditionsInvar();
        reveal SoundnessConditionsStrength();

        SoundnessCompatible(delay, sign, auxf, impl, interface, invar, st, st', trans);
        assert ast' == aspec.next(ast, atrans);
        SoundnessFiniteTimeoutReceives(delay, sign, auxf, impl, interface, invar, st, st', trans);
        assert FiniteTimeoutReceives(impl.local.run)(ast);

        assert NoTagsZeroAt(impl.joint.zero, st'.nodes) by {
          reveal NoTagsZeroAt();
          assert NoTagsZeroAt(impl.joint.zero, st.nodes);

          forall i: nat | i < |st'.nodes| && st'.nodes[i].Some?
            ensures NoTagsZeroFor(zero, st'.nodes[i].v)
          {
            assert NoTagsZeroFor(zero, st.nodes[i].v);
            reveal NoTagsZeroFor();

            reveal Physical.DispatchReceive();
            reveal Physical.ApplyReceiveAll();
          }
        }

        assert ref.invar(st');

        assert aspec.invar(ast, atrans) by {
          reveal ZeroExtend();
          reveal ZeroTruncate();
          reveal NoTagsZeroAt();
          reveal SoundnessConditionsNodes();

          var anodes := ZeroExtend(zero, ZeroTruncate(zero, auxf, ast.nodes));
          forall i: nat | i < |ast.nodes| && ast.nodes[i].Some?
            ensures (ast.nodes[i].v == anodes[i].v)
          {
            ZeroTruncateInvertsExtendNode(zero, st.nodes[i].v);
          }
          assert ZeroExtend(zero, ZeroTruncate(zero, auxf, ast.nodes)) == ast.nodes;
          assert ZeroExtendTruncateInversion(zero, auxf, ast.nodes);

          forall i: nat | i < |st'.nodes| && st'.nodes[i].Some?
            ensures AuxInversionFor(zero, auxf, st'.nodes[i].v)
          {
          }
          assert AuxInversionAt(zero, auxf, st'.nodes) by {
            reveal AuxInversionAt();
          }
          ZeroTruncateInvertsExtend(zero, auxf, st'.nodes);
        }
      }
    }
    assert (forall less, atask, st, st', trans, trans', mu, mu' :: Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu'));

  }
}
