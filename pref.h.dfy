include "std.dfy"
include "api.dfy"
include "net.dfy"
include "spec.dfy"
include "pbft.dfy"
include "label.dfy"
include "principle.dfy"

module ConcreteProposalBase {
  import API
  import Net = Network
  import NetA = SimpleNetwork
  import Impl = ProposalImplementation
  import Spec = SimpleSpec

  type State<Value(==), Sig> = Net.State<Impl.Node<Value, Sig>, Impl.Message<Value, Sig>>
  type Transition<Value(==), Sig> = Net.Transition<Impl.Message<Value, Sig>, Impl.Argument<Value, Sig>, Sig>
  type Task<Value(==), Sig> = Net.Task<Impl.Message<Value, Sig>>

  type T<!Value(==), !Sig> = NetA.T<Impl.Node<Value, Sig>, Impl.Message<Value, Sig>, Impl.Argument<Value, Sig>, Sig>

  ghost function New<Value(!new), Sig(!new,00)>(sign: Net.Signer<Impl.Message<Value, Sig>, Sig>, delay: nat, leader0: nat) : T {
    NetA.New(delay, sign, Impl.Program(leader0))
  }

  lemma TypeCheck<Value(!new), Sig(!new,00)>(sign: Net.Signer<Impl.Message<Value, Sig>, Sig>, delay: nat, leader0: nat) {
    var spec := New(sign, delay, leader0);
    var check: Spec.T<State, Transition, Task> := spec;
  }
}

module ConcreteProposal {
  import Fn = Function
  import Option
  import Quorum
  import Partition
  import Seq

  import Inductive = SpecInductive
  import SimpleInductive

  import API
  import Shared = SharedCode
  import Net = Network
  import NetD = DecoratedNetwork
  import Spec = SimpleSpec
  import Decor = Decoration

  import Base = ConcreteProposalBase
  import Impl = ProposalImplementation

  type Node<Value(==), Sig> = Impl.Node<Value, Sig>
  type Message<Value(==), Sig> = Impl.Message<Value, Sig>
  type Argument<Value(==), Sig> = Impl.Argument<Value, Sig>
  type Interface<Value> = Impl.Metadata<Value>

  type State<Value(==), Sig> = Net.State<Node, Message>
  type Task<Value(==), Sig> = Net.Task<Message>

  type Signer<!Value(==), !Sig> = Net.Signer<Message, Sig>
  type MessageEvent<Value(==), Sig> = Net.MessageEvent<Message>

  datatype Transition<Value, Sig> =
    | Stabilize
    | Tick
    | Noop(dest: nat)
    | Fault(dest: nat, tx: API.Transmit<Message>)
    | Call(dest: nat, arg: Argument, leader: nat, meta: Option.T<Interface>)
    | Timeout(dest: nat, time: nat, meta: Option.T<Interface>)
    | Message(dest: nat, created: nat, src: nat, msg: Message, presig: Sig, leader: nat, meta: Option.T<Interface>, hasq: bool, allq: bool)

  function Localize<Value, Sig>(trans: Transition) : Option.T<Interface> {
    if trans.Call? || trans.Timeout? || trans.Message? then
      trans.meta
    else
      Option.None
  }

  ghost function InvertT<Value, Sig>(trans: Transition) : Net.Transition<Message, Argument, Sig> {
    if trans.Noop? then
      Net.Local(trans.dest, Net.Noop)
    else if trans.Stabilize? then
      Net.Global(Net.Stabilize)
    else if trans.Tick? then
      Net.Global(Net.Tick)
    else if trans.Fault? then
      Net.Local(trans.dest, Net.Fault(trans.tx))
    else if trans.Call? then
      Net.Local(trans.dest, Net.Call(trans.arg))
    else if trans.Timeout? then
      Net.Local(trans.dest, Net.Timeout(trans.time))
    else
      assert trans.Message?;
      Net.Local(trans.dest, Net.Message(trans.created, trans.src, trans.msg, trans.presig))
  }

  ghost function {:opaque} MapDoneVal<Value, Sig>(nodes: seq<Option.T<Node>>, val: Option.T<Value>) : (res: seq<bool>)
    ensures |nodes| == |res|
  {
    seq(|nodes|, (i: nat) requires i < |nodes| => nodes[i].Some? && (nodes[i].v.proposal == Option.Some(val)))
  }

  ghost function Interpret<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, leader0: nat) : (Base.State, Base.Transition) -> Transition {
    (st: Base.State, trans: Base.Transition) =>
      var st' := Base.New(sign, delay, leader0).next(st, trans);
      InterpretAt(sign, delay, st, st', trans)
  }

  ghost function InterpretAt<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, st: Base.State, st': Base.State, trans: Base.Transition) : Transition {
    if trans.Global? then
      if trans.g.Stabilize? then
        Stabilize
      else
        assert trans.g.Tick?;
        Tick
    else
      assert trans.Local?;
      if trans.l.Noop? then
        Noop(trans.dest)
      else if trans.l.Fault? then
        Fault(trans.dest, trans.l.tx)
      else
        assert Net.Receivable(trans.l);
        var meta := if Net.Honest(st, trans.dest) then Impl.NodeInfo(st.nodes[trans.dest].v, Net.AsReceive(sign, trans.l)) else Option.None;

        if trans.l.Call? then
          if Net.Honest(st, trans.dest) then
            var node := st.nodes[trans.dest].v;
            var leader := Shared.NewViewLeader(|st.nodes|, node.leader0, node.view);
            Call(trans.dest, trans.l.arg, leader, meta)
          else
            Call(trans.dest, trans.l.arg, 0, meta)
        else if trans.l.Timeout? then
          Timeout(trans.dest, trans.l.time, meta)
        else
          assert trans.l.Message?;
          var newset := meta.Some? && meta.v.Receive?;
          var honest := Shared.MapSome(st'.nodes);
          var val := Impl.PayloadValue(trans.l.msg.pay);
          var hasq := newset && Quorum.Majority(Partition.Count(honest), Partition.Count(MapDoneVal(st'.nodes, val)));
          var allq := newset && (honest == MapDoneVal(st'.nodes, val));

          if Net.Honest(st, trans.dest) then
            var node := st.nodes[trans.dest].v;
            var leader := Shared.NewViewLeader(|st.nodes|, node.leader0, node.view);
            Message(trans.dest, trans.l.created, trans.l.src, trans.l.msg, trans.l.presig, leader, meta, hasq, allq)
          else
            Message(trans.dest, trans.l.created, trans.l.src, trans.l.msg, trans.l.presig, 0, meta, hasq, allq)
  }

  type T<!Value(==), !Sig> = Spec.T<State, Transition, Task>

  ghost function Decoration<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, leader0: nat) : Decor.Refinement<Base.State, Base.Transition, Transition> {
    Decor.Refinement(relabel := Interpret(sign, delay, leader0), base := InvertT)
  }

  type LabelerT<!Value, !Sig, !P> = NetD.Labeler<Node, Message, Argument, Sig, P, Interface>

  ghost function Labeler<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, leader0: nat) : LabelerT<Value, Sig, Transition> {
    NetD.Labeler(
      decor := Decoration(sign, delay, leader0),
      interface := Impl.NodeInfo,
      localize := Localize)
  }

  ghost function New<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, leader0: nat) : T {
    NetD.Spec(sign, Base.New(sign, delay, leader0), Labeler(sign, delay, leader0))
  }

  ghost function Decorated<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, leader0: nat) : T {
    Decor.Spec(Labeler(sign, delay, leader0).decor, Base.New(sign, delay, leader0))
  }

  lemma Decorates<Value(!new), Sig(!new,00), Carrier(!new)>(sign: Signer, delay: nat, leader0: nat)
    ensures Decor.RefinesT(Decoration(sign, delay, leader0), Base.New(sign, delay, leader0), Fn.Identity<Carrier>)
  {
    reveal NetD.Refines();

    var lblr := Labeler(sign, delay, leader0);
    var net := Base.New(sign, delay, leader0);
    forall st, trans
      ensures NetD.Consistent(sign, net, lblr, st, trans)
    {
      var lbl := lblr.decor.relabel(st, trans);
      assert (Decor.Invar(lblr.decor.relabel, lblr.decor.base, Spec.Embed(net).invar)(st, lbl) ==> NetD.ConsistentInterface(sign, lblr, st, lbl)) by {
        reveal NetD.ConsistentInterface();
      }
      assert (lblr.decor.base(lblr.decor.relabel(st, trans)) == trans);
    }

    NetD.DecoratesT(sign, Base.New(sign, delay, leader0), Labeler(sign, delay, leader0), Fn.Identity<Carrier>);
  }

  lemma Refines<Value(!new), Sig(!new,00), Carrier(!new)>(sign: Signer, delay: nat, leader0: nat)
    ensures SimpleInductive.Refines(
      SimpleInductive.IdentityRefinementT(Fn.Identity<Carrier>),
      Decorated(sign, delay, leader0),
      New(sign, delay, leader0))
  {
    reveal NetD.Refines();
    reveal NetD.ConsistentInterface();
    NetD.SoundnessT(sign, Base.New(sign, delay, leader0), Labeler(sign, delay, leader0), Fn.Identity<Carrier>);
  }
}

module Proposal {
  import Fn = Function
  import Option
  import Partition
  import Quorum

  import Shared = SharedCode

  import Spec = SimpleSpec

  datatype Node<Value> = Node(recv: Option.T<Option.T>)
  datatype Send<Value> = Send(time: nat, v: Option.T)
  datatype State<Value> = State(delay: nat, time: nat, stable: bool, honest: bool, view: nat, leader0: nat, send: Option.T<Send>, nodes: seq<Option.T<Node>>)

  ghost predicate Honest(st: State, i: nat) {
    i < |st.nodes| && st.nodes[i].Some?
  }

  ghost function Init(delay: nat, leader0: nat) : State -> bool {
    (st: State) =>
      var leader := Shared.NewViewLeader(|st.nodes|, st.leader0, st.view);
      && !st.stable
      && st.time == 0
      && st.delay == delay
      && (st.honest == Honest(st, leader))
      && st.leader0 < |st.nodes|
      && st.leader0 == leader0
      && st.send.None?
      && forall i: nat | Honest(st, i) :: st.nodes[i].v.recv.None?
  }

  datatype Clock =
    | Async
    | Timely(deadline: nat)
    
  datatype Transition<Value> =
    | Noop // (timely: bool)
    | Stabilize(clock: Clock)
    | Tick
    | Set(id: nat, v: Option.T)
    | Receive(id: nat, v: Option.T, hasq: bool, allq: bool)

  ghost function Next(st: State, trans: Transition) : State {
    if trans.Noop? then
      st
    else if trans.Stabilize? then
      st.(stable := true)
    else if trans.Tick? then
      st.(time := st.time + 1)
    else if trans.Set? then
      if st.send.None? && st.honest then
        st.(send := Option.Some(Send(st.time, trans.v)))
      else
        st
    else
      assert trans.Receive?;
      var val := if !st.honest then Option.Some(trans.v) else if st.send.Some? then Option.Some(st.send.v.v) else Option.None;
      if Honest(st, trans.id) then
        var node := st.nodes[trans.id].v;
        var node' := if node.recv.None? then node.(recv := val) else node;
        st.(nodes := st.nodes[trans.id := Option.Some(node')])
      else
        st
  }

  datatype Task = 
  | StabilizeF
  | TickF
  | DoneF(id: nat)

  ghost predicate FairReceive(task: Task, st: State)
    requires task.DoneF?
  {
    && Honest(st, task.id)
    && st.honest
    && st.send.Some?
    && st.nodes[task.id].v.recv.None?
  }

  ghost predicate Fair(task: Task, st: State, trans: Transition) {
    if task.StabilizeF? then
      !st.stable ==> trans.Stabilize?
    else if task.TickF? then
      trans.Tick?
    else
      assert task.DoneF?;
      FairReceive(task, st)
      ==>
      && trans.Receive?
      && task.id == trans.id
  }

  type T<!T> = Spec.T<State, Transition, Task>

  function {:opaque} MapReceived<Value(==)>(nodes: seq<Option.T<Node>>, val: Option.T) : (res: seq<bool>)
    ensures |nodes| == |res|
  {
    seq(|nodes|, (i: nat) requires i < |nodes| => nodes[i].Some? && (nodes[i].v.recv == Option.Some(val)))
  }

  ghost function {:opaque} ReceivedNoProposal(nodes: seq<Option.T<Node>>) : (res: seq<bool>)
    ensures |nodes| == |res|
  {
    seq(|nodes|, (id: nat) requires id < |nodes| => nodes[id].Some? && nodes[id].v.recv.None?)
  }

  predicate TimelyProposed(st: State) {
    && st.stable
    && st.honest
    && st.send.Some?
    && st.time <= st.send.v.time + (st.delay + 1)
  }

  ghost predicate Invar(st: State, trans: Transition) {
    var st' := Next(st, trans);
    var honest := Shared.MapSome(st'.nodes);
    var hasq := trans.Receive? && Quorum.Majority(Partition.Count(honest), Partition.Count(MapReceived(st'.nodes, trans.v)));
    var allq := trans.Receive? && (honest == MapReceived(st'.nodes, trans.v));
    var deadline := if st.send.Some? then st.send.v.time + st.delay + 1 else 0;
    var leader := Shared.NewViewLeader(|st.nodes|, st.leader0, st.view);

    // TODO perhaps unnecessary
    // && (trans.Stabilize? ==> (trans.clock == if st.honest && st.send.Some? && st.time <= deadline then Timely(deadline) else Async))

    && (trans.Set? ==> trans.id == leader)

    && (trans.Receive? ==> (trans.hasq == hasq) && (trans.allq == allq))

    && (trans.Receive? && st.honest ==> st.send.Some? && st.send.v.v == trans.v)
    && (trans.Tick? && st.stable && st.honest && st.send.Some? && st.send.v.time + st.delay < st.time ==> (ReceivedNoProposal(st.nodes) == Partition.NoneN(|st.nodes|)))

    // && (trans.Noop? || trans.Receive? ==> (trans.timely == TimelyProposed(st)))
    // && (trans.Receive? ==> (trans.timely == TimelyProposed(st)))

    // && ((trans.Timeout? || (trans.Decide? && !trans.decision.Unanimous?)) && st.stable && TimelyProposed(st) ==> trans.deadline.Some?)
  }

  ghost function New(delay: nat, leader0: nat) : T {
    Spec.T(init := Init(delay, leader0), next := Next, invar := Invar, fair := Fair)
  }
}

module ProposalPackage {
  import Fn = Function
  import Option
  import Seq

  import Impl = ProposalImplementation

  import Base = ConcreteProposalBase
  import Concrete = ConcreteProposal
  import Abstract = Proposal

  import Inductive = SimpleInductive
  import Order

  import NetD = DecoratedNetwork

  import Shared = SharedCode

  ghost function Interpret(trans: Concrete.Transition) : Abstract.Transition {
    var TODO := Abstract.Async;
    if trans.Noop? then
      Abstract.Noop // (TODObool)
    else if trans.Stabilize? then
      Abstract.Stabilize(TODO) // perhaps unnecessary for now; only needed to refine timely flag
    else if trans.Tick? then
      Abstract.Tick
    else if trans.Call? then
      var val := Impl.PayloadValue(trans.arg.pay);
      if trans.meta.Some? && trans.meta.v.Send? && trans.dest == trans.leader then
        Abstract.Set(trans.dest, val)
      else
        Abstract.Noop // (TODObool)
    else if trans.Message? then
      var val := Impl.PayloadValue(trans.msg.pay);
      if trans.meta.Some? && trans.meta.v.Receive? && trans.src == trans.leader then
        Abstract.Receive(trans.dest, val, trans.hasq, trans.allq)
      else
        Abstract.Noop // (TODObool)
    else if trans.Timeout? then
      Abstract.Noop // (TODObool)
    else
      assert trans.Fault?;
      Abstract.Noop // (TODObool)
  }

  ghost function {:opaque} ComputeView(nodes: seq<Option.T<Impl.Node>>) : nat {
    var honest := Shared.MapSome(nodes);
    var idx := Seq.Find(honest);
    if idx < |honest| then
      nodes[idx].v.view
    else
      0
  }

  ghost predicate PreserveView(st: Concrete.State, ast: Abstract.State) {
    ast.view == ComputeView(st.nodes)
  }

  ghost predicate MatchSome(st: Concrete.State, ast: Abstract.State) {
    Shared.MatchSome(st.nodes, ast.nodes)
  }

  ghost predicate {:opaque} Init<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, leader0: nat, interp: Concrete.State -> Abstract.State) {
    forall st, ast | Concrete.New(sign, delay, leader0).init(st) && ast == interp(st) :: MatchSome(st, ast) && PreserveView(st, ast)
  }

  ghost predicate Sound<Value(!new), Sig(!new,00), ConcreteCarrier(!new), AbstractCarrier(!new)>(sign: Concrete.Signer, delay: nat, leader0: nat) {
    exists ref: Inductive.Refinement :: 
      var lessf: Order.T<ConcreteCarrier> -> Order.T<AbstractCarrier> :| true;
      && (ref.lessf == lessf || true)
      && Inductive.Refines(ref, Concrete.New(sign, delay, leader0), Abstract.New(delay, leader0))
      && Init(sign, delay, leader0, ref.interp.st)
      && ref.interp.trans == Interpret
  }
}
