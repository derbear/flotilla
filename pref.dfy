include "std.dfy"
include "api.dfy"
include "net.dfy"
include "spec.dfy"
include "pbft.dfy"
include "label.dfy"
include "principle.dfy"

include "pref.h.dfy"

module AbstractProposalImplementation {
  import Fn = Function

  import BaseSpec = SimpleSpec
  import Decor = Decoration

  import Base = ConcreteProposalBase
  import Concrete = ConcreteProposal
  import Abstract = Proposal

  import Spec2 = ProposalFlow
  import Refinement12 = ProposalToFlow
  import Refinement23 = ProposalFromFlow

  import Inductive = SimpleInductive

  import NetD = DecoratedNetwork

  import Shared = SharedCode
  import Impl = ProposalImplementation

  import Package = ProposalPackage

  lemma Refines<Value(!new), Sig(!new,00), Carrier(!new)>(sign: Concrete.Signer, delay: nat, leader0: nat)
    ensures Package.Sound<Value, Sig, Carrier, Carrier>(sign, delay, leader0)
  {
    var ref12 := Refinement12.New<Value, Sig, Carrier>(delay, leader0);
    var ref23 := Refinement23.New();

    var spec1 := Concrete.New(sign, delay, leader0);
    var spec2 := Spec2.New(delay, leader0);
    var spec3 := Abstract.New(delay, leader0);

    Refinement12.Soundness<Value, Sig, Carrier>(delay, leader0, sign);
    assert Inductive.Refines(ref12, spec1, spec2);

    Refinement23.Soundness<Value, Carrier>(delay, leader0);
    assert Inductive.Refines(ref23, spec2, spec3);

    var ref := Inductive.Compose(ref12, ref23);

    assert Package.Init(sign, delay, leader0, ref.interp.st) by {
      reveal Refinement12.InterpretNodes();
      reveal Refinement23.InterpretNodes();
      reveal Shared.MatchSome();
      reveal Package.Init();
      reveal Package.ComputeView();
      reveal Refinement12.InterpretView();
    }

    Inductive.Transitivity(ref12, ref23, spec1, spec2, spec3);
    assert Inductive.Refines(ref, spec1, spec3);

    var ref' := ref.(interp := ref.interp.(trans := Package.Interpret));
    reveal Fn.Equiv();

    forall pay: Impl.Payload<Value, Sig>
      ensures Impl.PayloadValue(pay) == Impl.PayloadValue(Refinement12.InterpretPayload(pay))
    {
      Refinement12.InterpretPayloadValue(pay);
    }
    Inductive.Congruence(ref, ref', spec1, spec3);
    assert Inductive.Refines(ref', spec1, spec3);

    forall st, ast | Concrete.New(sign, delay, leader0).init(st) && ast == ref'.interp.st(st)
      ensures Package.MatchSome(st, ast)
    {
      reveal Refinement12.InterpretNodes();
      reveal Refinement23.InterpretNodes();
      reveal Shared.MatchSome();
    }
  }
}

module ProposalFlow {
  import Option
  import Partition
  import Quorum

  import Impl = ProposalImplementation
  import Shared = SharedCode

  import API

  import Spec = SimpleSpec

  import ConcreteProposal

  type Node<Value> = Impl.Node<Value, ()>

  datatype State<Value> = State(delay: nat, leader0: nat, view: nat, time: nat, stable: bool, sendt: Option.T<nat>, nodes: seq<Option.T<Node>>)

  ghost function Init(delay: nat, leader0: nat) : State -> bool {
    (st: State) =>
      && (st.delay == delay)
      && !st.stable
      && st.time == 0
      && st.sendt.None?
      && st.leader0 == leader0
      && leader0 < |st.nodes|
      && Impl.NodeConfig(st.nodes, leader0)
      && (forall id: nat | id < |st.nodes| && st.nodes[id].Some? ::
        && st.nodes[id].v.leader0 == st.leader0
        && st.nodes[id].v.view == st.view
        && st.nodes[id].v.peers == |st.nodes|)
  }

  datatype Transition<Value> =
    | Noop
    | Stabilize
    | Tick
    | Timeout(dest: nat, time: nat)
    | Call(dest: nat, pay: Impl.Payload<Value, ()>, leader: nat)
    | Message(dest: nat, src: nat, pay: Impl.Payload<Value, ()>, leader: nat, hasq: bool, allq: bool)

  predicate Honest(st: State, id: nat) {
    && id < |st.nodes|
    && st.nodes[id].Some?
  }

  ghost function AsReceive<Value>(st: State, trans: Transition) : API.Receive<Impl.Message<Value, ()>, Impl.Argument<Value, ()>, ()>
    requires !trans.Noop?
    requires !trans.Stabilize?
    requires !trans.Tick?
    requires (trans.Message? && Honest(st, trans.src)) ==> st.nodes[trans.src].v.start.Some?
  {
    if trans.Timeout? then
      API.Timeout(trans.time)
    else if trans.Call? then
      API.Call(Impl.Argument(trans.pay))
    else
      assert trans.Message?;
      API.Message(trans.src, Impl.Message(trans.pay), ())
  }

  ghost function Next(st: State, trans: Transition) : State {
    if trans.Noop? then
      st
    else if trans.Stabilize? then
      st.(stable := true)
    else if trans.Tick? then
      st.(time := st.time + 1)
    else if !Honest(st, trans.dest) then
      st
    else if trans.Message? && Honest(st, trans.src) && st.nodes[trans.src].v.start.None? then
      st
    else if trans.Call? && Honest(st, trans.dest) && st.nodes[trans.dest].v.start.Some? then
      st
    else
      var leader := Shared.NewViewLeader(peers := |st.nodes|, leader0 := st.leader0, view := st.view);
      var node := st.nodes[trans.dest].v;
      var recv := AsReceive(st, trans);
      var info := Impl.NodeInfo(node, recv);
      var node' := Impl.Run(node, recv).0;
      var sendt := if st.sendt.None? && (node.id == leader) && trans.Call? then Option.Some(st.time) else st.sendt;
      st.(sendt := sendt, nodes := st.nodes[trans.dest := Option.Some(node')])
  }

  ghost predicate TimelyPending(delay: nat, st: State, src: nat, dest: nat) {
    && Honest(st, dest)
    && Honest(st, src)
    && st.nodes[src].v.start.Some?
    && Impl.CheckPayload(|st.nodes|, st.view, st.nodes[src].v.start.v)
    && st.sendt.Some?
    && st.sendt.v + delay < st.time
    && src < |st.nodes|
  }

  ghost predicate LeaderTimelyPendingComplete(delay: nat, leader: nat, st: State) {
    forall dest: nat {:trigger TimelyPending(delay, st, leader, dest)} | TimelyPending(delay, st, leader, dest) :: st.nodes[dest].v.proposal.Some?
  }

  ghost predicate Invar(st: State, trans: Transition) {
    var st' := Next(st, trans);
    var honest := Shared.MapSome(st'.nodes);
    // var pval := Impl.PayloadValue(trans.pay);
    var allq := trans.Message? && (honest == ConcreteProposal.MapDoneVal(st'.nodes, Impl.PayloadValue(trans.pay)));
    var hasq := trans.Message? && Quorum.Majority(Partition.Count(honest), Partition.Count(ConcreteProposal.MapDoneVal(st'.nodes, Impl.PayloadValue(trans.pay))));
    var leader := Shared.NewViewLeader(peers := |st.nodes|, leader0 := st.leader0, view := st.view);

    && (trans.Message? && (trans.src == leader) && Honest(st, leader) ==> (Option.Some(trans.pay) == st.nodes[leader].v.start))

    && (trans.Message? ==> (trans.hasq == hasq) && (trans.allq == allq))

    && (st.stable && trans.Tick? ==> LeaderTimelyPendingComplete(st.delay, leader, st))

    && (trans.Call? || trans.Message? ==> trans.leader == leader)
    && (trans.Call? && Honest(st, trans.dest) ==> st'.nodes[trans.dest].v.start.Some?)
    && (trans.Message? && Honest(st, trans.dest) ==> st'.nodes[trans.dest].v.proposal.Some? && Impl.CheckPayload(|st.nodes|, st.view, trans.pay))
  }

  datatype Task = 
  | StabilizeF
  | TickF
  | MessageF(dest:nat)

  ghost predicate FairMessage(task: Task, st: State)
    requires task.MessageF?
  {
    && Honest(st, task.dest)
    && var leader := Shared.NewViewLeader(peers := |st.nodes|, leader0 := st.leader0, view := st.view);
      && Honest(st, leader)
      && st.nodes[leader].v.start.Some?
      && Impl.CheckPayload(|st.nodes|, st.view, st.nodes[leader].v.start.v)
      && st.nodes[task.dest].v.proposal.None?
  }

  ghost predicate Fair(task: Task, st: State, trans: Transition) {
    if task.StabilizeF? then
      !st.stable ==> trans.Stabilize?
    else if task.TickF? then
      trans.Tick?
    else
      var leader := Shared.NewViewLeader(peers := |st.nodes|, leader0 := st.leader0, view := st.view);
      assert task.MessageF?;
      FairMessage(task, st)
      ==>
      && trans.Message?
      && (trans.dest == task.dest)
      && (trans.src == leader)
  }

  type T<!Value> = Spec.T<State, Transition, Task>

  ghost function New(delay: nat, leader0: nat) : T {
    Spec.T(init := Init(delay, leader0), next := Next, invar := Invar, fair := Fair)
  }
}

module ProposalToFlow {
  import Fn = Function
  import Option
  import Partition
  import Quorum
  import Set
  import Seq

  import Inductive = SimpleInductive
  import Abstraction = SimpleSpecAbstraction
  import Order

  import Net = Network

  import Concrete = ConcreteProposal
  import Abstract = ProposalFlow
  import Impl = ProposalImplementation
  import Shared = SharedCode

  function {:opaque} InterpretView(nodes: seq<Option.T<Concrete.Node>>) : nat {
    var honest := Shared.MapSome(nodes);
    var idx := Seq.Find(honest);
    if idx < |honest| then
      nodes[idx].v.view
    else
      0
  }

  ghost function {:opaque} InterpretProof<Sig>(proof: Shared.Proof<Sig>) : (aproof: Shared.Proof<()>)
    ensures |proof| == |aproof|
  {
    seq(|proof|, (i: nat) requires i < |proof| => if proof[i].Some? then Option.Some(()) else Option.None)
  }

  ghost function InterpretViewReport<Value, Sig>(report: Shared.ViewReport<Value, Sig>) : Shared.ViewReport<Value, ()> {
    if report.ReportNull? then
      Shared.ReportNull(())
    else if report.ReportOld? then
      Shared.ReportOld(val := report.val, view := report.view, proof := InterpretProof(report.proof), sig := ())
    else
      Shared.ReportEntry(proof := InterpretProof(report.proof), sig := ())
  }

  ghost function {:opaque} InterpretViewReports<Value, Sig>(reports: seq<Option.T<Shared.ViewReport<Value, Sig>>>) : (areports: seq<Option.T<Shared.ViewReport<Value, ()>>>)
    ensures |reports| == |areports|
  {
    seq(|reports|, (i: nat) requires i < |reports| => if reports[i].Some? then Option.Some(InterpretViewReport(reports[i].v)) else Option.None)
  }

  ghost function InterpretViewCert<Value, Sig>(cert: Shared.ViewCert<Value, Sig>) : Shared.ViewCert<Value, ()> {
    Shared.ViewCert(val := cert.val, view := cert.view, reports := InterpretViewReports(cert.reports))
  }

  ghost function InterpretPayload<Value, Sig>(pay: Impl.Payload<Value, Sig>) : Impl.Payload<Value, ()> {
    if pay.ClientPayload? then
      Impl.ClientPayload(val := pay.val)
    else
      Impl.NewViewPayload(prev := InterpretViewCert(pay.prev))
  }

  ghost function InterpretNode<Value, Sig>(node: Impl.Node<Value, Sig>) : Impl.Node<Value, ()> {
    Impl.Node(
      peers := node.peers,
      leader0 := node.leader0,
      id := node.id,
      view := node.view,
      start := if node.start.Some? then Option.Some(InterpretPayload(node.start.v)) else Option.None,
      proposal := node.proposal
    )
  }

  ghost function {:opaque} InterpretNodes<Value, Sig>(nodes: seq<Option.T<Impl.Node<Value, Sig>>>) : (anodes: seq<Option.T<Impl.Node<Value, ()>>>)
    ensures |nodes| == |anodes|
  {
    seq(|nodes|, (i: nat) requires i < |nodes| => if nodes[i].Some? then Option.Some(InterpretNode(nodes[i].v)) else Option.None)
  }
      
  ghost function InterpretState<Value, Sig>(leader0: nat) : Concrete.State<Value, Sig> -> Abstract.State<Value> {
    (st: Concrete.State) =>
      var view := InterpretView(st.nodes);
      var leader := Shared.NewViewLeader(peers := |st.nodes|, leader0 := leader0, view := view);
      Abstract.State(
        delay := st.sched.delay,
        leader0 := leader0,
        view := view,
        stable := st.sched.stable,
        time := st.sched.time,
        sendt := if Net.Honest(st, leader) then EarliestMessageFrom(st.sched.pendingm, leader) else Option.None,
        nodes := InterpretNodes(st.nodes))
  }

  ghost function {:opaque} MessagesFromCreatedSet(msgs: set<Net.MessageEvent>, src: nat) : set<nat> {
    set evt | evt in msgs && evt.src == src :: evt.created
  }

  ghost function EarliestMessageFrom(pendingm: set<Net.MessageEvent>, i: nat) : Option.T<nat> {
    var sendts := MessagesFromCreatedSet(pendingm, i);
    if sendts == {} then
      Option.None
    else
      Option.Some(Set.PickMin(sendts))
  }

  ghost function InterpretTransition<Value, Sig>(trans: Concrete.Transition) : Abstract.Transition {
    if trans.Noop? then
      Abstract.Noop
    else if trans.Stabilize? then
      Abstract.Stabilize
    else if trans.Tick? then
      Abstract.Tick
    else if trans.Call? then
      if trans.meta.Some? && trans.meta.v.Send? then
        Abstract.Call(trans.dest, InterpretPayload(trans.arg.pay), trans.leader)
      else
        Abstract.Noop
    else if trans.Message? then
      if trans.meta.Some? && trans.meta.v.Receive? then
        Abstract.Message(trans.dest, trans.src, InterpretPayload(trans.msg.pay), trans.leader, trans.hasq, trans.allq)
      else
        Abstract.Noop
    else if trans.Timeout? then
      Abstract.Timeout(trans.dest, trans.time)
    else
      assert trans.Fault?;
      Abstract.Noop
  }

  type Refinement<!Value(!new), !Sig(!new), !Carrier(!new)> = Inductive.Refinement<
    Concrete.State<Value, Sig>,
    Concrete.Transition<Value, Sig>,
    Concrete.Task<Value, Sig>,
    Carrier,
    Abstract.State<Value>,
    Abstract.Transition<Value>,
    Abstract.Task,
    Carrier>

  ghost predicate {:opaque} PendingMessagesEarly(st: Concrete.State, src: nat) {
    forall evt | evt in st.sched.pendingm :: evt.created <= st.sched.time
  }

  ghost predicate SentMessages(st: Concrete.State, dest: nat, src: nat) {
    && Net.Honest(st, dest)
    && Net.Honest(st, src)
    && st.nodes[src].v.start.Some?
    ==>
    var earliest := EarliestMessageFrom(st.sched.pendingm, src);
    && earliest.Some?
    && earliest.v <= st.sched.time
    && |MatchingMessageEventsAt(st.sched.pendingm, earliest.v, dest, src)| > 0
    && |MatchingMessageEvents(st.sched.pendingm, dest, src)| > 0
  }

  ghost predicate NotSentMessages(st: Concrete.State, src: nat) {
    && Net.Honest(st, src)
    && st.nodes[src].v.start.None?
    ==>
    (MessagesFromCreatedSet(st.sched.pendingm, src) == {})
  }

  ghost predicate {:opaque} NodesInvar(st: Concrete.State, leader0: nat) {
    forall dest | Net.Honest(st, dest) :: NodeIDInvar(st, leader0, dest)
  }

  ghost predicate {:opaque} PendingMessagesInvar<Value(!new), Sig(!new)>(st: Concrete.State) {
    forall evt :: PendingInvar(st, evt)
  }

  ghost predicate {:opaque} SentMessagesInvar(st: Concrete.State) {
    forall dest, src :: SentMessages(st, dest, src)
  }

  ghost predicate {:opaque} NotSentMessagesInvar(st: Concrete.State) {
    forall src :: NotSentMessages(st, src)
  }

  ghost predicate {:opaque} DoneMessagesInvar<Value(!new), Sig(!new)>(st: Concrete.State, leader0: nat) {
    forall evt :: DoneInvar(st, leader0, evt)
  }
  
  ghost function Invar<Value(!new), Sig(!new)>(delay: nat, leader0: nat) : Concrete.State -> bool {
    (st: Concrete.State) =>
      var view := InterpretView(st.nodes);
      var leader := Shared.NewViewLeader(peers := |st.nodes|, leader0 := leader0, view := view);
      && (st.sched.delay == delay)
      && PendingMessagesEarly(st, leader)
      && NodesInvar(st, leader0)
      && PendingMessagesInvar(st)
      && SentMessagesInvar(st)
      && NotSentMessagesInvar(st)
      && DoneMessagesInvar(st, leader0)
  }

  ghost function {:opaque} MatchingMessageEventsAt(evts: set<Net.MessageEvent>, created: nat, dest: nat, src: nat) : set<Net.MessageEvent> {
    set evt | evt in evts && evt.created == created && evt.dest == dest && evt.src == src
  }

  ghost function {:opaque} MatchingMessageEvents(evts: set<Net.MessageEvent>, dest: nat, src: nat) : set<Net.MessageEvent> {
    set evt | evt in evts && evt.dest == dest && evt.src == src
  }

  ghost function Measure<Value, Sig, Carrier>(
    less: Order.T<Carrier>,
    task: Abstract.Task,
    st: Concrete.State<Value, Sig>,
    trans: Concrete.Transition<Value, Sig>,
    mu: Concrete.Task<Value, Sig> -> Carrier)
    : Carrier
  {
    if task.StabilizeF? then
      mu(Net.StabilizeF)
    else if task.TickF? then
      mu(Net.TickF)
    else
      assert task.MessageF?;
      if Net.Honest(st, task.dest) then
        var delay := st.sched.delay;
        var leader0 := st.nodes[task.dest].v.leader0;
        var leader := Shared.NewViewLeader(peers := |st.nodes|, leader0 := leader0, view := st.nodes[task.dest].v.view);
        var ast := InterpretState(leader0)(st);
        if Net.Honest(st, leader) && st.nodes[leader].v.start.Some? then
          var evts := MatchingMessageEvents(st.sched.pendingm, task.dest, leader);
          if |evts| > 0 then
            mu(Net.MessageF(Set.Pick(evts)))
          else
            mu(Net.StabilizeF)
        else
          mu(Net.StabilizeF)
      else
        mu(Net.StabilizeF)
        // TODO might want an option type somewhere to return None values where irrelevant
  }

  ghost function New<Value(!new), Sig(!new), Carrier(!new)>(delay: nat, leader0: nat) : Refinement {
    Inductive.Refinement(
      lessf := Fn.Identity,
      interp := Abstraction.T(InterpretState(leader0), InterpretTransition),
      measure := Measure,
      invar := Invar(delay, leader0))
  }

  lemma SoundnessInit<Value(!new), Sig(!new,00), Carrier(!new)>(leader0: nat, sign: Concrete.Signer, st: Concrete.State<Value, Sig>)
    requires Concrete.New(sign, st.sched.delay, leader0).init(st)
    ensures Invar(st.sched.delay, leader0)(st)
    ensures Abstract.Init(st.sched.delay, leader0)(InterpretState(leader0)(st))
  {
    var ast := InterpretState(leader0)(st);
    reveal MessagesFromCreatedSet();
    
    reveal PendingMessagesEarly();
    reveal NodesInvar();
    reveal PendingMessagesInvar();
    reveal NotSentMessagesInvar();
    reveal SentMessagesInvar();
    reveal DoneMessagesInvar();

    reveal Impl.NodeConfig();
    reveal Impl.NodeConfigAt();

    reveal InterpretView();
    reveal InterpretNodes();

    var honest := Shared.MapSome(st.nodes);
    if Partition.Count(honest) > 0 {
      Partition.Count1(honest);
      var i: nat :| i < |honest| && honest[i];
      Seq.FindFirstTrueAt(honest, i);
      reveal InterpretView();
    } else {
      Partition.CountNone(honest);
      reveal Partition.NoneN();
      forall dest: nat | Net.Honest(st, dest)
        ensures NodeIDInvar(st, leader0, dest)
        ensures ast.nodes[dest].v.view == ast.view
      {
        reveal InterpretNodes();
        assert !honest[dest];
        assert false;
      }
    }
  }

  predicate NodeIDInvar(st: Concrete.State, leader0: nat, id: nat) {
    Net.Honest(st, id)
    ==>
    && (st.nodes[id].v.peers == |st.nodes|)
    && (st.nodes[id].v.leader0 == leader0)
    && (st.nodes[id].v.id == id)
    && (st.nodes[id].v.view == InterpretView(st.nodes))
  }

  predicate PendingInvar(st: Concrete.State, evt: Net.MessageEvent<Concrete.Message>) {
    && evt in st.sched.pendingm
    && Net.Honest(st, evt.src)
    ==>
    && st.nodes[evt.src].v.start.Some?
    && (st.nodes[evt.src].v.start.v == evt.msg.pay)
    && Impl.CheckPayload(|st.nodes|, st.nodes[evt.src].v.view, evt.msg.pay)
  }

  lemma SoundnessNext<Value(!new), Sig(!new,00), Carrier(!new)>(leader0: nat, sign: Concrete.Signer, st: Concrete.State, trans: Concrete.Transition)
    requires Invar(st.sched.delay, leader0)(st)
    requires Concrete.New(sign, st.sched.delay, leader0).invar(st, trans)
    ensures Invar(st.sched.delay, leader0)(Concrete.New(sign, st.sched.delay, leader0).next(st, trans))
  {
    var cspec := Concrete.New(sign, st.sched.delay, leader0);
    var st' := cspec.next(st, trans);

    var view := InterpretView(st.nodes);
    var leader := Shared.NewViewLeader(peers := |st.nodes|, leader0 := leader0, view := view);

    assert InterpretView(st.nodes) == InterpretView(st'.nodes) by {
      assert Shared.MapSome(st.nodes) == Shared.MapSome(st'.nodes);
      reveal InterpretView();
    }

    assert PendingMessagesEarly(st', leader) by {
      reveal PendingMessagesEarly();
    }

    assert NodesInvar(st', leader0) by {
      reveal NodesInvar();

      forall dest | Net.Honest(st', dest)
        ensures NodeIDInvar(st', leader0, dest)
      {
        assert NodeIDInvar(st, leader0, dest);
      }
    }

    assert PendingMessagesInvar(st') by {
      reveal PendingMessagesInvar();

      forall evt
        ensures PendingInvar(st', evt)
      {
        assert NodeIDInvar(st', leader0, evt.src) by {
          reveal NodesInvar();
        }
        assert PendingInvar(st, evt);
      }
    }

    assert NotSentMessagesInvar(st') by {
      reveal NotSentMessagesInvar();
      reveal MessagesFromCreatedSet();
      forall dest: nat
        ensures NotSentMessages(st', dest)
      {
        assert NotSentMessages(st, dest);
      }
    }

    assert SentMessagesInvar(st') by {
      reveal SentMessagesInvar();

      forall dest: nat, src: nat
        ensures SentMessages(st', dest, src)
      {
        var sendts := MessagesFromCreatedSet(st.sched.pendingm, src);
        var sendts' := MessagesFromCreatedSet(st'.sched.pendingm, src);

        var earliest := EarliestMessageFrom(st.sched.pendingm, src);
        var earliest' := EarliestMessageFrom(st'.sched.pendingm, src);

        assert SentMessages(st, dest, src);
        reveal MatchingMessageEvents();
        if Net.Honest(st', dest) && Net.Honest(st', src) && st'.nodes[src].v.start.Some? {
          if st.nodes[src].v.start.Some? {
            assert |MatchingMessageEvents(st.sched.pendingm, dest, src)| > 0;
            var evt :| evt in st.sched.pendingm && evt.dest == dest && evt.src == src;
            assert evt in st'.sched.pendingm;
            assert evt in MatchingMessageEvents(st'.sched.pendingm, dest, src);
            assert |MatchingMessageEvents(st'.sched.pendingm, dest, src)| > 0;

            assert earliest.Some?;
            assert |MatchingMessageEventsAt(st.sched.pendingm, earliest.v, dest, src)| > 0;

            assert sendts <= sendts' by { reveal MessagesFromCreatedSet(); }

            assert earliest'.Some?;
            reveal Set.Min();

            assert earliest'.v in sendts || earliest'.v == st.sched.time by { reveal MessagesFromCreatedSet(); }
            assert earliest'.v <= earliest.v;
            assert earliest == earliest';
            var evt' :| evt' in MatchingMessageEventsAt(st.sched.pendingm, earliest.v, dest, src);
            assert evt' in MatchingMessageEventsAt(st'.sched.pendingm, earliest'.v, dest, src) by {
              reveal MatchingMessageEventsAt();
            }

            assert earliest'.Some?;
            assert |MatchingMessageEventsAt(st'.sched.pendingm, earliest'.v, dest, src)| > 0;
          } else {
            var evt := Net.MessageEvent(created := st.sched.time, dest := dest, src := src, msg := Impl.Message(pay := st'.nodes[src].v.start.v));
            var txs := Impl.Run(st.nodes[src].v, Net.AsReceive(sign, Net.Call(trans.arg))).1;
            assert NodeIDInvar(st, leader0, src) by { reveal NodesInvar(); }
            assert evt == Net.TransmitToMessage(txs, evt.dest, evt.created, evt.src);
            assert evt in st'.sched.pendingm;
            assert evt in MatchingMessageEvents(st'.sched.pendingm, dest, src);
            assert |MatchingMessageEvents(st'.sched.pendingm, dest, src)| > 0;

            assert NotSentMessages(st, src) by { reveal NotSentMessagesInvar(); }
            assert sendts == {};
            assert earliest.None?;
            assert evt.created in sendts' by { reveal MessagesFromCreatedSet(); }
            assert earliest'.Some?;
            assert sendts' == {evt.created} by { reveal MessagesFromCreatedSet(); }
            reveal Set.Min();
            assert evt.created == earliest'.v;
            assert evt in MatchingMessageEventsAt(st'.sched.pendingm, earliest'.v, dest, src) by {
              reveal MatchingMessageEventsAt();
            }
            assert |MatchingMessageEventsAt(st'.sched.pendingm, earliest'.v, dest, src)| > 0;
          }
        }
      }
    }

    assert DoneMessagesInvar(st', leader0) by {
      reveal DoneMessagesInvar();

      forall evt
        ensures DoneInvar(st', leader0, evt)
      {
        assert NodeIDInvar(st, leader0, evt.src) by { reveal NodesInvar(); }
        assert NodeIDInvar(st', leader0, evt.src) by { reveal NodesInvar(); }
        assert NodeIDInvar(st, leader0, evt.dest) by { reveal NodesInvar(); }
        assert NodeIDInvar(st', leader0, evt.dest) by { reveal NodesInvar(); }
        assert DoneInvar(st, leader0, evt);
        if evt in st'.sched.donem && Net.Honest(st', evt.src) {
          assert evt in st.sched.pendingm;
          assert PendingInvar(st, evt) by {
            reveal PendingMessagesInvar();
          }
          assert Impl.CheckPayload(|st.nodes|, st.nodes[evt.src].v.view, evt.msg.pay);
          if Net.Honest(st, evt.dest) {
            assert st.nodes[evt.src].v.view == st.nodes[evt.dest].v.view;
          }
        }
      }
    }
  }

  lemma SoundnessInvar<Value(!new), Sig(!new,00), Carrier(!new)>(leader0: nat, sign: Concrete.Signer, st: Concrete.State, trans: Concrete.Transition)
    requires Invar(st.sched.delay, leader0)(st)
    requires Concrete.New(sign, st.sched.delay, leader0).invar(st, trans)
    requires InterpretState(leader0)(Concrete.New(sign, st.sched.delay, leader0).next(st, trans)) == Abstract.Next(InterpretState(leader0)(st), InterpretTransition(trans))
    ensures Abstract.Invar(InterpretState(leader0)(st), InterpretTransition(trans))
  {
    var ref := New<Value, Sig, Carrier>(st.sched.delay, leader0);
    var cspec := Concrete.New(sign, st.sched.delay, leader0);

    var ast := InterpretState(leader0)(st);
    var atrans := InterpretTransition(trans);

    var leader := Shared.NewViewLeader(peers := |st.nodes|, leader0 := leader0, view := InterpretView(st.nodes));

    if atrans.Call? || atrans.Message? {
      assert NodeIDInvar(st, leader0, atrans.dest) by { reveal NodesInvar(); }
      assert atrans.leader == leader;
    }

    reveal InterpretNodes();

    if atrans.Message? {
      var ast' := Abstract.Next(ast, atrans);
      var honest := Shared.MapSome(ast'.nodes);

      var pval := Impl.PayloadValue(atrans.pay);
      var allq := trans.Message? && Impl.CheckPayload(|ast'.nodes|, ast'.nodes[atrans.dest].v.view, atrans.pay) && (honest == Concrete.MapDoneVal(ast'.nodes, pval));
      var hasq := trans.Message? && Impl.CheckPayload(|ast'.nodes|, ast'.nodes[atrans.dest].v.view, atrans.pay) && Quorum.Majority(Partition.Count(honest), Partition.Count(Concrete.MapDoneVal(ast'.nodes, pval)));

      var st' := cspec.next(st, trans);
      assert Impl.CheckPayload(|ast'.nodes|, ast'.nodes[atrans.dest].v.view, atrans.pay) == Impl.CheckPayload(|st'.nodes|, st'.nodes[atrans.dest].v.view, trans.msg.pay);
      assert Shared.MapSome(ast'.nodes) == Shared.MapSome(st'.nodes);
      assert Concrete.MapDoneVal(ast'.nodes, pval) == Concrete.MapDoneVal(st'.nodes, pval) by {
        reveal Concrete.MapDoneVal();
      }

      assert atrans.allq == allq;
      assert atrans.hasq == hasq;
    }

    if atrans.Message? && (atrans.src == leader) && Abstract.Honest(ast, leader) {
      var evt := Net.MessageEvent(trans.created, trans.dest, trans.src, trans.msg);
      assert PendingInvar(st, evt) by {
        reveal PendingMessagesInvar();
      }
      // assert (Option.Some(atrans.pay) == ast.nodes[leader].v.start);
    }

    if st.sched.stable && trans.Tick? {
      forall dest: nat | Abstract.TimelyPending(st.sched.delay, ast, leader, dest)
        ensures ast.nodes[dest].v.proposal.Some?
      {
        assert NodeIDInvar(st, leader0, leader) by { reveal NodesInvar(); }
        assert NodeIDInvar(st, leader0, dest) by { reveal NodesInvar(); }

        assert SentMessages(st, dest, leader) by { reveal SentMessagesInvar(); }

        var earliest := EarliestMessageFrom(st.sched.pendingm, leader);
        var evt :| evt in MatchingMessageEventsAt(st.sched.pendingm, earliest.v, dest, leader);
        assert evt in st.sched.pendingm && evt.created == earliest.v && evt.dest == dest && evt.src == leader by { reveal MatchingMessageEventsAt(); }
        assert Net.MessageDeliveriesComplete(st.sched, |st.nodes|);
        assert Net.MessageDeliveryComplete(st.sched, |st.nodes|, evt);

        assert Net.MessageDeliveryScheduled(st.sched, |st.nodes|, evt);
        assert evt in st.sched.donem;
        assert DoneInvar(st, leader0, evt) by { reveal DoneMessagesInvar(); }
      }
      assert Abstract.LeaderTimelyPendingComplete(st.sched.delay, leader, ast);
    }
  }

  lemma InterpretLatestClaimIndex<Value, Sig>(reports: seq<Option.T<Shared.ViewReport<Value, Sig>>>)
    ensures Shared.LatestClaimIndex(reports) == Shared.LatestClaimIndex(InterpretViewReports(reports))
  {
    reveal InterpretViewReports();
    reveal InterpretProof();
    reveal Shared.LatestClaimIndex();
    if |reports| > 0 {
      InterpretLatestClaimIndex(reports[1..]);
      assert Shared.LatestClaimIndex(reports[1..]) == Shared.LatestClaimIndex(InterpretViewReports(reports[1..]));
      assert InterpretViewReports(reports[1..]) == InterpretViewReports(reports)[1..];
    }
  }

  lemma InterpretCheckPayload<Value, Sig>(size: nat, view: nat, pay: Impl.Payload)
    ensures Impl.CheckPayload(size, view, pay) == Impl.CheckPayload(size, view, InterpretPayload(pay))
  {
    var apay := InterpretPayload(pay);
    if apay.ClientPayload? {
    } else {
      var part := Shared.ViewCertPartition(pay.prev);
      var apart := Shared.ViewCertPartition(apay.prev);
      assert part == apart by {
        reveal InterpretViewReports();
        reveal Shared.ViewCertPartition();
      }
      reveal InterpretViewReports();

      forall id: nat | id < |apay.prev.reports| && apay.prev.reports[id].Some? && !apay.prev.reports[id].v.ReportNull?
        ensures Shared.ProofPartition(pay.prev.reports[id].v.proof) == Shared.ProofPartition(apay.prev.reports[id].v.proof)
      {
        reveal Shared.ProofPartition();
        reveal InterpretProof();
        assert Shared.ProofPartition(pay.prev.reports[id].v.proof) == Shared.ProofPartition(apay.prev.reports[id].v.proof);
      }
    }
  }

  lemma InterpretPayloadValue<Value, Sig>(pay: Impl.Payload)
    ensures Impl.PayloadValue(pay) == Impl.PayloadValue(InterpretPayload(pay))
  {
    reveal InterpretViewReports();
    if pay.NewViewPayload? {
      InterpretLatestClaimIndex(pay.prev.reports);
    }
  }

  lemma SoundnessLocal<Value(!new), Sig(!new,00), Carrier(!new)>(leader0: nat, sign: Concrete.Signer, st: Concrete.State, trans: Concrete.Transition)
    requires Invar(st.sched.delay, leader0)(st)
    requires Concrete.New(sign, st.sched.delay, leader0).invar(st, trans)
    ensures Abstract.Invar(InterpretState(leader0)(st), InterpretTransition(trans))
    ensures Invar(st.sched.delay, leader0)(Concrete.New(sign, st.sched.delay, leader0).next(st, trans))
    ensures InterpretState(leader0)(Concrete.New(sign, st.sched.delay, leader0).next(st, trans)) == Abstract.Next(InterpretState(leader0)(st), InterpretTransition(trans))
  {
    var ref := New<Value, Sig, Carrier>(st.sched.delay, leader0);
    var cspec := Concrete.New(sign, st.sched.delay, leader0);

    var st' := cspec.next(st, trans);
    var ast' := InterpretState(leader0)(st');
    var ast := InterpretState(leader0)(st);
    var atrans := InterpretTransition(trans);

    SoundnessNext<Value, Sig, Carrier>(leader0, sign, st, trans);

    var leader := Shared.NewViewLeader(peers := |st.nodes|, leader0 := leader0, view := InterpretView(st.nodes));

    var honest := Shared.MapSome(st.nodes);
    var honest' := Shared.MapSome(st'.nodes);
    assert honest == honest';

    assert ast'.view == ast.view by {
      reveal InterpretView();
    }

    assert MessagesFromCreatedSet(st.sched.pendingm, leader) <= MessagesFromCreatedSet(st'.sched.pendingm, leader) by {
      reveal MessagesFromCreatedSet();
    }

    assert PendingMessagesEarly(st, leader);
    forall t: nat | t in MessagesFromCreatedSet(st.sched.pendingm, leader)
      ensures t <= st.sched.time
    {
      reveal PendingMessagesEarly();
      reveal MessagesFromCreatedSet();
      var evt :| evt in st'.sched.pendingm && evt.src == leader && evt.created == t;
    }

    if trans.Fault? || trans.Timeout? || trans.Message? || trans.Call? {
      assert NodeIDInvar(st, leader0, trans.dest) by { reveal NodesInvar(); }
      assert NodeIDInvar(st, leader0, leader) by { reveal NodesInvar(); }

      if ast.sendt.Some? {
        var sendts := MessagesFromCreatedSet(st.sched.pendingm, leader);
        var sendts' := MessagesFromCreatedSet(st'.sched.pendingm, leader);
        assert (sendts' == sendts + {st.sched.time}) || (sendts' == sendts) by {
          reveal MessagesFromCreatedSet();
        }
        if (sendts' == sendts + {st.sched.time}) {
          assert ast'.sendt.v <= ast.sendt.v by {
            reveal Set.Min();
            assert ast.sendt.v in sendts;
          }
          assert ast.sendt.v <= ast'.sendt.v by {
            reveal Set.Min();
            assert ast.sendt.v in sendts;
          }
          assert ast'.sendt == ast.sendt;
        } else {
          assert ast'.sendt == ast.sendt;
        }
        assert ast.sendt == Abstract.Next(ast, atrans).sendt;
        assert ast'.sendt == Abstract.Next(ast, atrans).sendt;
      } else {
        if trans.dest == leader {
          if Net.Honest(st, leader) {
            var sendts := MessagesFromCreatedSet(st.sched.pendingm, leader);
            var sendts' := MessagesFromCreatedSet(st'.sched.pendingm, leader);
            assert sendts == {};

            if trans.Call? && trans.meta.Some? && trans.meta.v.Send? && st.nodes[trans.dest].v.start.None? {
              assert sendts' == {st.sched.time} by {
                reveal MessagesFromCreatedSet();

                var txs := Impl.Run(st.nodes[trans.dest].v, Net.AsReceive(sign, Net.Call(trans.arg))).1;
                assert |txs| > 0;

                assert st.nodes[trans.dest].v.peers == |st.nodes|;
                forall t | t in sendts'
                  ensures st.sched.time == t
                {
                  var evt :| evt in st'.sched.pendingm && evt.src == leader && evt.created == t;
                  if evt in st.sched.pendingm {
                    assert evt.created in sendts;
                    assert false;
                  }
                  assert evt !in st.sched.pendingm;
                  assert evt.dest < |st.nodes|;
                  assert evt == Net.TransmitToMessage(txs, evt.dest, st.sched.time, evt.src);
                }

                var tx := txs[0];
                assert Net.TransmitToMessage(txs, tx.dest, st.sched.time, trans.dest).created in sendts';
                assert sendts' != {};
                Set.AllEqual(sendts', st.sched.time);
                Set.Singleton(sendts', st.sched.time);
              }
              assert ast'.sendt.Some?;
              assert ast'.sendt == Option.Some(st.sched.time);
              assert ast.sendt.None?;
              reveal InterpretNodes();
              assert Abstract.Next(ast, atrans).sendt.Some?;
              assert Abstract.Next(ast, atrans).sendt == Option.Some(st.sched.time);

              assert ast'.sendt == Abstract.Next(ast, atrans).sendt;
            } else {
              // var txs := Impl.Run(st.nodes[trans.dest].v, Net.AsReceive(sign, Net.Call(trans.arg))).1;
              // assert |txs| == 0;

              assert sendts' == {} by {
                reveal MessagesFromCreatedSet();
              }
              if trans.Call? && trans.meta.Some? && trans.meta.v.Send? {
                assert st.nodes[trans.dest].v.start.Some?;
                reveal InterpretNodes();
                assert ast'.sendt == ast.sendt;
                assert Abstract.Next(ast, atrans).sendt == ast.sendt;
                assert ast'.sendt == Abstract.Next(ast, atrans).sendt;
              } else {
                assert ast'.sendt == Abstract.Next(ast, atrans).sendt;
              }
            }
          } else {
            assert ast'.sendt == Abstract.Next(ast, atrans).sendt;
          }
        } else {
          assert MessagesFromCreatedSet(st.sched.pendingm, leader) == MessagesFromCreatedSet(st'.sched.pendingm, leader) by {
            reveal MessagesFromCreatedSet();
          }
          assert ast'.sendt == ast.sendt;
          assert ast'.sendt == Abstract.Next(ast, atrans).sendt;
        }
      }

      assert ast'.sendt == Abstract.Next(ast, atrans).sendt;

      if trans.Message? {
        if Net.Honest(st, trans.dest) {
          InterpretCheckPayload(|st.nodes|, st.nodes[trans.dest].v.view, trans.msg.pay);
        }

        if trans.msg.pay.NewViewPayload? {
          var pay := trans.msg.pay;
          InterpretLatestClaimIndex(pay.prev.reports);
        }

        if Net.Honest(st, trans.src) {
          var evt := Net.MessageEvent(trans.created, trans.dest, trans.src, trans.msg);
          assert evt in st.sched.pendingm;
          assert PendingInvar(st, evt) by {
            reveal PendingMessagesInvar();
          }
        }

        reveal InterpretNodes();
        reveal InterpretViewReports();
        assert ast'.nodes == Abstract.Next(ast, atrans).nodes;
        
      }

      if trans.Call? {
        if Net.Honest(st, trans.dest) {
          InterpretCheckPayload(|st.nodes|, st.nodes[trans.dest].v.view, trans.arg.pay);
        }

        if trans.arg.pay.NewViewPayload? && trans.arg.pay.prev.val.Some? {
          var pay := trans.arg.pay;
          InterpretLatestClaimIndex(pay.prev.reports);
        }

        reveal InterpretNodes();
        reveal InterpretViewReports();
        assert ast'.nodes == Abstract.Next(ast, atrans).nodes;
        
      }
    }

    if trans.Noop? {
      assert ast' == Abstract.Next(ast, atrans);
    } else if trans.Stabilize? {
      assert ast' == Abstract.Next(ast, atrans);
    } else if trans.Tick? {
      assert ast' == Abstract.Next(ast, atrans);
    } else {
      if trans.Call? {
        assert ast' == Abstract.Next(ast, atrans);
      } else if trans.Message? {
        assert ast' == Abstract.Next(ast, atrans);
      } else if trans.Timeout? {
        reveal InterpretNodes();
        assert ast' == Abstract.Next(ast, atrans);
      } else if trans.Fault? {
        reveal InterpretNodes();
        assert ast' == Abstract.Next(ast, atrans);
      }
    } 
    assert ast' == Abstract.Next(ast, atrans);

    SoundnessInvar<Value, Sig, Carrier>(leader0, sign, st, trans);
  }

  predicate DoneInvar(st: Concrete.State, leader0: nat, evt: Net.MessageEvent<Concrete.Message>) {
    var leader := Shared.NewViewLeader(peers := |st.nodes|, leader0 := leader0, view := InterpretView(st.nodes));
    && (evt in st.sched.donem ==> evt in st.sched.pendingm)
    && (
      && evt in st.sched.donem
      && Net.Honest(st, evt.dest)
      && (evt.src == leader)
      && Net.Honest(st, evt.src)
      ==>
      && Impl.CheckPayload(|st.nodes|, st.nodes[evt.dest].v.view, evt.msg.pay)
      && st.nodes[evt.dest].v.proposal.Some?
    )
  }

  lemma SoundnessTask<Value(!new), Sig(!new,00), Carrier(!new)>(leader0: nat, sign: Concrete.Signer, less: Order.T<Carrier>, atask: Abstract.Task, st: Concrete.State, st': Concrete.State, trans: Concrete.Transition, trans': Concrete.Transition, mu: Concrete.Task -> Carrier, mu': Concrete.Task -> Carrier)
    requires Inductive.LivenessAssumptions(New<Value, Sig, Carrier>(st.sched.delay, leader0), Concrete.New(sign, st.sched.delay, leader0), less, st, st', trans, trans', mu, mu')
    ensures Inductive.MeasuresFor(Abstract.Fair, New<Value, Sig, Carrier>(st.sched.delay, leader0).lessf(less), atask, InterpretState(leader0)(st), InterpretTransition(trans), Measure(less, atask, st, trans, mu), Measure(less, atask, st', trans', mu'))
  {
    var ref := New<Value, Sig, Carrier>(st.sched.delay, leader0);
    var cspec := Concrete.New(sign, st.sched.delay, leader0);
    var aspec := Abstract.New(st.sched.delay, leader0);

    var ast := ref.interp.st(st);
    var atrans := ref.interp.trans(trans);
    var amu := ref.measure(less, atask, st, trans, mu);
    var amu' := ref.measure(less, atask, st', trans', mu');

    reveal InterpretNodes();
    if Inductive.LivenessAssumptions(ref, cspec, less, st, st', trans, trans', mu, mu') {
      if atask.StabilizeF? {
        assert Inductive.MeasuresFor(cspec.fair, less, Net.StabilizeF, st, trans, mu(Net.StabilizeF), mu'(Net.StabilizeF));
        assert aspec.fair(atask, ast, atrans) || ref.lessf(less)(amu', amu);
      }
      if atask.TickF? {
        assert Inductive.MeasuresFor(cspec.fair, less, Net.TickF, st, trans, mu(Net.TickF), mu'(Net.TickF));
        assert aspec.fair(atask, ast, atrans) || ref.lessf(less)(amu', amu);
      }
      if atask.MessageF? {
        if Abstract.FairMessage(atask, ast) {
          var view := InterpretView(st.nodes);
          var leader := Shared.NewViewLeader(peers := |st.nodes|, leader0 := leader0, view := view);
          assert NodeIDInvar(st, leader0, atask.dest) by { reveal NodesInvar(); }
          assert NodeIDInvar(st, leader0, leader) by { reveal NodesInvar(); }

          reveal MatchingMessageEvents();
          var evts := MatchingMessageEvents(st.sched.pendingm, atask.dest, leader);
          var evts' := MatchingMessageEvents(st'.sched.pendingm, atask.dest, leader);
          assert SentMessages(st, atask.dest, leader) by { reveal SentMessagesInvar(); }

          assert Net.Honest(st, atask.dest);
          assert Net.Honest(st, leader);
          assert st.nodes[leader].v.start.Some?;

          assert |evts| > 0;
          if trans.Call? {
            assert NodeIDInvar(st, leader0, trans.dest) by { reveal NodesInvar(); }
            assert evts == evts';
          }
          assert evts == evts';
          var evt := Set.Pick(evts);

          var task := Net.MessageF(evt);
          assert Inductive.MeasuresFor(cspec.fair, less, task, st, trans, mu(task), mu'(task));

          if evt in st.sched.donem {
            assert DoneInvar(st, leader0, evt) by { reveal DoneMessagesInvar(); }
            assert st.nodes[atask.dest].v.proposal.Some?;
          }

          if cspec.fair(task, st, trans) {
            assert trans.Message?;
            assert trans.dest == atask.dest;
            InterpretCheckPayload(|st.nodes|, st.nodes[trans.dest].v.view, trans.msg.pay);

            var evt := Net.MessageEvent(trans.created, trans.dest, trans.src, trans.msg);
            assert evt in st.sched.pendingm;
            assert PendingInvar(st, evt) by {
              reveal PendingMessagesInvar();
            }

            assert atrans.Message?;
            assert atrans.dest == atask.dest;
            assert aspec.fair(atask, ast, atrans) || ref.lessf(less)(amu', amu);
          } else {
            assert aspec.fair(atask, ast, atrans) || ref.lessf(less)(amu', amu);
          }
        } else {
          assert aspec.fair(atask, ast, atrans) || ref.lessf(less)(amu', amu);
        }
      }
    }
  }

  lemma Soundness<Value(!new), Sig(!new,00), Carrier(!new)>(delay: nat, leader0: nat, sign: Concrete.Signer)
    ensures Inductive.Refines(New<Value, Sig, Carrier>(delay, leader0), Concrete.New(sign, delay, leader0), Abstract.New(delay, leader0))
  {
    reveal Inductive.Refines();

    var ref := New<Value, Sig, Carrier>(delay, leader0);
    var cspec := Concrete.New(sign, delay, leader0);
    var aspec := Abstract.New(delay, leader0);

    assert (forall less :: Order.WellFounded(less) ==> Order.WellFounded(ref.lessf(less)));

    forall st
      ensures Inductive.RefinesInit(Inductive.SafeCore(ref), cspec, aspec, st)
    {
      if cspec.init(st) {
        SoundnessInit<Value, Sig, Carrier>(leader0, sign, st);
      }
    }

    forall st, trans
      ensures Inductive.RefinesLocal(Inductive.SafeCore(ref), cspec, aspec, st, trans)
    {
      if Invar(delay, leader0)(st) && cspec.invar(st, trans) {
        SoundnessLocal<Value, Sig, Carrier>(leader0, sign, st, trans);
      }
    }

    forall less, atask, st, st', trans, trans', mu, mu'
      ensures Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu')
    {
      var ast := ref.interp.st(st);
      var atrans := ref.interp.trans(trans);
      var amu := ref.measure(less, atask, st, trans, mu);
      var amu' := ref.measure(less, atask, st', trans', mu');
      if Inductive.LivenessAssumptions(ref, cspec, less, st, st', trans, trans', mu, mu') {
        SoundnessTask<Value, Sig, Carrier>(leader0, sign, less, atask, st, st', trans, trans', mu, mu');
      }
    }
  }
}

module ProposalFromFlow {
  import Fn = Function
  import Option
  import Partition

  import Inductive = SimpleInductive
  import Abstraction = SimpleSpecAbstraction
  import Order

  import Concrete = ProposalFlow
  import Abstract = Proposal

  import ConcreteProposal
  import Shared = SharedCode
  import Impl = ProposalImplementation

  ghost function InterpretState(st: Concrete.State) : Abstract.State {
    var leader := Shared.NewViewLeader(peers := |st.nodes|, leader0 := st.leader0, view := st.view);
    var send := if Concrete.Honest(st, leader) && st.sendt.Some? && st.nodes[leader].v.start.Some? then Option.Some(Abstract.Send(st.sendt.v, Impl.PayloadValue(st.nodes[leader].v.start.v))) else Option.None;
    Abstract.State(
      delay := st.delay,
      time := st.time,
      stable := st.stable,
      honest := Concrete.Honest(st, leader),
      leader0 := st.leader0,
      view := st.view,
      send := send,
      nodes := InterpretNodes(st.nodes))
  }

  ghost function {:opaque} InterpretNodes(nodes: seq<Option.T<Concrete.Node>>) : seq<Option.T<Abstract.Node>> {
    seq(|nodes|, (i: nat) requires i < |nodes| => if nodes[i].Some? then Option.Some(Abstract.Node(nodes[i].v.proposal)) else Option.None)
  }

  ghost function Measure<Value, Carrier>(
    less: Order.T<Carrier>,
    task: Abstract.Task,
    st: Concrete.State<Value>,
    trans: Concrete.Transition<Value>,
    mu: Concrete.Task -> Carrier)
    : Carrier
  {
    if task.StabilizeF? then
      mu(Concrete.StabilizeF)
    else if task.TickF? then
      mu(Concrete.TickF)
    else
      assert task.DoneF?;
      mu(Concrete.MessageF(task.id))
  }

  ghost function InterpretTransition(trans: Concrete.Transition) : Abstract.Transition {
    // var TODOtimely := false;
    var TODOclock := Abstract.Async;
    if trans.Noop? then
      Abstract.Noop // (TODOtimely)
    else if trans.Stabilize? then
      Abstract.Stabilize(TODOclock)
    else if trans.Tick? then
      Abstract.Tick
    else if trans.Timeout? then
      Abstract.Noop // (TODOtimely)
    else if trans.Call? then
      if trans.dest == trans.leader then
        var pval := Impl.PayloadValue(trans.pay);
        Abstract.Set(trans.dest, pval)
      else
        Abstract.Noop // (TODOtimely)
    else
      assert trans.Message?;
      if trans.src == trans.leader then
        var pval := Impl.PayloadValue(trans.pay);
        Abstract.Receive(trans.dest, pval, trans.hasq, trans.allq)
      else
        Abstract.Noop // (TODOtimely)
  }

  type Refinement<!Value(!new), !Carrier(!new)> = Inductive.Refinement<
    Concrete.State<Value>,
    Concrete.Transition<Value>,
    Concrete.Task,
    Carrier,
    Abstract.State<Value>,
    Abstract.Transition<Value>,
    Abstract.Task,
    Carrier>

  predicate NodeIDInvar(st: Concrete.State, id: nat) {
    Concrete.Honest(st, id)
    ==>
    && (st.nodes[id].v.peers == |st.nodes|)
    && (st.nodes[id].v.leader0 == st.leader0)
    && (st.nodes[id].v.view == st.view)
    && (st.nodes[id].v.id == id)
    && (st.nodes[id].v.start.Some? ==> Impl.CheckPayload(|st.nodes|, st.view, st.nodes[id].v.start.v))
  }

  ghost predicate {:opaque} NodesInvar(st: Concrete.State) {
    forall dest | Concrete.Honest(st, dest) :: NodeIDInvar(st, dest)
  }

  ghost predicate Invar(st: Concrete.State) {
    var leader := Shared.NewViewLeader(peers := |st.nodes|, leader0 := st.leader0, view := st.view);
    && NodesInvar(st)
    && (Concrete.Honest(st, leader) ==> (st.nodes[leader].v.start.Some? == st.sendt.Some?))
  }

  ghost function New<Value(!new), Carrier(!new)>() : Refinement {
    Inductive.Refinement(
      lessf := Fn.Identity,
      interp := Abstraction.T(InterpretState, InterpretTransition),
      measure := Measure,
      invar := Invar)
  }

  lemma SoundnessInit<Value(!new), Carrier(!new)>(delay: nat, leader0: nat, st: Concrete.State<Value>)
    requires Concrete.New(delay, leader0).init(st)
    ensures Invar(st)
    ensures Abstract.Init(delay, leader0)(InterpretState(st))
  {
    reveal InterpretNodes();
    reveal NodesInvar();

    reveal Impl.NodeConfig();
    reveal Impl.NodeConfigAt();
  }

  lemma SoundnessNext<Value(!new)>(st: Concrete.State, trans: Concrete.Transition)
    requires Invar(st)
    requires Concrete.New(st.delay, st.leader0).invar(st, trans)
    ensures Invar(Concrete.New(st.delay, st.leader0).next(st, trans))
  {
    var cspec := Concrete.New(st.delay, st.leader0);
    var st' := cspec.next(st, trans);
    var leader := Shared.NewViewLeader(peers := |st.nodes|, leader0 := st.leader0, view := st.view);

    assert NodesInvar(st') by {
      reveal NodesInvar();

      forall dest | Concrete.Honest(st', dest)
        ensures NodeIDInvar(st', dest)
      {
        assert NodeIDInvar(st, dest);
      }
    }

    if Concrete.Honest(st', leader) {
      if trans.Call? {
        assert NodeIDInvar(st, trans.dest) by { reveal NodesInvar(); }
      }
      assert NodeIDInvar(st, leader) by { reveal NodesInvar(); }

      assert (st.nodes[leader].v.start.Some? == st.sendt.Some?);
      assert (st'.nodes[leader].v.start.Some? == st'.sendt.Some?);
    }
  }

  lemma SoundnessLocal<Value(!new), Carrier(!new)>(st: Concrete.State, trans: Concrete.Transition)
    requires Invar(st)
    requires Concrete.New(st.delay, st.leader0).invar(st, trans)
    ensures Abstract.Invar(InterpretState(st), InterpretTransition(trans))
    ensures Invar(Concrete.New(st.delay, st.leader0).next(st, trans))
    ensures InterpretState(Concrete.New(st.delay, st.leader0).next(st, trans)) == Abstract.Next(InterpretState(st), InterpretTransition(trans))
  {
    var ref := New<Value, Carrier>();
    var cspec := Concrete.New(st.delay, st.leader0);

    var st' := cspec.next(st, trans);
    var ast' := InterpretState(st');
    var ast := InterpretState(st);
    var atrans := InterpretTransition(trans);

    var leader := Shared.NewViewLeader(peers := |st.nodes|, leader0 := st.leader0, view := st.view);

    SoundnessNext(st, trans);

    if trans.Noop? {
      assert ast' == Abstract.Next(ast, atrans);
    } else if trans.Stabilize? {
      assert ast' == Abstract.Next(ast, atrans);
    } else if trans.Tick? {
      if atrans.Tick? && ast.stable && ast.honest && ast.send.Some? && ast.send.v.time + ast.delay < ast.time {
        forall i: nat | Abstract.Honest(ast, i)
          ensures ast.nodes[i].v.recv.Some?
        {
          reveal InterpretNodes();
          assert NodeIDInvar(st, i) by { reveal NodesInvar(); }
          assert NodeIDInvar(st, leader) by { reveal NodesInvar(); }
          assert Concrete.TimelyPending(st.delay, st, leader, i);
        }
        assert Abstract.ReceivedNoProposal(ast.nodes) == Partition.NoneN(|ast.nodes|) by {
          reveal Abstract.ReceivedNoProposal();
          reveal Partition.NoneN();
        }
      }
      assert ast' == Abstract.Next(ast, atrans);
    } else if trans.Timeout? {
      reveal InterpretNodes();
      assert ast' == Abstract.Next(ast, atrans);
    } else if trans.Call? {
      reveal InterpretNodes();

      assert NodeIDInvar(st, trans.dest) by { reveal NodesInvar(); }
      assert NodeIDInvar(st, leader) by { reveal NodesInvar(); }

      if Concrete.Honest(st, trans.dest) {
        assert st.nodes[trans.dest].v.leader0 == st.leader0;
        assert st.nodes[trans.dest].v.id == trans.dest;
      }
      if Concrete.Honest(st, leader) {
        assert st.nodes[leader].v.leader0 == st.leader0;
        assert st.nodes[leader].v.id == leader;
      }

      if Concrete.Honest(st, leader) {
        assert st.nodes[leader].v.start.Some? == st.sendt.Some?;
        assert st'.nodes[leader].v.start.Some? == st'.sendt.Some?;
      }

      if trans.dest == leader {
        if Concrete.Honest(st, leader) {
          assert ast'.send.Some?;
          assert st'.sendt.Some?;
          assert Abstract.Next(ast, atrans).send.Some?;

          if st.nodes[leader].v.start.None? {
            assert ast'.send.v == Abstract.Next(ast, atrans).send.v;
          } else {
            assert ast'.send.v == Abstract.Next(ast, atrans).send.v;
          }
          assert ast'.send == Abstract.Next(ast, atrans).send;
        } else {
          assert ast'.send == Abstract.Next(ast, atrans).send;
        }
      } else {
        assert ast'.send == ast.send;
        assert ast'.send == Abstract.Next(ast, atrans).send;
      }
      assert ast' == Abstract.Next(ast, atrans);
    } else if trans.Message? {
      assert NodeIDInvar(st, trans.dest) by { reveal NodesInvar(); }
      assert NodeIDInvar(st, leader) by { reveal NodesInvar(); }

      if Concrete.Honest(st, trans.dest) {
        assert st.nodes[trans.dest].v.leader0 == st.leader0;
        assert st.nodes[trans.dest].v.id == trans.dest;
      }
      if Concrete.Honest(st, leader) {
        assert st.nodes[leader].v.leader0 == st.leader0;
        assert st.nodes[leader].v.id == leader;
      }

      if Concrete.Honest(st, leader) {
        assert st.nodes[leader].v.start.Some? == st.sendt.Some?;
        assert st'.nodes[leader].v.start.Some? == st'.sendt.Some?;
      }

      reveal InterpretNodes();
      if trans.src == leader {
        assert Shared.MapSome(ast'.nodes) == Shared.MapSome(st'.nodes);
        var pval := Impl.PayloadValue(trans.pay);
        assert Abstract.MapReceived(ast'.nodes, atrans.v) == ConcreteProposal.MapDoneVal(st'.nodes, pval) by {
          reveal Abstract.MapReceived();
          reveal ConcreteProposal.MapDoneVal();
        }

        if Concrete.Honest(st, trans.dest) {
          if ast.honest {
            if ast.send.Some? {
              assert ast'.send.Some?;
              assert ast'.send == Abstract.Next(ast, atrans).send;

              // assert trans.val == ast.send.v.v;
              // assert pval == ast.send.v.v;

              assert trans.Message?;
              assert Concrete.Honest(st, trans.src);

              assert ast'.nodes[trans.dest].v.recv.Some?;
              assert Abstract.Next(ast, atrans).nodes[trans.dest].v.recv.Some?;

              assert ast'.nodes[trans.dest] == Abstract.Next(ast, atrans).nodes[trans.dest];
              assert ast' == Abstract.Next(ast, atrans);
            } else {
              assert st.nodes[leader].v.start.None?;
              assert st' == st;
              assert ast' == ast;
              assert ast'.nodes[trans.dest] == Abstract.Next(ast, atrans).nodes[trans.dest];
              assert ast' == Abstract.Next(ast, atrans);
            }
          } else {
            assert ast'.nodes[trans.dest].v.recv.Some?;

            assert ast'.nodes[trans.dest] == Abstract.Next(ast, atrans).nodes[trans.dest];
            assert ast' == Abstract.Next(ast, atrans);
          }
        } else {
          assert ast' == Abstract.Next(ast, atrans);
        }
      } else {
        assert ast' == Abstract.Next(ast, atrans);
      }        
    }
  }

  lemma Soundness<Value(!new), Carrier(!new)>(delay: nat, leader0: nat)
    ensures Inductive.Refines(New<Value, Carrier>(), Concrete.New(delay, leader0), Abstract.New(delay, leader0))
  {
    reveal Inductive.Refines();

    var ref := New<Value, Carrier>();
    var cspec := Concrete.New(delay, leader0);
    var aspec := Abstract.New(delay, leader0);

    assert (forall less :: Order.WellFounded(less) ==> Order.WellFounded(ref.lessf(less)));

    forall st
      ensures Inductive.RefinesInit(Inductive.SafeCore(ref), cspec, aspec, st)
    {
      if cspec.init(st) {
        SoundnessInit<Value, Carrier>(delay, leader0, st);
      }
    }

    forall st, trans
      ensures Inductive.RefinesLocal(Inductive.SafeCore(ref), cspec, aspec, st, trans)
    {
      if Invar(st) && cspec.invar(st, trans) {
        SoundnessLocal<Value, Carrier>(st, trans);
      }
    }

    forall less, atask, st, st', trans, trans', mu, mu'
      ensures Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu')
    {
      var ast := ref.interp.st(st);
      var atrans := ref.interp.trans(trans);
      var amu := ref.measure(less, atask, st, trans, mu);
      var amu' := ref.measure(less, atask, st', trans', mu');
      if Inductive.LivenessAssumptions(ref, cspec, less, st, st', trans, trans', mu, mu') {
        if atask.StabilizeF? {
          assert Inductive.MeasuresFor(cspec.fair, less, Concrete.StabilizeF, st, trans, mu(Concrete.StabilizeF), mu'(Concrete.StabilizeF));
          assert aspec.fair(atask, ast, atrans) || ref.lessf(less)(amu', amu);
        }
        if atask.TickF? {
          assert Inductive.MeasuresFor(cspec.fair, less, Concrete.TickF, st, trans, mu(Concrete.TickF), mu'(Concrete.TickF));
          assert aspec.fair(atask, ast, atrans) || ref.lessf(less)(amu', amu);
        }
        if atask.DoneF? {
          var task := Concrete.MessageF(atask.id);
          assert Inductive.MeasuresFor(cspec.fair, less, task, st, trans, mu(task), mu'(task));
          if cspec.fair(task, st, trans) {
            reveal InterpretNodes();

            if Abstract.Honest(ast, task.dest) && ast.nodes[atask.id].v.recv.None? {
              assert st.nodes[task.dest].v.proposal.None?;
            }

            if Abstract.FairReceive(atask, ast) {
              var leader := Shared.NewViewLeader(peers := |st.nodes|, leader0 := st.leader0, view := st.view);
              assert NodeIDInvar(st, task.dest) by { reveal NodesInvar(); }
              assert NodeIDInvar(st, leader) by { reveal NodesInvar(); }
              assert st.nodes[task.dest].v.leader0 == st.leader0;
              assert Concrete.FairMessage(task, st);
            }

            assert aspec.fair(atask, ast, atrans);

            assert aspec.fair(atask, ast, atrans) || ref.lessf(less)(amu', amu);
          } else {
            assert aspec.fair(atask, ast, atrans) || ref.lessf(less)(amu', amu);
          }
        }
      }
    }
  }
}
