include "std.dfy"
include "api.dfy"
include "net.dfy"
include "spec.dfy"
include "pbft.dfy"
include "label.dfy"
include "principle.dfy"
include "specop.dfy"

include "lref.h.dfy"

module LatentPollImplementation {
  import Fn = Function
  import Copair
  import Option

  import BaseSpec = SimpleSpec
  import Decor = Decoration

  import Concrete = ConcreteLatentPollWithRegister
  import Abstract = CompoundQuorum

  import Spec2 = LatentPollFlowWithRegister
  import Refinement12a = LatentToFlow
  import Refinement12 = LatentToFlowWithRegister
  import Refinement23 = LatentFromFlow

  import LatentQuorum

  import Inductive = SimpleInductive

  import NetD = DecoratedNetwork

  import Package = CompoundPollPackage
  import Encapsulate

  import Shared = SharedCode

  type AbstractCarrier<Carrier> = (nat, Copair.T<Carrier, (nat, Carrier)>)

  ghost function Refinement<Value(!new), Sig(!new,00), Carrier(!new)>(delay: nat)
    : Inductive.Refinement<Concrete.State, Concrete.Transition<Value, Sig>, Concrete.Task, Carrier, Abstract.State, Abstract.Transition, Abstract.Task, AbstractCarrier<Carrier>> {
    var ref12 := Refinement12.New<Value, Sig, Carrier>(delay);
    var ref23 := Refinement23.New();
    var ref := Inductive.Compose(ref12, ref23);
    ref.(interp := ref.interp.(trans := Package.Interpret))
  }

  lemma ComputePrevClaimCompatible(cert: Shared.ViewCert)
    ensures LatentQuorum.AbstractAuthSlot(Shared.ComputePrevClaim(cert)) == LatentQuorum.AbstractAuthSlot(Shared.ComputePrevClaim(Refinement12a.InterpretCert(cert)))
  {
    var idx := Shared.LatestClaimIndex(cert.reports);
    var idx' := Shared.LatestClaimIndex(Refinement12a.InterpretReports(cert.reports));
    Refinement12a.InterpretLatestClaimIndex(cert.reports);
    assert idx == idx';

    reveal Refinement12a.InterpretReports();

    assert LatentQuorum.AbstractAuthSlot(Shared.ComputePrevClaim(cert)) == LatentQuorum.AbstractAuthSlot(Shared.ComputePrevClaim(Refinement12a.InterpretCert(cert)));
  }

  lemma Refines<Value(!new), Sig(!new,00), Carrier(!new)>(sign: Concrete.Signer, delay: nat, duration0: nat)
    ensures Package.Sound<Value, Sig, Carrier, AbstractCarrier<Carrier>>(sign, delay, duration0)
  {
    var ref12 := Refinement12.New<Value, Sig, Carrier>(delay);
    var ref23 := Refinement23.New<Value, Copair.T<Carrier, (nat, Carrier)>>();

    var spec1 := Concrete.New<Value, Sig>(sign, delay, duration0);
    var spec2 := Spec2.New<Value>(delay, duration0);
    var spec3 := Abstract.New<Value>(delay, duration0);

    Refinement12.Soundness<Value, Sig, Carrier>(sign, delay, duration0);
    assert Inductive.Refines(ref12, spec1, spec2);

    Refinement23.Soundness<Value, Copair.T<Carrier, (nat, Carrier)>>(delay, duration0);
    assert Inductive.Refines(ref23, spec2, spec3);

    var ref := Inductive.Compose(ref12, ref23);

    assert Package.Init(sign, delay, duration0, ref.interp.st) by {
      reveal Refinement12a.InterpretNodes();
      reveal Refinement23.InterpretNodes();
      reveal Package.Init();
      reveal Shared.MatchSome();
    }

    Inductive.Transitivity(ref12, ref23, spec1, spec2, spec3);
    assert Inductive.Refines(ref, spec1, spec3);

    var ref' := ref.(interp := ref.interp.(trans := Package.Interpret));
    forall x
      ensures ref.interp.trans(x) == ref'.interp.trans(x)
    {
      var goal := ref.interp.trans(x) == ref'.interp.trans(x);
      
      if x.1.Call? && x.1.arg.Start? {
        if ref.interp.trans(x).1.Start? {
          if x.1.meta.Some? && x.1.meta.v.NewStart? {
            if ref.interp.trans(x).1.prev.Some? {
              ComputePrevClaimCompatible(x.1.arg.prev.v);
            }
          }
        }
      }
    }
    reveal Fn.Equiv();
    Inductive.Congruence(ref, ref', spec1, spec3);
    assert Inductive.Refines(ref', spec1, spec3);
  }
}

// module LatentPollImplementation {
//   import Fn = Function
//   import Copair

//   import BaseSpec = SimpleSpec
//   import Decor = Decoration

//   import Concrete = ConcreteLatentPollWithRegister
//   import Abstract = CompoundQuorum

//   import Spec2 = LatentPollFlowWithRegister
//   import Refinement12a = LatentToFlow
//   import Refinement12 = LatentToFlowWithRegister
//   import Refinement23 = LatentFromFlow

//   import Inductive = SimpleInductive

//   import NetD = DecoratedNetwork

//   import Package = CompoundPollPackage
//   import Encapsulate

//   import Shared = SharedCode

//   type AbstractCarrier<Carrier> = (nat, Copair.T<Carrier, (nat, Carrier)>)

//   ghost function Refinement<Value(!new), Sig(!new,00), Carrier(!new)>(delay: nat)
//     : Inductive.Refinement<Concrete.State, Concrete.Transition<Value, Sig>, Concrete.Task, Carrier, Abstract.State, Abstract.Transition, Abstract.Task, AbstractCarrier<Carrier>> {
//     var ref12 := Refinement12.New<Value, Sig, Carrier>(delay);
//     var ref23 := Refinement23.New();
//     var ref := Inductive.Compose(ref12, ref23);
//     ref.(interp := ref.interp.(trans := Package.Interpret))
//   }

//   lemma Refines<Value(!new), Sig(!new,00), Carrier(!new)>(sign: Concrete.Signer, delay: nat, duration0: nat)
//     ensures Package.Sound<Value, Sig, Carrier, AbstractCarrier<Carrier>>(sign, delay, duration0)
//   {
//     var ref12 := Refinement12.New<Value, Sig, Carrier>(delay);
//     var ref23 := Refinement23.New<Value, Copair.T<Carrier, (nat, Carrier)>>();

//     var spec1 := Concrete.New<Value, Sig>(sign, delay, duration0);
//     var spec2 := Spec2.New<Value>(delay, duration0);
//     var spec3 := Abstract.New<Value>(delay, duration0);

//     Refinement12.Soundness<Value, Sig, Carrier>(sign, delay, duration0);
//     assert Inductive.Refines(ref12, spec1, spec2);

//     Refinement23.Soundness<Value, Copair.T<Carrier, (nat, Carrier)>>(delay, duration0);
//     assert Inductive.Refines(ref23, spec2, spec3);

//     var ref := Inductive.Compose(ref12, ref23);

//     assert Package.Init(sign, delay, duration0, ref.interp.st) by {
//       reveal Refinement12a.InterpretNodes();
//       reveal Refinement23.InterpretNodes();
//       reveal Package.Init();
//       reveal Shared.MatchSome();
//     }

//     Inductive.Transitivity(ref12, ref23, spec1, spec2, spec3);
//     assert Inductive.Refines(ref, spec1, spec3);

//     var ref' := ref.(interp := ref.interp.(trans := Package.Interpret));
//     reveal Fn.Equiv();
//     Inductive.Congruence(ref, ref', spec1, spec3);
//     assert Inductive.Refines(ref', spec1, spec3);
//   }
// }

module LatentPollFlow {
  import Option
  import Fn = Function

  import Quorum
  import Partition

  import Spec = SimpleSpec

  import API

  import Impl = ByzantineLatentVotingRoundImplementation
  import Shared = SharedCode

  import Concrete = ConcreteLatentPoll
  import Abstract = LatentQuorum

  type Vote<Value> = Shared.Vote<Value, ()>
  datatype Node<T> = Node(code: Impl.Node<T,()>, sendt: nat)

  datatype State<T> = State(time: nat, view: nat, stable: bool, nodes: seq<Option.T<Node>>)
  
  function RawNode<Value>(node: Node) : Impl.Node<Value, ()> {
    node.code
  }

  ghost predicate NodeInit(peers: nat, duration0: nat, node: Node, view: nat) {
    && Impl.NodeConfigAtView(peers, duration0, RawNode(node), view)
    && (node.sendt == 0)
  }

  ghost function Init(duration0: nat) : State -> bool {
    (st: State) =>
      var honest := Shared.MapSome(st.nodes);
      && Quorum.Supermajority(|honest|, Partition.Count(honest))

      && !st.stable
      && st.time == 0

      && (forall i:nat | Honest(st, i) :: NodeInit(|st.nodes|, duration0, st.nodes[i].v, st.view))
  }

  datatype Transition<Value> =
    | Noop(fault: bool)
    | Stabilize
    | Tick
    | Timeout(dest: nat, time: nat, openq: bool, openm: bool, allx: bool, nullok: bool)
    | Start(dest: nat, prev: Option.T<Shared.ViewCert<Value, ()>>, ok: bool, active: Concrete.Active, openq: bool, wakeup: bool)
    | Claim(dest: nat, val: Value, view: nat, proof: Shared.Proof<()>, fixed: bool)
    | Message(dest: nat, src: nat, slot: Shared.AuthSlot<Value, ()>, active: Concrete.Active, ok: bool, hasq: Option.T<Abstract.AuthSlot>, openq: bool, openm: bool, allx: bool, nullok: bool, allq: bool)

  ghost predicate EntryAccepted<Value>(st: State, trans: Transition) {
    && trans.Message?
    && trans.dest < |st.nodes|
    && st.nodes[trans.dest].Some?
    && trans.src < |st.nodes[trans.dest].v.code.cert.reports|
    && st.nodes[trans.dest].v.code.cert.reports[trans.src].None?
    && !Shared.CheckViewCertNoProofs(st.nodes[trans.dest].v.code.cert)

    && (
      && (trans.slot.AuthEntry? || trans.slot.AuthOld?)
      ==>
      && |trans.slot.proof| == |st.nodes|
      && Shared.CheckProof(trans.slot.proof))

    && (trans.slot.AuthOld? ==> trans.slot.view < st.nodes[trans.dest].v.code.view)
  }

  predicate Honest(st: State, id: nat) {
    && id < |st.nodes|
    && st.nodes[id].Some?
  }

  ghost function AsReceive<Value>(st: State, trans: Transition) : API.Receive<Impl.Message<Value, ()>, Impl.Argument<Value, ()>, ()>
    requires !trans.Noop?
    requires !trans.Stabilize?
    requires !trans.Tick?
  {
    if trans.Timeout? then
      API.Timeout(trans.time)
    else if trans.Start? then
      API.Call(Impl.Start(trans.prev))
    else if trans.Claim? then
      API.Call(Impl.Claim(trans.val, trans.view, trans.proof))
    else
      assert trans.Message?;
      API.Message(trans.src, Impl.Message(trans.slot), ())
  }

  ghost function NodeNext(st: State, trans: Transition) : Option.T<Node>
    requires !trans.Noop?
    requires !trans.Stabilize?
    requires !trans.Tick?
  {
    if !Honest(st, trans.dest) then
      Option.None
    else if trans.Message? && Honest(st, trans.src) && !st.nodes[trans.src].v.code.phase.Late? then
      st.nodes[trans.dest]
    else
      var wrap := st.nodes[trans.dest].v;
      var node := wrap.code;
      var recv := AsReceive(st, trans);
      var info := Impl.NodeInfo(node, recv);
      var node' := Impl.Run(node, recv).0;
      var wrap' := if info.Some? && (info.v.Send? || (info.v.Receive? && info.v.timeout)) then wrap.(code := node', sendt := st.time) else wrap.(code := node');
      Option.Some(wrap')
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
    else
      st.(nodes := st.nodes[trans.dest := NodeNext(st, trans)])
  }

  ghost predicate TimelyPending(delay: nat, st: State, src: nat, dest: nat) {
    && Honest(st, dest)
    && Honest(st, src)
    && st.nodes[src].v.code.phase.Late?
    && st.nodes[src].v.sendt + delay < st.time
    && src < |st.nodes[dest].v.code.cert.reports|
    && !Shared.CheckViewCertNoProofs(st.nodes[dest].v.code.cert)
  }

  ghost predicate VacuousMismatch(src: Node, dest: Node) {
    && src.code.claim.AuthEntry?
    && dest.code.cert.val.Some?
    && (src.code.claim.val != dest.code.cert.val.v)
  }

  ghost predicate {:opaque} AllTimelyPendingComplete(delay: nat, st: State) {
    forall src: nat, dest: nat {:trigger TimelyPending(delay, st, src, dest)} | TimelyPending(delay, st, src, dest) :: st.nodes[dest].v.code.cert.reports[src].Some? || VacuousMismatch(st.nodes[src].v, st.nodes[dest].v)
  }

  predicate AllNodesLate(nodes: seq<Option.T<Node>>) {
    var honest := Shared.MapSome(nodes);
    var timeouts := MapTimedOut(nodes);
    honest == timeouts
  }

  function {:opaque} MapActive(nodes: seq<Option.T<Node>>) : (res: seq<bool>)
    ensures |nodes| == |res|
  {
    seq(|nodes|, (i: nat) requires i < |nodes| => nodes[i].Some? && !nodes[i].v.code.phase.Dormant?)
  }

  function InterpretPhase(nodes: seq<Option.T<Node>>) : Abstract.Phase {
    var honest := Shared.MapSome(nodes);
    var active := MapActive(nodes);
    if honest == active then
      Abstract.Active
    else if Quorum.Majority(Partition.Count(honest), Partition.Count(active)) then
      Abstract.Ambivalent
    else
      Abstract.Blocked
  }

  ghost function {:opaque} MapFixed<Value>(regval: Value, nodes: seq<Option.T<Node>>) : (res: seq<bool>)
    ensures |nodes| == |res|
  {
    // seq(|nodes|, (i: nat) requires i < |nodes| => nodes[i].Some? && (nodes[i].v.code.claim.AuthEntry? || nodes[i].v.code.claim.AuthOld?) && nodes[i].v.code.claim.val == regval)
    seq(|nodes|, (i: nat) requires i < |nodes| => nodes[i].Some? && nodes[i].v.code.claim.AuthEntry? && nodes[i].v.code.claim.val == regval)
  }

  function {:opaque} MapTimedOut(nodes: seq<Option.T<Node>>) : (res: seq<bool>)
    ensures |nodes| == |res|
  {
    seq(|nodes|, (i: nat) requires i < |nodes| => nodes[i].Some? && nodes[i].v.code.phase.Late?)
  }

  function {:opaque} MapSendTimes(nodes: seq<Option.T<Node>>) : (res: seq<Option.T<nat>>)
    ensures |nodes| == |res|
  {
    seq(|nodes|, (i: nat) requires i < |nodes| => if nodes[i].Some? && nodes[i].v.code.phase.Late? then Option.Some(nodes[i].v.sendt) else Option.None)
  }

  function {:opaque} MapNotEntryVote(nodes: seq<Option.T<Node>>) : (res: seq<bool>)
    ensures |nodes| == |res|
  {
    seq(|nodes|, (i: nat) requires i < |nodes| => nodes[i].Some? && nodes[i].v.code.phase.Late? && !nodes[i].v.code.claim.AuthEntry?)
  }

  predicate InterpretOpen(nodes: seq<Option.T<Node>>) {
    var honest := Shared.MapSome(nodes);
    var timeouts := MapTimedOut(nodes);
    Quorum.Majority(Partition.Count(honest), Partition.Count(timeouts))
  }

  predicate InterpretNullOk(nodes: seq<Option.T<Node>>) {
    var honest := Shared.MapSome(nodes);
    // var nvotes := MapNullVote(nodes);
    var nvotes := MapNotEntryVote(nodes);
    Quorum.Majority(Partition.Count(honest), Partition.Count(nvotes))
  }

  ghost predicate InterpretFixed<Value>(val: Value, nodes: seq<Option.T<Node>>) {
    var honest := Shared.MapSome(nodes);
    var fixed := MapFixed(val, nodes);
    Quorum.Majority(Partition.Count(honest), Partition.Count(fixed))
  }

  ghost function AbstractEntry(slot: Shared.AuthSlot) : Abstract.AuthSlot {
    if slot.AuthNull? then
      Abstract.AuthNull
    else if slot.AuthOld? then
      Abstract.AuthOld(val := slot.val, view := slot.view)
    else
      Abstract.AuthEntry(val := slot.val)
  }

  ghost predicate InvarHelper(delay: nat, st: State, trans: Transition) {
    var st' := Next(st, trans);
    var newset := (trans.Claim? || trans.Timeout?) && Honest(st, trans.dest) && st.nodes[trans.dest].v.code.claim.AuthNull? && !st.nodes[trans.dest].v.code.phase.Late?;

    var meta := if trans.Message? && Honest(st, trans.dest) then Impl.NodeInfo(st.nodes[trans.dest].v.code, API.Message(trans.src, Impl.Message(trans.slot), ())) else Option.None;
    var newset1 := trans.Message? && meta.Some? && meta.v.Receive? && meta.v.timeout;
    var newset2 := trans.Timeout? && Honest(st, trans.dest) && !st.nodes[trans.dest].v.code.phase.Late?;
    var newset3 := trans.Message? && meta.Some? && meta.v.Receive? && meta.v.cert.Some?;

    && (trans.Start? ==> trans.wakeup == Honest(st, trans.dest))
    && (trans.Start? && Honest(st, trans.dest) && st.nodes[trans.dest].v.code.prev.None? && trans.ok ==> st'.nodes[trans.dest].v.code.prev == trans.prev)
    && (trans.Start? && Honest(st, trans.dest) && !(st.nodes[trans.dest].v.code.prev.None? && trans.ok) ==> st'.nodes[trans.dest].v.code.prev == st.nodes[trans.dest].v.code.prev)

    && ((st.stable && trans.Tick?) ==> AllTimelyPendingComplete(delay, st))
    && (trans.Start? || trans.Message? ==> (Concrete.InterpretPhase(trans.active) == InterpretPhase(st'.nodes)))

    && (trans.Claim? ==> (newset && InterpretFixed(trans.val, st'.nodes)) == trans.fixed)

    && (trans.Timeout? ==> (trans.openq == InterpretOpen(st'.nodes)))
    && (trans.Timeout? && trans.openq ==> (trans.nullok == (newset && InterpretNullOk(st'.nodes))))
    && (trans.Timeout? ==> (trans.allx == (newset2 && (Shared.MapSome(st'.nodes) == MapTimedOut(st'.nodes)))))

    && (trans.Message? ==> (trans.ok == EntryAccepted(st, trans)))
    && (trans.Message? && trans.ok && trans.slot.AuthOld? ==> trans.slot.view < st.view)
    && (trans.Message? && Honest(st, trans.src) && trans.slot.AuthOld? ==> trans.slot.view < st.view)

    && (trans.Message? && !Honest(st, trans.dest) ==> trans.hasq.None?)
    && (trans.Message? && Honest(st, trans.dest) ==> (trans.hasq.Some? == (!Shared.CheckViewCertNoProofs(st.nodes[trans.dest].v.code.cert) && Shared.CheckViewCertNoProofs(st'.nodes[trans.dest].v.code.cert))))
    && (trans.Message? && Honest(st, trans.dest) && trans.hasq.Some? ==> (trans.hasq.v == AbstractEntry(Shared.LatestClaim(st'.nodes[trans.dest].v.code.cert))))

    && (trans.Message? && Honest(st, trans.src) ==> st.nodes[trans.src].v.code.phase.Late?)
    && (trans.Message? && Honest(st, trans.src) ==> (trans.slot == Impl.ComputeClaim(st.nodes[trans.src].v.code.claim, st.nodes[trans.src].v.code.prev)))
    && (trans.Start? || trans.Message? ==> (trans.openq == InterpretOpen(st'.nodes)))
    && (trans.Message? || trans.Timeout? ==> (trans.openm == (InterpretOpen(st.nodes) == trans.openq)))
    && (trans.Message? ==> (trans.nullok == (newset1 && InterpretNullOk(st'.nodes))))
    && (trans.Message? ==> (trans.allx == (newset1 && (Shared.MapSome(st'.nodes) == MapTimedOut(st'.nodes)))))
    && (trans.Message? ==> (trans.allq == (newset3 && AllCertsReceived(st'))))

    && (trans.Message? && Honest(st, trans.src) && (trans.slot.AuthEntry? || trans.slot.AuthOld?) ==>
      && (|trans.slot.proof| == |st.nodes|)
      && Shared.CheckProof(trans.slot.proof))
  }

  ghost predicate {:opaque} AllCertsReceived(st: State) {
    forall i: nat | i < |st.nodes| && Honest(st, i) :: Shared.CheckViewCertNoProofs(st.nodes[i].v.code.cert)
  }

  ghost function Invar(delay: nat) : (State, Transition) -> bool {
    (st: State, trans: Transition) => InvarHelper(delay, st, trans)
  }

  datatype Task = 
  | StabilizeF
  | TickF
  | MessageF(dest:nat, src:nat)

  ghost predicate FairMessage(task: Task, st: State, trans: Transition)
    requires task.MessageF?
  {
    && Honest(st, task.dest)
    && Honest(st, task.src)
    && !st.nodes[task.src].v.code.phase.Dormant?
    && task.src < |st.nodes[task.dest].v.code.cert.reports|
    && st.nodes[task.dest].v.code.cert.reports[task.src].None?
    && !Shared.CheckViewCertNoProofs(st.nodes[task.dest].v.code.cert)
    && !VacuousMismatch(st.nodes[task.src].v, st.nodes[task.dest].v)
  }

  ghost predicate Fair(task: Task, st: State, trans: Transition) {
    if task.StabilizeF? then
      !st.stable ==> trans.Stabilize?
    else if task.TickF? then
      trans.Tick?
    else
      assert task.MessageF?;
      FairMessage(task, st, trans)
      ==>
      && trans.Message?
      && task.dest == trans.dest
      && task.src == trans.src
  }

  type T<!T> = Spec.T<State, Transition, Task>

  ghost function New(delay: nat, duration0: nat) : T {
    Spec.T(init := Init(duration0), next := Next, invar := Invar(delay), fair := Fair)
  }
}

module LatentToFlow {
  import Fn = Function
  import Set
  import Seq
  import Option

  import Quorum
  import Partition

  import Inductive = SimpleInductive
  import Order
  import Orders
  import Abstraction = SimpleSpecAbstraction

  import API
  import Concrete = ConcreteLatentPoll
  import Abstract = LatentPollFlow
  import Net = Network
  import Impl = ByzantineLatentVotingRoundImplementation
  import Shared = SharedCode

  ghost function InterpretVote<T,Sig>(vote:Shared.Vote) : Shared.Vote<T,()> {
    Shared.Vote(cand := vote.cand, sig := ())
  }

  ghost function {:opaque} MessagesFromCreatedSet(msgs: set<Net.MessageEvent>, src: nat) : set<nat> {
    set evt | evt in msgs && evt.src == src :: evt.created
  }

  ghost function {:opaque} MessagesBetweenCreatedSet(msgs: set<Net.MessageEvent>, src: nat, dest: nat) : set<nat> {
    set evt | evt in msgs && evt.src == src && evt.dest == dest :: evt.created
  }

  ghost function EarliestMessageFrom(pendingm: set<Net.MessageEvent>, i: nat) : Option.T<nat> {
    var sendts := MessagesFromCreatedSet(pendingm, i);
    if sendts == {} then
      Option.None
    else
      Option.Some(Set.PickMin(sendts))
  }

  ghost function InterpretSendTimeFor(pendingm: set<Net.MessageEvent>, i:nat) : nat {
    var earliest := EarliestMessageFrom(pendingm, i);
    if earliest.Some? then earliest.v else 0
  }

  ghost function InterpretReport<Value, Sig>(report: Shared.ViewReport<Value, Sig>) : Shared.ViewReport<Value, ()> {
    if report.ReportNull? then
      Shared.ReportNull(())
    else if report.ReportOld? then
      Shared.ReportOld(val := report.val, view := report.view, proof := InterpretProof(report.proof), sig := ())
    else
      Shared.ReportEntry(proof := InterpretProof(report.proof), sig := ())
  }

  ghost function {:opaque} InterpretReports<Value, Sig>(reports: seq<Option.T<Shared.ViewReport<Value, Sig>>>) : (areports: seq<Option.T<Shared.ViewReport<Value, ()>>>)
    ensures |reports| == |areports|
  {
    seq(|reports|, (i: nat) requires i < |reports| => if reports[i].Some? then Option.Some(InterpretReport(reports[i].v)) else Option.None)
  }

  ghost function InterpretCert<Value, Sig>(cert: Shared.ViewCert<Value, Sig>) : Shared.ViewCert<Value, ()> {
    Shared.ViewCert(val := cert.val, view := cert.view, reports := InterpretReports(cert.reports))
  }

  // ghost function InterpretReport<Value, Sig>(report: Shared.ViewReport<Value, Sig>) : Shared.ViewReport<Value, ()> {
  //   if report.ReportNull? then
  //     Shared.ReportNull(())
  //   else
  //     Shared.ReportEntry(InterpretProof(report.proof), ())
  // }

  // ghost function {:opaque} InterpretReports<Sig>(reports: seq<Option.T<Shared.ViewReport>>) : seq<Option.T<Shared.ViewReport<()>>> {
  //   seq(|reports|, (i: nat) requires i < |reports| => if reports[i].Some? then Option.Some(InterpretReport(reports[i].v)) else Option.None)
  // }

  // ghost function InterpretCert<Value, Sig>(cert: Shared.ViewCert) : Shared.ViewCert<Value, ()> {
  //   Shared.ViewCert(cert.val, InterpretReports(cert.reports))
  // }

  ghost function InterpretNode<Value, Sig>(nodes: seq<Option.T<Concrete.Node>>, pendingm: set<Concrete.MessageEvent>, i: nat) : Option.T<Abstract.Node<Value>> {
    if i < |nodes| && nodes[i].Some? then
      var node := nodes[i].v;
      var prev := if node.prev.Some? then Option.Some(InterpretCert(node.prev.v)) else Option.None;
      var code := Impl.Node(duration0 := node.duration0, view := node.view, phase := node.phase, claim := InterpretSlot(node.claim), cert := InterpretCert(node.cert), prev := prev);
      var sendt := InterpretSendTimeFor(pendingm, i);
      Option.Some(Abstract.Node(code := code, sendt := sendt))
    else
      Option.None
  }

  ghost function {:opaque} InterpretNodes(nodes: seq<Option.T<Concrete.Node>>, pendingm: set<Concrete.MessageEvent>) : (res: seq<Option.T<Abstract.Node>>)
    ensures |res| == |nodes|
  {
    seq(|nodes|, (i: nat) requires i < |nodes| => InterpretNode(nodes, pendingm, i))
  }

  ghost function {:opaque} InterpretView(nodes: seq<Option.T<Concrete.Node>>) : nat {
    var honest := Shared.MapSome(nodes);
    var idx := Seq.Find(honest);
    if idx < |honest| then
      nodes[idx].v.view
    else
      0
  }

  ghost function InterpretState(st: Concrete.State) : Abstract.State {
    Abstract.State(view := InterpretView(st.nodes), time := st.sched.time, stable := st.sched.stable, nodes := InterpretNodes(st.nodes, st.sched.pendingm))
  }

  ghost function {:opaque} InterpretProof<Sig>(proof: Shared.Proof<Sig>) : Shared.Proof<()> {
    seq(|proof|, (i: nat) requires i < |proof| => if proof[i].Some? then Option.Some(()) else Option.None)
  }

  ghost function InterpretSlot<Value, Sig>(slot: Shared.AuthSlot) : Shared.AuthSlot<Value, ()> {
    if slot.AuthNull? then
      Shared.AuthNull
    else if slot.AuthOld? then
      Shared.AuthOld(slot.val, slot.view, InterpretProof(slot.proof))
    else
      Shared.AuthEntry(slot.val, InterpretProof(slot.proof))
  }

  ghost function InterpretTransition<Value, Sig>(trans: Concrete.Transition) : Abstract.Transition {
    if trans.Noop? then
      Abstract.Noop(fault := false)
    else if trans.Stabilize? then
      Abstract.Stabilize
    else if trans.Tick? then
      Abstract.Tick
    else if trans.Call? then
      if trans.arg.Start? then
        var prev := if trans.arg.prev.Some? then Option.Some(InterpretCert(trans.arg.prev.v)) else Option.None;
        Abstract.Start(dest := trans.dest, prev := prev, ok := trans.meta.Some? && trans.meta.v.NewStart?, active := trans.active, openq := trans.openq, wakeup := trans.honest)
      else 
        assert trans.arg.Claim?;
        Abstract.Claim(trans.dest, trans.arg.val, trans.arg.view, InterpretProof(trans.arg.proof), trans.fixed)
    else if trans.Message? then
      var ok := trans.meta.Some? && trans.meta.v.Receive?;
      // var hasq := if ok && trans.meta.v.cert.Some? then Option.Some(trans.meta.v.cert.v.val) else Option.None;
      var hasq := if ok && trans.meta.v.cert.Some? then Option.Some(Abstract.AbstractEntry(Shared.LatestClaim(trans.meta.v.cert.v))) else Option.None;
      Abstract.Message(trans.dest, trans.src, InterpretSlot(trans.msg.slot), trans.active, ok, hasq, trans.openq, trans.openm, trans.allx, trans.nullok, trans.allq)
    else if trans.Timeout? then
      Abstract.Timeout(trans.dest, trans.time, trans.openq, trans.openm, trans.allx, trans.nullok)
    else
      assert trans.Fault?;
      Abstract.Noop(fault := true)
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
    : (nat, Carrier)
  {
    if task.StabilizeF? then
      (0, mu(Net.StabilizeF))
    else if task.TickF? then
      (0, mu(Net.TickF))
    else
      assert task.MessageF?;
      var ast := InterpretState(st);
      if Net.Honest(st, task.src) then
        if st.nodes[task.src].v.phase.Early? then
          var node := st.nodes[task.src].v;
          var duration := Shared.NewViewDuration(peers := |st.nodes|, duration0 := node.duration0, view := node.view);
          var tevt := Net.TimeoutEvent(created := duration + node.phase.clock + 1, dest := task.src);
          (1, mu(Net.TimeoutF(tevt)))
        else
          var evts := MatchingMessageEvents(st.sched.pendingm, task.dest, task.src);
          if |evts| > 0 then
            (0, mu(Net.MessageF(Set.Pick(evts))))
          else
            (0, mu(Net.StabilizeF))
      else
        (0, mu(Net.StabilizeF))
        // TODO might want an option type somewhere to return None values where irrelevant
  }

  type Refinement<!Value, !Sig, !Carrier> = Inductive.Refinement<
    Concrete.State<Value, Sig>,
    Concrete.Transition<Value, Sig>,
    Concrete.Task<Value, Sig>,
    Carrier,
    Abstract.State<Value>,
    Abstract.Transition<Value>,
    Abstract.Task,
    (nat, Carrier)>

  ghost predicate DoneMessageInvar<Value, Sig>(st: Concrete.State, evt: Concrete.MessageEvent) {
    && evt in st.sched.pendingm
    && (
      && Net.Honest(st, evt.src)
      && Net.Honest(st, evt.dest)
      ==>
      var cert := st.nodes[evt.dest].v.cert;
      && evt.src < |cert.reports|
      && (Shared.CheckViewCertNoProofs(cert) || cert.reports[evt.src].Some? || (evt.msg.slot.AuthEntry? && cert.val.Some? && evt.msg.slot.val != cert.val.v)))
  }

  ghost predicate {:opaque} DoneMessagesInvar<Value(!new), Sig(!new)>(st: Concrete.State) {
    forall evt | evt in st.sched.donem :: DoneMessageInvar(st, evt)
  }

  ghost predicate MatchingMessageEventTo(st: Concrete.State, dest: nat, src: nat, created: nat) {
    exists evt :: evt in MatchingMessageEvents(st.sched.pendingm, dest, src) && (evt.created == created)
  }

  ghost predicate {:opaque} MatchingBroadcastFrom(st: Concrete.State, src: nat, created: nat) {
    && Net.Honest(st, src)
    && forall dest: nat | dest < |st.nodes[src].v.cert.reports| :: MatchingMessageEventTo(st, dest, src, created)
  }

  ghost predicate {:opaque} ExistsReportEntryInCert(cert: Shared.ViewCert) {
    exists src: nat ::
      && src < |cert.reports|
      && cert.reports[src].Some?
      && cert.reports[src].v.ReportEntry?
  }

  ghost predicate NodeInvar(st: Concrete.State, id: nat) {
    var earliest := EarliestMessageFrom(st.sched.pendingm, id);
    && Net.Honest(st, id)
    ==>
    var node := st.nodes[id].v;
    var duration := Shared.NewViewDuration(peers := |st.nodes|, duration0 := node.duration0, view := node.view);

    && (node.view == InterpretView(st.nodes))

    && !node.claim.AuthOld?
    && ((node.claim.AuthEntry?) ==>
      && |node.claim.proof| == |st.nodes|
      && Shared.CheckProof(node.claim.proof))

    && (node.prev.Some? ==> 
      && Shared.CheckPrevViewCert(|node.cert.reports|, node.view, node.prev.v)
      && node.prev.v.view < node.view)

    && (|node.cert.reports| == |st.nodes|)
    && (node.cert.val.Some? ==> ExistsReportEntryInCert(node.cert))

    && (node.phase.Early? ==> Net.TimeoutEvent(created := duration + node.phase.clock + 1, dest := id) !in st.sched.donet)
    && (node.phase.Late? ==> earliest.Some? && MatchingBroadcastFrom(st, id, earliest.v))
    && (!node.phase.Late? ==> (MessagesFromCreatedSet(st.sched.pendingm, id) == {}))
  }

  ghost predicate {:opaque} NodesInvar<Value(!new), Sig(!new)>(st: Concrete.State) {
    forall i: nat | i < |st.nodes| :: NodeInvar(st, i)
  }

  ghost predicate PendingMessageInvar<Value(!new), Sig(!new)>(st: Concrete.State, evt: Concrete.MessageEvent) {
    && evt in st.sched.pendingm
    && Net.Honest(st, evt.src)
    ==>
    && st.nodes[evt.src].v.phase.Late?
    // && (evt.msg.slot == st.nodes[evt.src].v.claim)
    && (evt.msg.slot == Impl.ComputeClaim(st.nodes[evt.src].v.claim, st.nodes[evt.src].v.prev))
    && (!evt.msg.slot.AuthNull? ==>
      && |evt.msg.slot.proof| == |st.nodes|
      && Shared.CheckProof(evt.msg.slot.proof))
  }

  ghost predicate {:opaque} PendingMessagesInvar<Value(!new), Sig(!new)>(st: Concrete.State) {
    forall evt | evt in st.sched.pendingm :: PendingMessageInvar(st, evt)
  }

  ghost predicate {:opaque} InternalInvar<Value(!new), Sig(!new)>(st: Concrete.State) {
    && (forall evt | evt in st.sched.pendingm && !evt.msg.slot.AuthNull? && Net.Honest(st, evt.src) :: 
      && Shared.CheckProof(evt.msg.slot.proof)
      && |evt.msg.slot.proof| == |st.nodes|
      && (evt.msg.slot.AuthOld? ==> evt.msg.slot.view < st.nodes[evt.src].v.view))

    && (forall i: nat | Net.Honest(st, i) && !st.nodes[i].v.claim.AuthNull? ::
      var node := st.nodes[i].v;
      && Shared.CheckProof(node.claim.proof)
      && |node.claim.proof| == |st.nodes|)

    && (forall i: nat, tevt | Net.Honest(st, i) && st.nodes[i].v.phase.Dormant? && tevt in st.sched.donet && tevt.dest == i :: st.nodes[i].v.phase.clock >= tevt.created)
  }

  ghost function Invar<Value(!new), Sig(!new)>(delay: nat) : Concrete.State -> bool {
    (st:Concrete.State) =>
      && st.sched.delay == delay
      && NodesInvar(st)
      && PendingMessagesInvar(st)
      && DoneMessagesInvar(st)
      && InternalInvar(st)
  }

  ghost function New<Value(!new), Sig(!new), Carrier(!new)>(delay: nat) : Refinement {
    Inductive.Refinement(
      lessf := Orders.NatThen,
      interp := Abstraction.T(InterpretState, InterpretTransition),
      measure := Measure,
      invar := Invar(delay))
  }

  lemma SoundnessAllCertsReceived(st: Concrete.State)
    ensures Concrete.AllCertsReceived(st) == Abstract.AllCertsReceived(InterpretState(st))
  {
    var ast := InterpretState(st);
    if Concrete.AllCertsReceived(st) {
      forall i: nat | i < |ast.nodes| && Abstract.Honest(ast, i)
        ensures Shared.CheckViewCertNoProofs(ast.nodes[i].v.code.cert)
      {
        assert Net.Honest(st, i) by {
          reveal InterpretNodes();
        }
        reveal InterpretReports();
        reveal Shared.ViewCertPartition();
        var cpart := Shared.ViewCertPartition(st.nodes[i].v.cert);
        var apart := Shared.ViewCertPartition(ast.nodes[i].v.code.cert);
        assert cpart == apart by {
          reveal InterpretNodes();
        }
        assert Shared.CheckViewCertNoProofs(st.nodes[i].v.cert) by {
          reveal Concrete.AllCertsReceived();
        }
      }
      assert Abstract.AllCertsReceived(ast) by {
        reveal Abstract.AllCertsReceived();
      }
    }
    if Abstract.AllCertsReceived(ast) {
      forall i: nat | i < |st.nodes| && Net.Honest(st, i)
        ensures Shared.CheckViewCertNoProofs(st.nodes[i].v.cert)
      {
        assert Abstract.Honest(ast, i) by {
          reveal InterpretNodes();
        }
        reveal InterpretReports();
        reveal Shared.ViewCertPartition();
        var cpart := Shared.ViewCertPartition(st.nodes[i].v.cert);
        var apart := Shared.ViewCertPartition(ast.nodes[i].v.code.cert);
        assert cpart == apart by {
          reveal InterpretNodes();
        }
        assert Shared.CheckViewCertNoProofs(ast.nodes[i].v.code.cert) by {
          reveal Abstract.AllCertsReceived();
        }
      }
      assert Concrete.AllCertsReceived(st) by {
        reveal Concrete.AllCertsReceived();
      }
    }
  }

  lemma SoundnessLocalMessageInvarAllTimedOut<Value(!new), Sig(!new,00)>(delay: nat, duration0: nat, sign: Concrete.Signer, st: Concrete.State, trans: Concrete.Transition)
    requires trans.Message?
    requires Invar(delay)(st)
    requires Concrete.New(sign, delay, duration0).invar(st, trans)
    requires InterpretState(Concrete.New(sign, delay, duration0).next(st, trans)) == Abstract.Next(InterpretState(st), InterpretTransition(trans))
    ensures
      var cspec := Concrete.New(sign, delay, duration0);
      var st' := cspec.next(st, trans);
      var ast' := InterpretState(st');
      var ast := InterpretState(st);
      var atrans := InterpretTransition(trans);
      var meta := if atrans.Message? && Abstract.Honest(ast, atrans.dest) then Impl.NodeInfo(ast.nodes[atrans.dest].v.code, API.Message(atrans.src, Impl.Message(atrans.slot), ())) else Option.None;
      var newset1 := atrans.Message? && meta.Some? && meta.v.Receive? && meta.v.timeout;
      (atrans.Message? ==> (atrans.allx == (newset1 && (Shared.MapSome(ast'.nodes) == Abstract.MapTimedOut(ast'.nodes)))))
  {
    SoundnessNext(delay, duration0, sign, st, trans);

    var ast := InterpretState(st);
    var atrans := InterpretTransition(trans);

    var cspec := Concrete.New(sign, delay, duration0);
    var st' := cspec.next(st, trans);
    var ast' := InterpretState(st');

    if Abstract.Honest(ast, atrans.src) {
      assert trans.Message?;
      reveal InterpretNodes();
      assert Net.Honest(st, trans.src);
      var evt := Net.MessageEvent(created := trans.created, dest := trans.dest, src := trans.src, msg := trans.msg);
      assert evt in st.sched.pendingm;
      reveal PendingMessagesInvar();
      assert PendingMessageInvar(st, evt);
      assert st.nodes[trans.src].v.phase.Late?;
      if atrans.slot.AuthEntry? || atrans.slot.AuthOld? {
        reveal InterpretProof();
        reveal Shared.ProofPartition();
        assert Shared.ProofPartition(atrans.slot.proof) == Shared.ProofPartition(trans.msg.slot.proof);
        assert |atrans.slot.proof| == |ast.nodes|;
        assert Shared.CheckProof(atrans.slot.proof);
      }
      assert ast.nodes[trans.src].v.code.phase.Late?;
    }

    assert ast.nodes[atrans.dest] == InterpretNode(st.nodes, st.sched.pendingm, trans.dest) by {
      reveal InterpretNodes();
    }
    assert ast'.nodes[atrans.dest] == InterpretNode(st'.nodes, st'.sched.pendingm, trans.dest) by {
      reveal InterpretNodes();
    }

    assert Shared.MapSome(st.nodes) == Shared.MapSome(ast.nodes) by {
      reveal InterpretNodes();
    }
    assert Shared.MapSome(st'.nodes) == Shared.MapSome(ast'.nodes) by {
      reveal InterpretNodes();
    }

    assert Concrete.MapTimedOut(st.nodes) == Abstract.MapTimedOut(ast.nodes) by {
      reveal InterpretNodes();
      reveal Concrete.MapTimedOut();
      reveal Abstract.MapTimedOut();
    }

    assert Concrete.MapTimedOut(st'.nodes) == Abstract.MapTimedOut(ast'.nodes) by {
      reveal InterpretNodes();
      reveal Concrete.MapTimedOut();
      reveal Abstract.MapTimedOut();
    }

    reveal InterpretNodes();
  }

  lemma SoundnessLocalMessageInvarEntryAccepted<Value(!new), Sig(!new,00)>(delay: nat, duration0: nat, sign: Concrete.Signer, st: Concrete.State, trans: Concrete.Transition)
    requires trans.Message?
    requires Invar(delay)(st)
    requires Concrete.New(sign, delay, duration0).invar(st, trans)
    requires InterpretState(Concrete.New(sign, delay, duration0).next(st, trans)) == Abstract.Next(InterpretState(st), InterpretTransition(trans))
    ensures InterpretTransition(trans).ok == Abstract.EntryAccepted(InterpretState(st), InterpretTransition(trans))
  {
    SoundnessNext(delay, duration0, sign, st, trans);

    var ast := InterpretState(st);
    var atrans := InterpretTransition(trans);

    var cspec := Concrete.New(sign, delay, duration0);
    var st' := cspec.next(st, trans);
    var ast' := InterpretState(st');

    if atrans.Message? {
      assert NodeInvar(st, trans.dest) by {
        reveal NodesInvar();
      }

      if Net.Honest(st, trans.dest) {
        var node := st.nodes[trans.dest].v;
        reveal InterpretReports();
        if !atrans.slot.AuthNull? {
          assert Shared.ProofPartition(atrans.slot.proof) == Shared.ProofPartition(trans.msg.slot.proof) by {
            reveal InterpretProof();
            reveal Shared.ProofPartition();
          }
        }
        reveal InterpretNodes();
        assert Shared.ViewCertPartition(st.nodes[atrans.dest].v.cert) == Shared.ViewCertPartition(ast.nodes[atrans.dest].v.code.cert) by {
          reveal Shared.ViewCertPartition();
        }
      }

      assert atrans.ok == (trans.meta.Some? && trans.meta.v.Receive?);
      if trans.meta.Some? {
        var node := st.nodes[trans.dest].v;
        var recv := API.Message(src := trans.src, msg := trans.msg, sig := sign(trans.src, trans.msg, trans.presig));
        assert (trans.meta.Some? && trans.meta.v.Receive?) == Impl.NodeValidReceive(node, recv) && !Impl.Shared.CheckViewCertNoProofs(node.cert);

        if atrans.ok {
          reveal InterpretNodes();
          assert trans.msg.slot.AuthEntry? == atrans.slot.AuthEntry?;
          assert trans.msg.slot.AuthOld? == atrans.slot.AuthOld?;
          if atrans.slot.AuthOld? || atrans.slot.AuthEntry? {
            var evt := Net.MessageEvent(created := trans.created, dest := trans.dest, src := trans.src, msg := trans.msg);
            assert evt in st.sched.pendingm;
            reveal PendingMessagesInvar();
            assert PendingMessageInvar(st, evt);
          }
          assert !Shared.CheckViewCertNoProofs(ast.nodes[atrans.dest].v.code.cert);
          assert Abstract.EntryAccepted(ast, atrans);
        }
        if Abstract.EntryAccepted(ast, atrans) {
          assert atrans.ok;
        }
        assert atrans.ok == Abstract.EntryAccepted(ast, atrans);
      } else {
        assert !atrans.ok;
        if Net.Honest(st, trans.dest) {
          reveal InterpretNodes();
          assert !Abstract.EntryAccepted(ast, atrans);
        } else {
          reveal InterpretNodes();
          assert !Abstract.EntryAccepted(ast, atrans);
        }
        assert atrans.ok == Abstract.EntryAccepted(ast, atrans);
      }
    }
  }

  lemma InterpretLatestClaimIndex<Value, Sig>(reports: seq<Option.T<Shared.ViewReport<Value, Sig>>>)
    ensures Shared.LatestClaimIndex(reports) == Shared.LatestClaimIndex(InterpretReports(reports))
  {
    reveal InterpretReports();
    reveal InterpretProof();
    reveal Shared.LatestClaimIndex();
    if |reports| > 0 {
      InterpretLatestClaimIndex(reports[1..]);
      assert Shared.LatestClaimIndex(reports[1..]) == Shared.LatestClaimIndex(InterpretReports(reports[1..]));
      assert InterpretReports(reports[1..]) == InterpretReports(reports)[1..];
    }
  }


  lemma InterpretComputeClaim(st: Concrete.State, i: nat)
    requires i < |st.nodes| && st.nodes[i].Some?
    ensures var anode := InterpretNode(st.nodes, st.sched.pendingm, i); InterpretSlot(Impl.ComputeClaim(st.nodes[i].v.claim, st.nodes[i].v.prev)) == Impl.ComputeClaim(anode.v.code.claim, anode.v.code.prev)
  {
    var anode := InterpretNode(st.nodes, st.sched.pendingm, i);
    var slot := Impl.ComputeClaim(st.nodes[i].v.claim, st.nodes[i].v.prev);
    var aslot := Impl.ComputeClaim(anode.v.code.claim, anode.v.code.prev);
    var goal := InterpretSlot(slot) == aslot;

    if st.nodes[i].v.prev.Some? {
      InterpretLatestClaimIndex(st.nodes[i].v.prev.v.reports);
      reveal InterpretReports();
      assert InterpretSlot(Shared.LatestClaim(st.nodes[i].v.prev.v)) == Shared.LatestClaim(anode.v.code.prev.v);
    }

    reveal InterpretProof();
  }

  lemma SoundnessLocalMessageInvar<Value(!new), Sig(!new,00)>(delay: nat, duration0: nat, sign: Concrete.Signer, st: Concrete.State, trans: Concrete.Transition)
    requires trans.Message?
    requires Invar(delay)(st)
    requires Concrete.New(sign, delay, duration0).invar(st, trans)
    requires InterpretState(Concrete.New(sign, delay, duration0).next(st, trans)) == Abstract.Next(InterpretState(st), InterpretTransition(trans))
    ensures Abstract.Invar(delay)(InterpretState(st), InterpretTransition(trans))
  {
    SoundnessNext(delay, duration0, sign, st, trans);

    var ast := InterpretState(st);
    var atrans := InterpretTransition(trans);

    var cspec := Concrete.New(sign, delay, duration0);
    var st' := cspec.next(st, trans);
    var ast' := InterpretState(st');

    SoundnessLocalMessageInvarEntryAccepted(delay, duration0, sign, st, trans);
    assert atrans.ok == Abstract.EntryAccepted(ast, atrans);

    if Abstract.Honest(ast, atrans.src) {
      assert trans.Message?;
      reveal InterpretNodes();
      reveal InterpretReports();
      assert Net.Honest(st, trans.src);
      var evt := Net.MessageEvent(created := trans.created, dest := trans.dest, src := trans.src, msg := trans.msg);
      assert evt in st.sched.pendingm;
      reveal PendingMessagesInvar();
      assert PendingMessageInvar(st, evt);
      assert st.nodes[trans.src].v.phase.Late?;
      if atrans.slot.AuthEntry? || atrans.slot.AuthOld? {
        reveal InterpretProof();
        reveal Shared.ProofPartition();
        assert Shared.ProofPartition(atrans.slot.proof) == Shared.ProofPartition(trans.msg.slot.proof);
        assert |atrans.slot.proof| == |ast.nodes|;
        assert Shared.CheckProof(atrans.slot.proof);
      }
      assert ast.nodes[trans.src].v.code.phase.Late?;
    }

    if atrans.Message? {
      assert Concrete.InterpretOpen(st'.nodes) == Abstract.InterpretOpen(ast'.nodes) by {
        reveal InterpretNodes();
        assert Shared.MapSome(st'.nodes) == Shared.MapSome(ast'.nodes);
        reveal Concrete.MapTimedOut();
        reveal Abstract.MapTimedOut();
        assert Concrete.MapTimedOut(st'.nodes) == Abstract.MapTimedOut(ast'.nodes);
      }
      assert Concrete.InterpretNullOk(st'.nodes) == Abstract.InterpretNullOk(ast'.nodes) by {
        reveal InterpretNodes();
        assert Shared.MapSome(st'.nodes) == Shared.MapSome(ast'.nodes);
        reveal Concrete.MapNullVote();
        reveal Abstract.MapNotEntryVote();
        assert Concrete.MapNullVote(st'.nodes) == Abstract.MapNotEntryVote(ast'.nodes);
      }
      if Net.Honest(st, trans.dest) {
        assert Abstract.Honest(ast, trans.dest) by {
          reveal InterpretNodes();
        }
        assert !st.nodes[trans.dest].v.phase.Late? == !ast.nodes[trans.dest].v.code.phase.Late? by {
          reveal InterpretNodes();
        }
      }
    }

    assert atrans.active == Concrete.InterpretActive(st'.nodes);
    assert Shared.MapSome(ast'.nodes) == Shared.MapSome(st'.nodes) by {
      reveal InterpretNodes();
    }
    assert Abstract.MapActive(ast'.nodes) == Concrete.MapActive(st'.nodes) by {
      reveal InterpretNodes();
      reveal Abstract.MapActive();
      reveal Concrete.MapActive();
    }
    assert Concrete.InterpretPhase(atrans.active) == Abstract.InterpretPhase(ast'.nodes);

    assert ast.nodes[atrans.dest] == InterpretNode(st.nodes, st.sched.pendingm, trans.dest) by {
      reveal InterpretNodes();
    }
    assert ast'.nodes[atrans.dest] == InterpretNode(st'.nodes, st'.sched.pendingm, trans.dest) by {
      reveal InterpretNodes();
    }

    if !Abstract.Honest(ast, atrans.dest) {
      assert !Abstract.Honest(ast, atrans.dest);
      assert atrans.hasq.None?;
    } else {
      assert Shared.ViewCertPartition(ast.nodes[trans.dest].v.code.cert) == Shared.ViewCertPartition(st.nodes[trans.dest].v.cert) by {
        reveal InterpretReports();
        reveal Shared.ViewCertPartition();
      }

      assert Shared.ViewCertPartition(ast'.nodes[trans.dest].v.code.cert) == Shared.ViewCertPartition(st'.nodes[trans.dest].v.cert) by {
        reveal InterpretReports();
        reveal Shared.ViewCertPartition();
      }

      assert NodeInvar(st, trans.dest) by {
        reveal NodesInvar();
      }
      assert NodeInvar(st', trans.dest) by {
        reveal NodesInvar();
      }

      if atrans.hasq.Some? {
        InterpretLatestClaimIndex(trans.meta.v.cert.v.reports);
        reveal InterpretReports();
        reveal InterpretProof();
        assert (atrans.hasq.v == Abstract.AbstractEntry(Shared.LatestClaim(ast'.nodes[atrans.dest].v.code.cert)));
      }
    }

    if Abstract.Honest(ast, atrans.src) {
      assert ast.nodes[atrans.src] == InterpretNode(st.nodes, st.sched.pendingm, trans.src) by {
        reveal InterpretNodes();
      }
      assert ast'.nodes[atrans.src] == InterpretNode(st'.nodes, st'.sched.pendingm, trans.src) by {
        reveal InterpretNodes();
      }

      var mevt := Net.MessageEvent(created := trans.created, dest := trans.dest, src := trans.src, msg := trans.msg);
      assert mevt in st.sched.pendingm;
      assert PendingMessageInvar(st, mevt) by { reveal PendingMessagesInvar(); }

      assert ast.nodes[atrans.src].v.code.phase.Late?;
      // assert (atrans.slot == ast.nodes[trans.src].v.code.claim);

      if atrans.slot.AuthEntry? || atrans.slot.AuthOld? {
        assert (|atrans.slot.proof| == |ast.nodes|);
        assert Shared.CheckProof(atrans.slot.proof);
      }
    }

    if trans.msg.slot.AuthEntry? || trans.msg.slot.AuthOld? {
      assert Shared.ProofPartition(trans.msg.slot.proof) == Shared.ProofPartition(atrans.slot.proof) by {
        reveal Shared.ProofPartition();
        reveal InterpretProof();
      }
    }

    if Net.Honest(st, trans.dest) {
      assert |st.nodes[trans.dest].v.cert.reports| == |ast.nodes[trans.dest].v.code.cert.reports|;
      if trans.src < |st.nodes[trans.dest].v.cert.reports| {
        assert st.nodes[trans.dest].v.cert.reports[trans.src].None? == ast.nodes[trans.dest].v.code.cert.reports[trans.src].None? by {
          reveal InterpretReports();
        }
      }
    }

    assert Shared.MapSome(st.nodes) == Shared.MapSome(ast.nodes) by {
      reveal InterpretNodes();
    }
    assert Shared.MapSome(st'.nodes) == Shared.MapSome(ast'.nodes) by {
      reveal InterpretNodes();
    }

    assert Concrete.MapTimedOut(st.nodes) == Abstract.MapTimedOut(ast.nodes) by {
      reveal InterpretNodes();
      reveal Concrete.MapTimedOut();
      reveal Abstract.MapTimedOut();
    }

    assert Concrete.MapTimedOut(st'.nodes) == Abstract.MapTimedOut(ast'.nodes) by {
      reveal InterpretNodes();
      reveal Concrete.MapTimedOut();
      reveal Abstract.MapTimedOut();
    }

    assert (atrans.openm == (Abstract.InterpretOpen(ast.nodes) == atrans.openq)) by {
      reveal InterpretNodes();

      assert Shared.MapSome(st.nodes) == Shared.MapSome(ast.nodes);

      reveal Concrete.MapTimedOut();
      reveal Abstract.MapTimedOut();

      assert Concrete.MapTimedOut(st.nodes) == Abstract.MapTimedOut(ast.nodes);
      assert Concrete.MapTimedOut(st'.nodes) == Abstract.MapTimedOut(ast'.nodes);

      assert Abstract.InterpretOpen(ast.nodes) == Concrete.InterpretOpen(st.nodes);
    }

    assert ast' == Abstract.Next(ast, atrans);
    SoundnessAllCertsReceived(st');

    SoundnessLocalMessageInvarAllTimedOut(delay, duration0, sign, st, trans);

    if trans.Message? && Net.Honest(st, trans.src) {
      assert st.nodes[trans.src].Some? == ast.nodes[trans.src].Some? by {
        reveal InterpretNodes();
      }
      InterpretComputeClaim(st, trans.src);
      assert InterpretSlot(Impl.ComputeClaim(st.nodes[trans.src].v.claim, st.nodes[trans.src].v.prev)) == Impl.ComputeClaim(ast.nodes[trans.src].v.code.claim, ast.nodes[trans.src].v.code.prev);

    }

    if atrans.Message? && Abstract.Honest(ast, atrans.src) && atrans.slot.AuthOld? {
      reveal InterpretNodes();
      assert NodeInvar(st, trans.src) by {
        reveal NodesInvar();
      }
      assert atrans.slot.view < ast.view;
    }

    assert Abstract.InvarHelper(delay, ast, atrans);
    assert Abstract.Invar(delay)(ast, atrans);
  }

  lemma SoundnessLocalMessage<Value(!new), Sig(!new,00)>(delay: nat, duration0: nat, sign: Concrete.Signer, st: Concrete.State, trans: Concrete.Transition)
    requires trans.Message?
    requires Invar(delay)(st)
    requires Concrete.New(sign, delay, duration0).invar(st, trans)
    ensures Abstract.Invar(delay)(InterpretState(st), InterpretTransition(trans))
    ensures InterpretState(Concrete.New(sign, delay, duration0).next(st, trans)) == Abstract.Next(InterpretState(st), InterpretTransition(trans))
  {
    SoundnessNext(delay, duration0, sign, st, trans);

    var ast := InterpretState(st);
    var atrans := InterpretTransition(trans);

    var cspec := Concrete.New(sign, delay, duration0);
    var st' := cspec.next(st, trans);
    var ast' := InterpretState(st');

    var honest := Shared.MapSome(st.nodes);
    var honest' := Shared.MapSome(st'.nodes);
    assert honest == honest';

    assert ast'.view == ast.view by {
      reveal InterpretNodes();
      reveal InterpretView();
    }

    if ast' == Abstract.Next(ast, atrans) {
      SoundnessLocalMessageInvar(delay, duration0, sign, st, trans);
    }

    if trans.msg.slot.AuthEntry? || trans.msg.slot.AuthOld? {
      assert Shared.ProofPartition(InterpretProof(trans.msg.slot.proof)) == Shared.ProofPartition(trans.msg.slot.proof) by {
        reveal InterpretProof();
        reveal Shared.ProofPartition();
      }
    }

    forall i: nat | i < |ast.nodes|
      ensures ast'.nodes[i] == Abstract.Next(ast, atrans).nodes[i]
    {
      if st.nodes[i].Some? {
        assert NodeInvar(st, i) by {
          reveal NodesInvar();
        }

        if Net.Honest(st, trans.src) && Net.MessageEvent(trans.created, trans.dest, trans.src, trans.msg) in st.sched.pendingm {
          assert st.nodes[trans.src].v.phase.Late? by {
            reveal PendingMessagesInvar();
          }
        }

        reveal InterpretNodes();
        reveal InterpretReports();

        if trans.src < |st.nodes[i].v.cert.reports| && st.nodes[i].v.cert.reports[trans.src] != st'.nodes[i].v.cert.reports[trans.src] {
          assert ast'.nodes[i].v.code.cert == Impl.UpdateCert(ast.nodes[i].v.code.cert, trans.src, InterpretSlot(trans.msg.slot), ());
        }

        assert Shared.ViewCertPartition(ast.nodes[i].v.code.cert) == Shared.ViewCertPartition(st.nodes[i].v.cert) by {
          reveal Shared.ViewCertPartition();
        }
        assert Shared.ViewCertPartition(ast'.nodes[i].v.code.cert) == Shared.ViewCertPartition(st'.nodes[i].v.cert) by {
          reveal Shared.ViewCertPartition();
        }

        if trans.meta.None? || !trans.meta.v.timeout || (i != trans.dest) {
          assert MessagesFromCreatedSet(st.sched.pendingm, i) == MessagesFromCreatedSet(st'.sched.pendingm, i) by {
            reveal MessagesFromCreatedSet();
          }
          assert ast'.nodes[i] == Abstract.Next(ast, atrans).nodes[i];
        } else {
          // TODO refactor out following block
          assert NodeInvar(st, i) by {
            reveal NodesInvar();
          }

          assert MessagesFromCreatedSet(st.sched.pendingm, i) == {};

          reveal MessagesFromCreatedSet();
          forall evt | evt in st'.sched.pendingm && evt.src == i
            ensures evt.created == st.sched.time
          {
            assert evt.created !in MessagesFromCreatedSet(st.sched.pendingm, i);
            assert evt !in st.sched.pendingm;
          }
          Set.AllEqual(MessagesFromCreatedSet(st'.sched.pendingm, i), st.sched.time);

          var txs := Impl.Run(st.nodes[i].v, Net.AsReceive(sign, Concrete.Base(trans).l)).1;
          assert Net.TransmitToMessage(txs, trans.dest, st.sched.time, trans.dest).created in MessagesFromCreatedSet(st'.sched.pendingm, i);
          Set.Singleton(MessagesFromCreatedSet(st'.sched.pendingm, i), st.sched.time);

          reveal Set.Min();

          assert ast'.nodes[i].v.sendt == st.sched.time;
        }
      }

      reveal InterpretNodes();
    }

    assert ast' == Abstract.Next(ast, atrans);
  }

  lemma InterpretCheckPrevViewCert(size: nat, view: nat, cert: Shared.ViewCert)
    ensures Shared.CheckPrevViewCert(size, view, cert) == Shared.CheckPrevViewCert(size, view, InterpretCert(cert))
  {
    var acert := InterpretCert(cert);
    assert Shared.ViewCertPartition(cert) == Shared.ViewCertPartition(acert) by {
      reveal InterpretReports();
      reveal Shared.ViewCertPartition();
    }

    reveal InterpretReports();
    if Shared.CheckPrevViewCert(size, view, cert) {
      forall idx: nat | idx < |acert.reports| && acert.reports[idx].Some? && !acert.reports[idx].v.ReportNull?
        ensures Shared.CheckProof(acert.reports[idx].v.proof)
        ensures (|acert.reports[idx].v.proof| == size)
        ensures (acert.reports[idx].v.ReportOld? ==> acert.reports[idx].v.view+1 < view)
      {
        assert Shared.ProofPartition(acert.reports[idx].v.proof) == Shared.ProofPartition(cert.reports[idx].v.proof) by {
          reveal InterpretProof();
          reveal Shared.ProofPartition();
        }
      }
      
      assert Shared.CheckPrevViewCert(size, view, acert);
    }
    if Shared.CheckPrevViewCert(size, view, acert) {
      forall idx: nat | idx < |cert.reports| && cert.reports[idx].Some? && !cert.reports[idx].v.ReportNull?
        ensures Shared.CheckProof(cert.reports[idx].v.proof)
        ensures (|cert.reports[idx].v.proof| == size)
        ensures (cert.reports[idx].v.ReportOld? ==> cert.reports[idx].v.view+1 < view)
      {
        assert Shared.ProofPartition(acert.reports[idx].v.proof) == Shared.ProofPartition(cert.reports[idx].v.proof) by {
          reveal InterpretProof();
          reveal Shared.ProofPartition();
        }
      }
      assert Shared.CheckPrevViewCert(size, view, cert);
    }
  }
    
  lemma SoundnessLocal<Value(!new), Sig(!new,00)>(delay: nat, duration0: nat, sign: Concrete.Signer, st: Concrete.State, trans: Concrete.Transition)
    requires Invar(delay)(st)
    requires Concrete.New(sign, delay, duration0).invar(st, trans)
    ensures Abstract.Invar(delay)(InterpretState(st), InterpretTransition(trans))
    ensures Invar(delay)(Concrete.New(sign, delay, duration0).next(st, trans))
    ensures InterpretState(Concrete.New(sign, delay, duration0).next(st, trans)) == Abstract.Next(InterpretState(st), InterpretTransition(trans))
  {
    SoundnessNext(delay, duration0, sign, st, trans);

    var ast := InterpretState(st);
    var atrans := InterpretTransition(trans);

    if ast.stable && atrans.Tick? {
      assert Net.MessageDeliveriesComplete(st.sched, |st.nodes|);

      forall src: nat, dest: nat | Abstract.TimelyPending(delay, ast, src, dest)
        ensures ast.nodes[dest].v.code.cert.reports[src].Some? || Abstract.VacuousMismatch(ast.nodes[src].v, ast.nodes[dest].v)
        // (ast.nodes[src].v.code.claim.AuthEntry? && ast.nodes[dest].v.code.cert.val.Some? && (ast.nodes[src].v.code.claim.val != ast.nodes[dest].v.code.cert.val.v))
      {
        assert ast.nodes[dest] == InterpretNode(st.nodes, st.sched.pendingm, dest) by {
          reveal InterpretNodes();
        }
        assert src < |ast.nodes| ==> ast.nodes[src] == InterpretNode(st.nodes, st.sched.pendingm, src) by {
          reveal InterpretNodes();
        }
        assert InterpretSendTimeFor(st.sched.pendingm, src) + delay < st.sched.time;

        assert NodeInvar(st, src) by {
          reveal NodesInvar();
        }

        var earliest := EarliestMessageFrom(st.sched.pendingm, src);
        assert MatchingBroadcastFrom(st, src, earliest.v);
        assert MatchingMessageEventTo(st, dest, src, earliest.v) by { reveal MatchingBroadcastFrom(); }
        var evt' :| evt' in MatchingMessageEvents(st.sched.pendingm, dest, src) && (evt'.created == earliest.v);

        assert st.sched.delay == delay;

        assert Net.MessageDeliveryComplete(st.sched, |st.nodes|, evt');
        assert Net.MessageDeliveryScheduled(st.sched, |st.nodes|, evt') by {
          reveal MatchingMessageEvents();
        }
        assert evt' in st.sched.donem;

        assert DoneMessageInvar(st, evt') by {
          reveal DoneMessagesInvar();
        }

        reveal InterpretReports();

        assert Shared.ViewCertPartition(ast.nodes[dest].v.code.cert) == Shared.ViewCertPartition(st.nodes[dest].v.cert) by {
          reveal Shared.ViewCertPartition();
        }

        reveal MatchingMessageEvents();

        if ast.nodes[dest].v.code.cert.reports[src].None? {
          assert evt' in st.sched.pendingm;
          assert PendingMessageInvar(st, evt') by {
            reveal PendingMessagesInvar();
          }
          assert ast.nodes[src].v.code.claim.AuthEntry?;
          assert ast.nodes[dest].v.code.cert.val.Some?;
          assert ast.nodes[src].v.code.claim.val != ast.nodes[dest].v.code.cert.val.v;
        }
      }

      assert Abstract.AllTimelyPendingComplete(delay, ast) by {
        reveal Abstract.AllTimelyPendingComplete();
      }
    }

    var cspec := Concrete.New(sign, delay, duration0);
    var st' := cspec.next(st, trans);
    var ast' := InterpretState(st');

    var honest := Shared.MapSome(st.nodes);
    var honest' := Shared.MapSome(st'.nodes);
    assert honest == honest';

    assert ast'.view == ast.view by {
      reveal InterpretNodes();
      reveal InterpretView();
    }

    if ast' == Abstract.Next(ast, atrans) {
      if atrans.Timeout? {
        reveal InterpretNodes();
        assert Shared.MapSome(st.nodes) == Shared.MapSome(ast.nodes);
        assert Shared.MapSome(st'.nodes) == Shared.MapSome(ast'.nodes);
        assert Concrete.MapTimedOut(st.nodes) == Abstract.MapTimedOut(ast.nodes) by {
          reveal Concrete.MapTimedOut();
          reveal Abstract.MapTimedOut();
        }
        assert Concrete.MapTimedOut(st'.nodes) == Abstract.MapTimedOut(ast'.nodes) by {
          reveal Concrete.MapTimedOut();
          reveal Abstract.MapTimedOut();
        }
        assert Concrete.MapNullVote(st'.nodes) == Abstract.MapNotEntryVote(ast'.nodes) by {
          reveal Concrete.MapNullVote();
          reveal Abstract.MapNotEntryVote();
        }

        assert trans.openq ==> atrans.openq;
        assert trans.nullok ==> atrans.nullok;

        assert Abstract.InvarHelper(delay, ast, atrans);
        assert Abstract.Invar(delay)(ast, atrans);
      }

      if atrans.Start? || atrans.Claim? {
        if atrans.Start? {
          assert atrans.active == Concrete.InterpretActive(st'.nodes);
        }
        assert Shared.MapSome(ast'.nodes) == Shared.MapSome(st'.nodes) by {
          reveal InterpretNodes();
        }
        assert Abstract.MapActive(ast'.nodes) == Concrete.MapActive(st'.nodes) by {
          reveal InterpretNodes();
          reveal Abstract.MapActive();
          reveal Concrete.MapActive();
        }
        if atrans.Start? {
          assert Concrete.InterpretPhase(atrans.active) == Abstract.InterpretPhase(ast'.nodes);
        }
      }

      if atrans.Start? || atrans.Claim? || atrans.Message? {
        reveal InterpretNodes();

        assert Shared.MapSome(st.nodes) == Shared.MapSome(ast.nodes);

        reveal Concrete.MapTimedOut();
        reveal Abstract.MapTimedOut();

        assert Concrete.MapTimedOut(st.nodes) == Abstract.MapTimedOut(ast.nodes);
        assert Concrete.MapTimedOut(st'.nodes) == Abstract.MapTimedOut(ast'.nodes);

        assert Abstract.InterpretOpen(ast.nodes) == Concrete.InterpretOpen(st.nodes);
      }

      if atrans.Claim? {
        assert atrans.fixed == trans.fixed;

        assert trans.Call? && trans.arg.Claim?;

        assert Net.Honest(st', trans.dest) == Abstract.Honest(ast', trans.dest) by {
          reveal InterpretNodes();
        }

        assert Shared.MapSome(st'.nodes) == Shared.MapSome(ast'.nodes) by {
          reveal InterpretNodes();
        }
          
        assert Concrete.MapFixed(trans.arg.val, st'.nodes) == Abstract.MapFixed(atrans.val, ast'.nodes) by {
          reveal InterpretNodes();
          reveal Concrete.MapFixed();
          reveal Abstract.MapFixed();
        }

        assert (Net.Honest(st', trans.dest) && Concrete.InterpretFixed(trans.arg.val, st'.nodes)) == (Abstract.Honest(ast', trans.dest) && Abstract.InterpretFixed(atrans.val, ast'.nodes));

        assert Abstract.Invar(delay)(ast, atrans) by {
          reveal InterpretNodes();
          assert Abstract.InvarHelper(delay, ast, atrans);
        }
      }

      if atrans.Claim? {
        assert Abstract.Invar(delay)(ast, atrans);

      } else {
        assert Abstract.Invar(delay)(ast, atrans) by {
          if trans.Message? {
            SoundnessLocalMessage(delay, duration0, sign, st, trans);
          }
          assert Abstract.InvarHelper(delay, ast, atrans);
        }
      }
      assert Abstract.Invar(delay)(ast, atrans);
    }

    if trans.Stabilize? {
      assert ast' == Abstract.Next(ast, atrans);
    } else if trans.Tick? {
      assert ast' == Abstract.Next(ast, atrans);
    } else if trans.Noop? {
      assert ast' == Abstract.Next(ast, atrans);
    } else if trans.Fault? {
      assert ast' == Abstract.Next(ast, atrans) by {
        forall i: nat | Net.Honest(st, i)
          ensures MessagesFromCreatedSet(st.sched.pendingm, i) == MessagesFromCreatedSet(st'.sched.pendingm, i)
        {
          reveal MessagesFromCreatedSet();
        }

        reveal InterpretNodes();
      }
    } else if trans.Call? {
      forall i: nat | Net.Honest(st, i)
        ensures MessagesFromCreatedSet(st.sched.pendingm, i) == MessagesFromCreatedSet(st'.sched.pendingm, i)
      {
        reveal MessagesFromCreatedSet();
      }

      if trans.arg.Claim? {
        assert Shared.ProofPartition(InterpretProof(trans.arg.proof)) == Shared.ProofPartition(trans.arg.proof) by {
          reveal InterpretProof();
          reveal Shared.ProofPartition();
        }
      }

      forall i: nat | i < |ast.nodes|
        ensures ast'.nodes[i] == Abstract.Next(ast, atrans).nodes[i]
      {
        assert NodeInvar(st, i) by {
          reveal NodesInvar();
        }
        reveal InterpretProof();
        reveal InterpretReports();
        reveal InterpretNodes();

        var goal := ast'.nodes[i] == Abstract.Next(ast, atrans).nodes[i];
        if trans.arg.Start? {
          if i == trans.dest && Net.Honest(st, trans.dest) {
            if trans.arg.prev.Some? {
              InterpretCheckPrevViewCert(|st.nodes[i].v.cert.reports|, st.nodes[i].v.view, trans.arg.prev.v);
            }
          }
        }
      }

      assert ast' == Abstract.Next(ast, atrans);
    } else if trans.Timeout? {
      forall i: nat | i < |ast.nodes|
        ensures ast'.nodes[i] == Abstract.Next(ast, atrans).nodes[i]
      {
        assert ast.nodes[i] == InterpretNode(st.nodes, st.sched.pendingm, i) by {
          reveal InterpretNodes();
        }
        assert ast'.nodes[i] == InterpretNode(st'.nodes, st'.sched.pendingm, i) by {
          reveal InterpretNodes();
        }
        if st.nodes[i].Some? {
          assert |ast.nodes[i].v.code.cert.reports| == |st.nodes[i].v.cert.reports| by {
            reveal InterpretReports();
          }
          assert |ast'.nodes[i].v.code.cert.reports| == |st'.nodes[i].v.cert.reports| by {
            reveal InterpretReports();
          }

          reveal MessagesFromCreatedSet();
          if i == trans.dest && st.nodes[i].v.phase != st'.nodes[i].v.phase && st'.nodes[i].v.phase.Late? {
            assert NodeInvar(st, i) by {
              reveal NodesInvar();
            }
            reveal InterpretNodes();

            assert MessagesFromCreatedSet(st.sched.pendingm, i) == {};

            forall evt | evt in st'.sched.pendingm && evt.src == i
              ensures evt.created == st.sched.time
            {
              assert evt.created !in MessagesFromCreatedSet(st.sched.pendingm, i);
              assert evt !in st.sched.pendingm;
            }
            Set.AllEqual(MessagesFromCreatedSet(st'.sched.pendingm, i), st.sched.time);

            var txs := Impl.Run(st.nodes[i].v, Net.AsReceive(sign, Concrete.Base(trans).l)).1;
            assert Net.TransmitToMessage(txs, trans.dest, st.sched.time, trans.dest).created in MessagesFromCreatedSet(st'.sched.pendingm, i);
            Set.Singleton(MessagesFromCreatedSet(st'.sched.pendingm, i), st.sched.time);

            reveal Set.Min();
          } else {
            assert MessagesFromCreatedSet(st.sched.pendingm, i) == MessagesFromCreatedSet(st'.sched.pendingm, i);
          }
          assert ast'.nodes[i] == Abstract.Next(ast, atrans).nodes[i];
        } 
        reveal InterpretNodes();
      }

      assert ast' == Abstract.Next(ast, atrans);
    }

    if trans.Message? {
      SoundnessLocalMessage(delay, duration0, sign, st, trans);
    }      

    assert ast' == Abstract.Next(ast, atrans);
  }

  lemma SoundnessNextNodes<Value(!new), Sig(!new,00)>(delay: nat, duration0: nat, sign: Concrete.Signer, st: Concrete.State, trans: Concrete.Transition)
    requires Invar(delay)(st)
    requires Concrete.New(sign, delay, duration0).invar(st, trans)
    ensures NodesInvar(Concrete.New(sign, delay, duration0).next(st, trans))
  {
    var st' := Concrete.New(sign, delay, duration0).next(st, trans);
    forall id: nat | id < |st'.nodes|
      ensures NodeInvar(st', id)
    {
      assert NodeInvar(st, id) by {
        reveal NodesInvar();
      }
      if Net.Honest(st', id) {
        assert st'.nodes[id].v.view == InterpretView(st'.nodes) by {
          assert st.nodes[id].v.view == InterpretView(st.nodes);
          reveal InterpretView();
          var honest := Shared.MapSome(st.nodes);
          var honest' := Shared.MapSome(st'.nodes);
          assert honest == honest';
        }

        if st'.nodes[id].v.cert.val.Some? {
          var node := st.nodes[id].v;
          var node' := st'.nodes[id].v;
          var cert := node.cert;
          var cert' := node'.cert;

          if cert.val.Some? {
            reveal ExistsReportEntryInCert();
            assert ExistsReportEntryInCert(node.cert);

            var src: nat :|
              && src < |cert.reports|
              && cert.reports[src].Some?
              && cert.reports[src].v.ReportEntry?;

            assert src < |cert'.reports|;
            assert cert'.reports[src].Some?;
            assert cert'.reports[src].v.ReportEntry?;

            assert ExistsReportEntryInCert(node'.cert);
          } else {
            var src := trans.src;
            assert src < |cert'.reports|;
            assert cert'.reports[src].Some?;
            assert cert'.reports[src].v.ReportEntry?;
            
            reveal ExistsReportEntryInCert();
            assert ExistsReportEntryInCert(node'.cert);
          }
        }

        if st'.nodes[id].v.phase.Early? {
          var node' := st'.nodes[id].v;
          var duration := Shared.NewViewDuration(peers := |st.nodes|, duration0 := node'.duration0, view := node'.view);
          var tevt := Net.TimeoutEvent(created := duration + node'.phase.clock + 1, dest := id);

          if st.nodes[id].v.phase.Early? {
            assert tevt !in st.sched.donet;
            assert tevt !in st'.sched.donet;
          } else {
            assert st.nodes[id].v.phase.Dormant?;
            if tevt !in st.sched.donet {
              assert tevt !in st'.sched.donet;
            } else {
              assert st.nodes[id].v.phase.clock >= duration + node'.phase.clock + 1 by {
                assert tevt in st.sched.donet;
                reveal InternalInvar();
              }
              assert false;
              assert tevt !in st'.sched.donet;
            }
          }

          assert tevt !in st'.sched.donet;
        }

        var earliest' := EarliestMessageFrom(st'.sched.pendingm, id);
        if st'.nodes[id].v.phase.Late? {
          if st.nodes[id].v.phase.Late? {
            var earliest := EarliestMessageFrom(st.sched.pendingm, id);
            assert earliest.Some?;
            assert earliest'.Some? by {
              reveal MessagesFromCreatedSet();
            }

            assert MessagesFromCreatedSet(st.sched.pendingm, id) == MessagesFromCreatedSet(st'.sched.pendingm, id) by {
              reveal MessagesFromCreatedSet();
            }
            assert earliest == earliest';

            assert MatchingBroadcastFrom(st, id, earliest.v);
            forall dest: nat | dest < |st'.nodes[id].v.cert.reports|
              ensures MatchingMessageEventTo(st', dest, id, earliest'.v)
            {
              assert MatchingMessageEventTo(st, dest, id, earliest.v) by {
                reveal MatchingBroadcastFrom();
              }
              var evt :| evt in MatchingMessageEvents(st.sched.pendingm, dest, id) && evt.created == earliest.v;
              assert MatchingMessageEvents(st.sched.pendingm, dest, id) == MatchingMessageEvents(st'.sched.pendingm, dest, id) by {
                reveal MatchingMessageEvents();
              }

            }
            assert MatchingBroadcastFrom(st', id, earliest'.v) by {
              reveal MatchingBroadcastFrom();
            }
          } else {
            var txs := Impl.Run(st.nodes[id].v, Net.AsReceive(sign, Concrete.Base(trans).l)).1;
            assert Net.TransmitToMessage(txs, trans.dest, st.sched.time, trans.dest).created in MessagesFromCreatedSet(st'.sched.pendingm, id) by {
              reveal MessagesFromCreatedSet();
            }

            assert earliest'.Some?;

            forall created | created in MessagesFromCreatedSet(st'.sched.pendingm, id) 
              ensures created == st.sched.time
            {
              reveal MessagesFromCreatedSet();
              var evt :| evt in st'.sched.pendingm && evt.src == id && evt.created == created;
              assert evt.created !in MessagesFromCreatedSet(st.sched.pendingm, id);
            }
            Set.AllEqual(MessagesFromCreatedSet(st'.sched.pendingm, id), st.sched.time);
            Set.Singleton(MessagesFromCreatedSet(st'.sched.pendingm, id), st.sched.time);
            assert MessagesFromCreatedSet(st'.sched.pendingm, id) == {st.sched.time};

            assert earliest'.v == st.sched.time by { reveal Set.Min(); }

            forall dest: nat | dest < |st'.nodes[id].v.cert.reports|
              ensures MatchingMessageEventTo(st', dest, id, earliest'.v)
            {
              var evt := Net.TransmitToMessage(txs, dest, st.sched.time, trans.dest);
              assert evt.created == st.sched.time;
              assert evt in MatchingMessageEvents(st'.sched.pendingm, dest, trans.dest) && evt.created == earliest'.v by {
                reveal MatchingMessageEvents();
              }
            }              

            reveal MatchingBroadcastFrom();
            assert MatchingBroadcastFrom(st', id, earliest'.v);
          }
        } else {
          reveal MessagesFromCreatedSet();
          assert MessagesFromCreatedSet(st.sched.pendingm, id) == {};
          assert MessagesFromCreatedSet(st'.sched.pendingm, id) == {};
        }
      }
    }

    reveal NodesInvar();
  }

  lemma SoundnessNext<Value(!new), Sig(!new,00)>(delay: nat, duration0: nat, sign: Concrete.Signer, st: Concrete.State, trans: Concrete.Transition)
    requires Invar(delay)(st)
    requires Concrete.New(sign, delay, duration0).invar(st, trans)
    ensures Invar(delay)(Concrete.New(sign, delay, duration0).next(st, trans))
  {
    var st' := Concrete.New(sign, delay, duration0).next(st, trans);
    SoundnessNextNodes(delay, duration0, sign, st, trans);

    assert PendingMessagesInvar(st') by {
      reveal PendingMessagesInvar();

      forall evt | evt in st'.sched.pendingm
        ensures PendingMessageInvar(st', evt)
      {
        if evt in st.sched.pendingm {
          assert PendingMessageInvar(st, evt);
          assert PendingMessageInvar(st', evt);
        } else {
          if Net.Honest(st', evt.src) {
            assert NodeInvar(st, evt.src) by {
              reveal NodesInvar();
            }
          }
          assert PendingMessageInvar(st', evt);
        }
      }
    }

    assert DoneMessagesInvar(st') by {
      reveal DoneMessagesInvar();
      forall evt | evt in st'.sched.donem
        ensures DoneMessageInvar(st', evt)
      {
        if evt in st.sched.donem {
          assert DoneMessageInvar(st, evt);
          assert DoneMessageInvar(st', evt);
        } else {
          if Net.Honest(st, evt.dest) && Net.Honest(st, evt.src) {
            assert NodeInvar(st, evt.src) by {
              reveal NodesInvar();
            }
            assert NodeInvar(st, evt.dest) by {
              reveal NodesInvar();
            }
            assert evt.src < |st'.nodes[evt.dest].v.cert.reports|;
            if evt.msg.slot.AuthEntry? || evt.msg.slot.AuthOld? {
              assert evt in st.sched.pendingm;
              reveal InternalInvar();
              assert Shared.CheckProof(evt.msg.slot.proof);
              assert |evt.msg.slot.proof| == |st.nodes|;
              assert (evt.msg.slot.AuthOld? ==> evt.msg.slot.view < st.nodes[evt.dest].v.view);
            }
          }

          assert DoneMessageInvar(st', evt);
        }
      }
    }

    assert InternalInvar(st') by {
      assert InternalInvar(st);
      forall id: nat | Net.Honest(st', id) && !st'.nodes[id].v.claim.AuthNull?
        ensures Shared.CheckProof(st'.nodes[id].v.claim.proof)
        ensures |st'.nodes[id].v.claim.proof| == |st'.nodes|
      {
        assert NodeInvar(st, id) by {
          reveal NodesInvar();
        }
      }

      forall evt | evt in st'.sched.pendingm && !evt.msg.slot.AuthNull? && Net.Honest(st', evt.src)
        ensures Shared.CheckProof(evt.msg.slot.proof)
        ensures |evt.msg.slot.proof| == |st'.nodes|
        ensures (evt.msg.slot.AuthOld? ==> evt.msg.slot.view < st'.nodes[evt.src].v.view)
      {
        if evt in st.sched.pendingm {
          reveal InternalInvar();
          assert Shared.CheckProof(evt.msg.slot.proof);
          assert |evt.msg.slot.proof| == |st'.nodes|;
          assert (evt.msg.slot.AuthOld? ==> evt.msg.slot.view < st'.nodes[evt.src].v.view);
        } else {
          assert NodeInvar(st, evt.src) by {
            reveal NodesInvar();
          }
        }
      }

      forall i: nat, tevt | Net.Honest(st', i) && st'.nodes[i].v.phase.Dormant? && tevt in st'.sched.donet && tevt.dest == i
        ensures st'.nodes[i].v.phase.clock >= tevt.created
      {
        if tevt in st.sched.donet {
          reveal InternalInvar();
          assert st'.nodes[i].v.phase.clock >= tevt.created;
        } else {
          assert st'.nodes[i].v.phase.clock >= tevt.created;
        }
        
      }

      reveal InternalInvar();
    }
  }

  lemma SoundnessTask<Value(!new), Sig(!new,00), Carrier(!new)>(duration0: nat, sign: Concrete.Signer, less: Order.T<Carrier>, atask: Abstract.Task, st: Concrete.State, st': Concrete.State, trans: Concrete.Transition, trans': Concrete.Transition, mu: Concrete.Task -> Carrier, mu': Concrete.Task -> Carrier)
    ensures Inductive.RefinesTask(New<Value, Sig, Carrier>(st.sched.delay), Concrete.New(sign, st.sched.delay, duration0), Abstract.New(st.sched.delay, duration0), less, atask, st, st', trans, trans', mu, mu')
  {
    var ref := New<Value, Sig, Carrier>(st.sched.delay);
    var cspec := Concrete.New(sign, st.sched.delay, duration0);
    var aspec := Abstract.New(st.sched.delay, duration0);

    var ast := ref.interp.st(st);
    var atrans := ref.interp.trans(trans);
    var amu := ref.measure(less, atask, st, trans, mu);
    var amu' := ref.measure(less, atask, st', trans', mu');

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
        var ast' := ref.interp.st(st');
        var atrans' := ref.interp.trans(trans');

        assert atask.dest < |ast.nodes| ==> ast.nodes[atask.dest] == InterpretNode(st.nodes, st.sched.pendingm, atask.dest) by {
          reveal InterpretNodes();
        }
        assert atask.dest < |ast'.nodes| ==> ast'.nodes[atask.dest] == InterpretNode(st'.nodes, st'.sched.pendingm, atask.dest) by {
          reveal InterpretNodes();
        }

        assert atask.src < |ast.nodes| ==> ast.nodes[atask.src] == InterpretNode(st.nodes, st.sched.pendingm, atask.src) by {
          reveal InterpretNodes();
        }
        assert atask.src < |ast'.nodes| ==> ast'.nodes[atask.src] == InterpretNode(st'.nodes, st'.sched.pendingm, atask.src) by {
          reveal InterpretNodes();
        }

        if Abstract.Honest(ast, atask.src) && ast.nodes[atask.src].v.code.phase.Early? {
          var node := st.nodes[atask.src].v;
          var duration := Shared.NewViewDuration(peers := |st.nodes|, duration0 := node.duration0, view := node.view);
          var tevt := Net.TimeoutEvent(created := duration + node.phase.clock + 1, dest := atask.src);
          var task := Net.TimeoutF(tevt);
          assert Inductive.MeasuresFor(cspec.fair, less, task, st, trans, mu(task), mu'(task));

          assert NodeInvar(st, atask.src) by {
            reveal NodesInvar();
          }

          assert tevt !in st.sched.donet;

          assert aspec.fair(atask, ast, atrans) || ref.lessf(less)(amu', amu);
        }

        if Abstract.Honest(ast, atask.src) && ast.nodes[atask.src].v.code.phase.Late? {
          var evts := MatchingMessageEvents(st.sched.pendingm, atask.dest, atask.src);
          var evts' := MatchingMessageEvents(st'.sched.pendingm, atask.dest, atask.src);

          if |evts| > 0 {
            assert evts == evts' by {
              reveal MatchingMessageEvents();
            }
            var evt := Set.Pick(evts);
            var task := Net.MessageF(evt);
            assert Inductive.MeasuresFor(cspec.fair, less, task, st, trans, mu(task), mu'(task));
            if cspec.fair(task, st, trans) {
              if Abstract.FairMessage(atask, ast, atrans) {
                if evt in st.sched.donem {
                  assert DoneMessageInvar(st, evt) by {
                    reveal DoneMessagesInvar();
                  }
                  assert evt in st.sched.pendingm;
                  assert PendingMessageInvar(st, evt) by {
                    reveal PendingMessagesInvar();
                  }
                  reveal InterpretReports();
                  assert Shared.ViewCertPartition(ast.nodes[atask.dest].v.code.cert) == Shared.ViewCertPartition(st.nodes[atask.dest].v.cert) by {
                    reveal Shared.ViewCertPartition();
                  }
                  assert false by {
                    reveal MatchingMessageEvents();
                  }
                }
                assert evt !in st.sched.donem;
              }
              assert aspec.fair(atask, ast, atrans) by {
                reveal MatchingMessageEvents();
              }
            }
            assert aspec.fair(atask, ast, atrans) || ref.lessf(less)(amu', amu);
          } else {
            if atask.dest < |st.nodes| && ast.nodes[atask.src].v.code.phase.Late? {
              assert NodeInvar(st, atask.src) by {
                reveal NodesInvar();
              }
              var earliest := EarliestMessageFrom(st.sched.pendingm, atask.src);
              assert MatchingMessageEventTo(st, atask.dest, atask.src, earliest.v) by {
                reveal MatchingBroadcastFrom();
              }
              assert false;
            }
            
            assert aspec.fair(atask, ast, atrans);
          }
        }
      }
      assert aspec.fair(atask, ast, atrans) || ref.lessf(less)(amu', amu);
    }
  }

  lemma SoundnessInit<Value(!new), Sig(!new,00)>(delay: nat, duration0: nat, sign: Concrete.Signer, st: Concrete.State)
    requires Concrete.New(sign, delay, duration0).init(st)
    ensures Invar(delay := delay)(st)
    ensures Abstract.Init(duration0)(InterpretState(st))
  {
    reveal InternalInvar();
    reveal PendingMessagesInvar();
    reveal DoneMessagesInvar();

    reveal NodesInvar();
    reveal MessagesFromCreatedSet();

    reveal InterpretNodes();
    reveal InterpretReports();
    reveal InterpretProof();

    var ast := InterpretState(st);
    assert Shared.MapSome(ast.nodes) == Shared.MapSome(st.nodes);

    var honest := Shared.MapSome(st.nodes);
    assert Quorum.Supermajority(|honest|, Partition.Count(honest));
    Partition.Count1(honest);
    var i: nat :| i < |honest| && honest[i];
    Seq.FindFirstTrueAt(honest, i);
    reveal InterpretView();

    reveal Impl.NodeConfig();
    reveal Impl.NodeConfigAt();
  }

  lemma Soundness<Value(!new), Sig(!new,00), Carrier(!new)>(delay: nat, duration0: nat, sign: Concrete.Signer)
    ensures Inductive.Refines(New<Value, Sig, Carrier>(delay), Concrete.New(sign, delay, duration0), Abstract.New(delay, duration0))
  {
    reveal Inductive.Refines();

    var ref := New<Value, Sig, Carrier>(delay);
    var cspec := Concrete.New(sign, delay, duration0);
    var aspec := Abstract.New(delay, duration0);

    assert (forall less :: Order.WellFounded(less) ==> Order.WellFounded(ref.lessf(less)));

    forall st
      ensures Inductive.RefinesInit(Inductive.SafeCore(ref), cspec, aspec, st)
    {
      if cspec.init(st) {
        SoundnessInit(delay, duration0, sign, st);
      }
    }

    forall st, trans
      ensures Inductive.RefinesLocal(Inductive.SafeCore(ref), cspec, aspec, st, trans)
    {
      if Invar(delay)(st) && cspec.invar(st, trans) {
        SoundnessLocal(delay, duration0, sign, st, trans);
      }
    }

    forall less, atask, st, st', trans, trans', mu, mu'
      ensures Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu')
    {
      if Inductive.LivenessAssumptions(ref, cspec, less, st, st', trans, trans', mu, mu') {
        SoundnessTask<Value, Sig, Carrier>(duration0, sign, less, atask, st, st', trans, trans', mu, mu');
      }
    }
  }
}

module LatentPollFlowWithRegister {
  import Copair
  import Option
  import Quorum
  import Partition
  
  import BaseSpec = SimpleSpec

  import Right = LatentPollFlow
  import LeftA = EphemeralQuorum

  import Concrete = ConcreteLatentPoll

  import Shared = SharedCode

  import Pair = SpecPair

  type State<Value> = (LeftA.State<Value>, Right.State<Value>)
  type Transition<Value> = (LeftA.Transition<Value>, Right.Transition<Value>)
  type Task = Copair.T<LeftA.Task, Right.Task>

  predicate {:opaque} HonestMatch(st: State) {
    && (|st.0.nodes| == |st.1.nodes|)
    && (forall i: nat | i < |st.0.nodes| :: st.0.nodes[i].Some? == st.1.nodes[i].Some?)
  }

  ghost function Init<Value(!new)>(init: State -> bool) : State -> bool {
    (st: State) =>
      && init(st)
      && HonestMatch(st)
  }

  ghost function Invar<Value(!new)>(next: (State, Transition) -> State, invar: (State, Transition) -> bool) : (State, Transition) -> bool {
    (st: State, trans: Transition) =>
      var st' := next(st, trans);
      && invar(st, trans)
      && TransInvar(trans)
  }

  ghost predicate TransInvar(trans: Transition) {
    var decide := trans.0.Decide? && (trans.0.decision.Provisional? || trans.0.decision.Unanimous?);
    // && (decide ==> trans.1.Start?)
    && (decide ==> (trans.1.Noop? && !trans.1.fault))
    && (trans.1.Claim? ==> trans.0.Done? && (trans.1.dest == trans.0.id) && (trans.1.val == trans.0.val))
    && (trans.1.Message? ==> (trans.0.Noop? || trans.0.Timeout? || (trans.0.Decide? && trans.0.decision.Failed?)) && (trans.1.slot.AuthEntry? && trans.1.ok ==> (!trans.0.Decide? && trans.0.reg.Some? && (trans.1.slot.val == trans.0.reg.v))))

    && (trans.0.Done? == trans.1.Claim?)
    && (trans.0.Stabilize? == trans.1.Stabilize?)
    && (trans.0.Tick? == trans.1.Tick?)
    // && (trans.0.Noop? <== (trans.1.Noop? && !trans.1.fault))
    && (decide || trans.0.Noop? <== (trans.1.Noop? && !trans.1.fault))

    && ((trans.1.Message? && (!trans.1.openm || trans.1.allx)) || (trans.1.Timeout? && trans.1.openq) ==> ((trans.0.Decide? && trans.0.decision.Failed?) || (trans.0.Timeout? && trans.0.deadline.None?)))

    && (trans.0.Decide? && trans.0.decision.Failed? ==> (trans.1.Timeout? || trans.1.Message?) && trans.1.openq)

    // && ((trans.0.Decide? && trans.0.decision.Failed?) || (trans.0.Timeout? && trans.0.reg.Some?) <== (trans.1.Timeout? || trans.1.Message?) && trans.1.openq && !trans.1.openm)

    && (trans.1.Message? && trans.1.hasq.Some? && trans.1.hasq.v.AuthEntry? ==> !trans.0.Decide? && trans.0.reg.Some? && (trans.1.hasq.v.val == trans.0.reg.v))


    // && (trans.1.Start? || trans.1.Claim? || trans.1.Message? ==> trans.0.Timeout? || trans.0.Decide?)
    // && ((trans.1.Start? || trans.1.Claim? || trans.1.Message?) && !trans.1.active.Dormant? && trans.0.Timeout? ==> trans.0.deadline.None?)
    // && ((trans.1.Start? || trans.1.Claim? || trans.1.Message?) && !trans.1.active.Dormant? && trans.0.Decide? ==> trans.0.decision.Failed?)
  }

  ghost predicate InterpretFixed<Value>(val: Value, nodes: seq<Option.T<Right.Node>>) {
    var honest := Shared.MapSome(nodes);
    var fixed := Right.MapFixed(val, nodes);
    Quorum.Majority(Partition.Count(honest), Partition.Count(fixed))
  }

  ghost function New<Value(!new)>(delay: nat, duration0: nat) : BaseSpec.T<State, Transition, Task> {
    var spec := LeftA.New(delay, duration0);
    var spec1 := Right.New(delay, duration0);
    var pspec := Pair.Spec(spec, spec1);

    pspec.(init := Init(pspec.init), invar := Invar(pspec.next, pspec.invar))
  }
}

module LatentToFlowWithRegister {
  import Concrete = ConcreteLatentPollWithRegister
  import Abstract = LatentPollFlowWithRegister

  import Left = EphemeralQuorum
  import RightC = ConcreteLatentPoll
  import RightA = LatentPollFlow

  import RightRef = LatentToFlow

  import Shared = SharedCode

  import Net = Network

  import Fn = Function
  import Copair
  import Quorum
  import Partition

  import Inductive = SimpleInductive
  import Pair = SpecPair
  import Strength = SpecStrength

  predicate Fixed(decision: Left.Decision) {
    decision.Provisional? || decision.Unanimous?
  }

  type Refinement<!Value, !Sig, !Carrier> = Inductive.Refinement<
    Concrete.State,
    Concrete.Transition,
    Concrete.Task,
    Carrier,
    Abstract.State,
    Abstract.Transition,
    Abstract.Task,
    Copair.T<Carrier, (nat, Carrier)>>

  ghost function New<Value(!new), Sig(!new,00), Carrier(!new)>(delay: nat) : Refinement {
    Pair.Refinement(Inductive.IdentityRefinement(), RightRef.New<Value, Sig, Carrier>(delay))
  }
    
  lemma SoundnessTransInvar<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, st: Concrete.State, trans: Concrete.Transition)
    requires Concrete.New(sign, st.0.delay, st.0.duration0).invar(st, trans)
    requires Concrete.TransInvar(trans)
    requires RightA.Invar(st.0.delay)(RightRef.InterpretState(st.1), RightRef.InterpretTransition(trans.1))
    requires RightRef.NodesInvar(st.1)
    requires RightRef.InterpretState(Concrete.New(sign, st.0.delay, st.0.duration0).next(st, trans).1) == RightA.Next(RightRef.InterpretState(st.1), RightRef.InterpretTransition(trans.1))
    
    ensures Abstract.TransInvar(Pair.InterpretFn(Fn.Identity, RightRef.InterpretTransition)(trans))
  {
    var st' := Concrete.New(sign, st.0.delay, st.0.duration0).next(st, trans);
    var ast := RightRef.InterpretState(st.1);
    var ast' := RightRef.InterpretState(st'.1);
    var atrans := RightRef.InterpretTransition(trans.1);

    if trans.1.Timeout? {
      reveal RightRef.InterpretNodes();
      assert Shared.MapSome(st'.1.nodes) == Shared.MapSome(ast'.nodes);
      assert RightC.MapTimedOut(st'.1.nodes) == RightA.MapTimedOut(ast'.nodes) by {
        reveal RightC.MapTimedOut();
        reveal RightA.MapTimedOut();
      }
      assert RightC.MapNullVote(st'.1.nodes) == RightA.MapNotEntryVote(ast'.nodes) by {
        reveal RightC.MapNullVote();
        reveal RightA.MapNotEntryVote();
      }

      assert trans.1.openq ==> atrans.openq;
      assert trans.1.nullok ==> atrans.nullok;
    }

    assert (trans.1.Message? && trans.1.meta.Some? && trans.1.meta.v.Receive? && trans.1.meta.v.cert.Some? && trans.1.meta.v.cert.v.val.Some? ==> !trans.0.Decide? && (trans.1.meta.v.cert.v.val == trans.0.reg));


    var xtrans := Pair.InterpretFn(Fn.Identity, RightRef.InterpretTransition)(trans);
    if xtrans.1.Message? && xtrans.1.hasq.Some? && xtrans.1.hasq.v.AuthEntry? && xtrans.0.reg.Some? {
      assert trans.1.meta.v.cert.v.val.Some?;
      // assert xtrans.1.hasq.v == Shared.AuthSlotVal(Shared.LatestClaim(trans.1.meta.v.cert.v));

      var cert := st.1.nodes[trans.1.dest].v.cert;
      if cert.val.Some? {
        assert RightRef.NodeInvar(st.1, trans.1.dest) by {
          reveal RightRef.NodesInvar();
        }

        assert RightRef.ExistsReportEntryInCert(cert);
        reveal RightRef.ExistsReportEntryInCert();
        var src: nat :| src < |cert.reports| && cert.reports[src].Some? && cert.reports[src].v.ReportEntry?;
        assert src < |trans.1.meta.v.cert.v.reports| && trans.1.meta.v.cert.v.reports[src].Some? && trans.1.meta.v.cert.v.reports[src].v.ReportEntry?;
      } else {
        assert trans.1.src < |trans.1.meta.v.cert.v.reports|;
        assert trans.1.meta.v.cert.v.reports[trans.1.src].Some?;
        assert trans.1.meta.v.cert.v.reports[trans.1.src].v.ReportEntry?;
      }

      var src: nat :| src < |trans.1.meta.v.cert.v.reports| && trans.1.meta.v.cert.v.reports[src].Some? && trans.1.meta.v.cert.v.reports[src].v.ReportEntry?;
      Shared.LatestClaimEntry(trans.1.meta.v.cert.v.reports, src);
      assert Shared.LatestClaim(trans.1.meta.v.cert.v).AuthEntry?;
      assert Shared.AuthSlotVal(Shared.LatestClaim(trans.1.meta.v.cert.v)) == trans.1.meta.v.cert.v.val;
      // assert xtrans.1.hasq.v == trans.1.meta.v.cert.v.val;
      assert !xtrans.0.Decide?;
      // assert (xtrans.1.hasq.v == xtrans.0.reg);
    }
    // assert (xtrans.1.Message? && xtrans.1.hasq.Some? && xtrans.1.hasq.v.Some? && xtrans.0.reg.Some? ==> !xtrans.0.Decide? && (xtrans.1.hasq.v == xtrans.0.reg));
  }

  lemma Soundness<Value(!new), Sig(!new,00), Carrier(!new)>(sign: Concrete.Signer, delay: nat, duration0: nat)
    ensures Inductive.Refines(New<Value, Sig, Carrier>(delay), Concrete.New(sign, delay, duration0), Abstract.New(delay, duration0))
  {
    var ref := Pair.Refinement(Inductive.IdentityRefinement(), RightRef.New<Value, Sig, Carrier>(delay));
    var cspec := Concrete.New(sign, delay, duration0);
    var aspec := Abstract.New(delay, duration0);

    var pcspec := Pair.Spec(Left.New(delay, duration0), RightC.New<Value, Sig>(sign, delay, duration0));
    var paspec := Pair.Spec(Left.New(delay, duration0), RightA.New<Value>(delay, duration0));

    Inductive.IdentityRefines(Left.New<Value>(delay, duration0), Fn.Identity<Carrier>);
    RightRef.Soundness<Value, Sig, Carrier>(delay, duration0, sign);
    Pair.Refines(
      Inductive.IdentityRefinement(), RightRef.New<Value, Sig, Carrier>(delay),
      Left.New<Value>(delay, duration0), RightC.New<Value, Sig>(sign, delay, duration0),
      Left.New<Value>(delay, duration0), RightA.New<Value>(delay, duration0));
    Strength.Weakening(ref, pcspec, paspec, cspec.init, cspec.invar);

    forall st, trans | ref.invar(st) && cspec.invar(st, trans) && aspec.next(ref.interp.st(st), ref.interp.trans(trans)) == ref.interp.st(cspec.next(st, trans))
      ensures 
        var ast := ref.interp.st(st);
        var atrans := ref.interp.trans(trans);
        paspec.invar(ast, atrans) ==> aspec.invar(ast, atrans)
    {
      var ast := ref.interp.st(st);
      var atrans := ref.interp.trans(trans);
      if paspec.invar(ast, atrans) {
        var ahonest := Shared.MapSome(ast.1.nodes);
        var cond :=
    && atrans.1.Message?
    && (atrans.1.slot.AuthEntry? || atrans.1.slot.AuthOld?)
    && |atrans.1.slot.proof| == |ast.1.nodes|
    && Quorum.Supermajority(|ahonest|, Partition.Count(ahonest))
    && Shared.CheckProof(atrans.1.slot.proof);

        var honest := Shared.MapSome(st.1.nodes);
        assert honest == ahonest by {
          reveal RightRef.InterpretNodes();
        }

        var st' := pcspec.next(st, trans);
        var ast' := paspec.next(ast, atrans);
        assert ast' == ref.interp.st(st');

        SoundnessTransInvar(sign, st, trans);
        assert Abstract.TransInvar(atrans);
        assert aspec.invar(ast, atrans);
      }
    }

    reveal RightRef.InterpretNodes();
    reveal Concrete.HonestMatch();
    reveal Abstract.HonestMatch();
      
    reveal Strength.StrengtheningInit();
    reveal Strength.StrengtheningInvar();
    Strength.Strengthening(ref, cspec, paspec, aspec.init, aspec.invar);
  }
}

module LatentFromFlow {
  import Concrete = LatentPollFlowWithRegister
  import Abstract = CompoundQuorum
  import LatentPollFlow
  import LatentQuorum

  import Left = EphemeralQuorum
  import Right = LatentPollFlow
  import ConcreteLatentPoll
  import Impl = ByzantineLatentVotingRoundImplementation

  import Fn = Function
  import Option
  import Partition
  import Quorum
  import Seq
  import Copair

  import Order
  import Orders
  import Abstraction = SimpleSpecAbstraction
  import Inductive = SimpleInductive

  import Shared = SharedCode
  import API

  // TODO bad name: inconsistent with top-level status.Fixed?
  predicate Fixed(decision: Left.Decision) {
    decision.Provisional? || decision.Unanimous?
  }

  type RightRefinement<!Value, !Carrier> = Inductive.Refinement<
    Concrete.State,
    Concrete.Transition,
    Concrete.Task,
    Carrier,
    LatentQuorum.State,
    LatentQuorum.Transition,
    LatentQuorum.Task,
    (nat, Carrier)>

  type Refinement<!Value, !Carrier> = Inductive.Refinement<
    Concrete.State,
    Concrete.Transition,
    Concrete.Task,
    Carrier,
    Abstract.State,
    Abstract.Transition,
    Abstract.Task,
    (nat, Carrier)>

  ghost function InterpretState(st: Concrete.State) : Abstract.State {
    (st.0, RightInterpretState(st))
  }

  ghost function InterpretTransition(trans: Concrete.Transition) : Abstract.Transition {
    (trans.0, RightInterpretTransition(trans))
  }

  function Measure<Value, Carrier>(
    less: Order.T<Carrier>,
    task: Abstract.Task,
    st: Concrete.State,
    trans: Concrete.Transition,
    mu: Concrete.Task -> Carrier)
    : (nat, Carrier)
  {
    if task.I0? then
      (0, mu(Copair.I0(task.0)))
    else
      assert task.I1?;
      RightMeasure(less, task.1, st, trans, mu)
  }

  ghost function New<Value(!new), Carrier(!new)>() : Refinement {
    Inductive.Refinement(
      lessf := Orders.NatThen,
      interp := Abstraction.T(InterpretState, InterpretTransition),
      measure := Measure,
      invar := Invar)
  }

  function {:opaque} NodeReportsSome<Value>(reports: seq<Option.T<Shared.ViewReport<Value, ()>>>) : (res: seq<bool>)
    ensures |res| == |reports|
  {
    seq(|reports|, (i: nat) requires i < |reports| => reports[i].Some?)
  }

  ghost function ComputePrev(prev: Option.T<Shared.ViewCert>) : Option.T<LatentQuorum.AuthSlot> {
    if prev.None? then
      Option.None
    else
      Option.Some(LatentQuorum.AbstractAuthSlot(Shared.ComputePrevClaim(prev.v)))
  }

  // function ComputePrev<Value, Sig>(cert: Option.T<Shared.ViewCert>) : Option.T<LatentQuorum.Entry> {
  //   if cert.Some? then
  //     var claim := Shared.LatestClaim(cert.v);
  //     if claim.AuthEntry? then
  //       var view := cert.v.view;
  //       var val := claim.val;
  //       Option.Some(LatentQuorum.EntryOld(val, view))
  //     else if claim.AuthOld? then
  //       var view := claim.view;
  //       var val := claim.val;
  //       Option.Some(LatentQuorum.EntryOld(val, view))
  //     else
  //       Option.Some(LatentQuorum.EntryNull)
  //   else
  //     Option.None
  // }

  // function ComputePrev<Value, Sig>(cert: Option.T<Shared.ViewCert>) : Option.T<(Value, nat)> {
  //   if cert.Some? then
  //     var claim := Shared.LatestClaim(cert.v);
  //     if claim.AuthEntry? then
  //       var view := cert.v.view;
  //       var val := claim.val;
  //       Option.Some((val, view))
  //     else if claim.AuthOld? then
  //       var view := claim.view;
  //       var val := claim.val;
  //       Option.Some((val, view))
  //     else
  //       Option.None
  //   else
  //     Option.None
  // }

  ghost function InterpretNode(dec: Left.Decision, node: Right.Node) : LatentQuorum.Node {
    var super := Shared.CheckViewCertNoProofs(node.code.cert);
    var prev := ComputePrev(node.code.prev);
    if super then
      if Fixed(dec) && node.code.cert.val == Option.Some(dec.v) then
        LatentQuorum.Node(prev := prev, entry := Option.Some(LatentQuorum.AuthEntry(dec.v)))
      else
        var slot := Shared.LatestClaim(node.code.cert);
        if slot.AuthEntry? then
          LatentQuorum.Node(prev := prev, entry := Option.Some(LatentQuorum.AuthEntry(val := slot.val)))
        else if slot.AuthOld? then
          LatentQuorum.Node(prev := prev, entry := Option.Some(LatentQuorum.AuthOld(val := slot.val, view := slot.view)))
        else
          LatentQuorum.Node(prev := prev, entry := Option.Some(LatentQuorum.AuthNull))
      // LatentQuorum.Node(Option.Some(Fixed(dec) && node.code.cert.val == Option.Some(dec.v)))
    else
      LatentQuorum.Node(prev := prev, entry := Option.None)
  }

  ghost function {:opaque} InterpretNodes(dec: Left.Decision, nodes: seq<Option.T<Right.Node>>) : (res: seq<Option.T<LatentQuorum.Node>>)
    ensures |nodes| == |res|
  {
    seq(|nodes|, (i: nat) requires i < |nodes| => if nodes[i].Some? then Option.Some(InterpretNode(dec, nodes[i].v)) else Option.None)
  }

  function {:opaque} MapWaiting(nodes: seq<Option.T<Right.Node>>, node: Right.Node) : (res: seq<bool>)
    ensures |node.code.cert.reports| == |res|
  {
    seq(|node.code.cert.reports|, (i: nat) requires i < |node.code.cert.reports| => i < |nodes| && nodes[i].Some? && node.code.cert.reports[i].None?)
  }

  predicate InterpretOpen(nodes: seq<Option.T<Right.Node>>) {
    var honest := Shared.MapSome(nodes);
    var timeouts := LatentPollFlow.MapTimedOut(nodes);
    Quorum.Majority(Partition.Count(honest), Partition.Count(timeouts))
  }

  function {:opaque} Compact(elems: seq<Option.T<nat>>) : seq<nat> {
    if elems == [] then
      []
    else if elems[0].Some? then
      [elems[0].v] + Compact(elems[1..])
    else
      Compact(elems[1..])
  }

  predicate {:opaque} SeqOptionBoundedAbove(xs: seq<Option.T<nat>>, v: nat) {
    forall k: nat | k < |xs| :: xs[k].Some? ==> xs[k].v <= v
  }

  predicate {:opaque} AllNone(xs: seq<Option.T<nat>>) {
    forall i: nat | i < |xs| :: xs[i].None?
  }

  predicate {:opaque} Infimum(xs: seq<Option.T<nat>>, x: nat) {
    forall i: nat | i < |xs| && xs[i].Some? :: x <= xs[i].v
  }

  predicate {:opaque} PrefixLess(xs: seq<Option.T<nat>>, x: nat, k: nat) {
    forall i: nat | i < |xs| && i < k && xs[i].Some? :: x < xs[i].v
  }

  function {:opaque} MinIndex(xs: seq<Option.T<nat>>) : (idx: nat)
    ensures idx <= |xs|
    ensures idx == |xs| ==> AllNone(xs)
    ensures idx < |xs| ==> xs[idx].Some?
    ensures idx < |xs| ==> Infimum(xs, xs[idx].v)
    ensures idx < |xs| ==> PrefixLess(xs, xs[idx].v, idx)
  {
    reveal Infimum();
    reveal PrefixLess();
    reveal AllNone();
    if |xs| == 0 then
      0
    else
      var idx' := MinIndex(xs[1..]);
      if xs[0].None? then
        1 + idx'
      else if idx' == |xs[1..]| then
        0
      else
        if xs[0].v > xs[1 + idx'].v then
          1 + idx'
        else
          0
  }
    
  predicate {:opaque} PrefixNot(xs: seq<Option.T<nat>>, x: nat, k: nat) {
    forall i: nat | i < |xs| && i < k && xs[i].Some? :: xs[i].v != x
  }

  function {:opaque} FirstIndex(xs: seq<Option.T<nat>>, elem: nat) : (idx: nat)
    ensures idx <= |xs|
    ensures idx < |xs| ==> (xs[idx] == Option.Some(elem))
    ensures PrefixNot(xs, elem, idx)
  {
    reveal PrefixNot();
    if |xs| == 0 then
      0
    else
      var idx' := FirstIndex(xs[1..], elem);
      if xs[0] != Option.Some(elem) then
        1 + idx'
      else
        0
  }

  function {:opaque} Rank(xs: seq<Option.T<nat>>, k: nat) : (xk: Option.T<nat>)
    ensures xk.Some? ==> xk in xs
    decreases k
  {
    var idx := MinIndex(xs);
    if idx == |xs| then
      Option.None
    else
      assert idx < |xs|;
      assert xs[idx].Some?;
      var elem := xs[idx].v;
      if k == 0 then
        Option.Some(elem)
      else
        var del := FirstIndex(xs, elem);
        assert del < |xs| by { reveal PrefixNot(); }
        Rank(xs[del := Option.None], k-1)
  }

  function RankedOpen(nodes: seq<Option.T<Right.Node>>) : Option.T<nat> {
    var honest := Shared.MapSome(nodes);
    var sendts := LatentPollFlow.MapSendTimes(nodes);
    var smajority := Quorum.SmallestMajority(Partition.Count(honest)) - 1;
    Rank(sendts, smajority)
  }

  function Min0(node: Option.T<Right.Node>) : nat {
    if node.Some? then node.v.sendt else 0
  }

  function {:opaque} FillOpenTimes(nodes: seq<Option.T<Right.Node>>) : (res: seq<nat>)
    ensures |nodes| == |res|
  {
    seq(|nodes|, (i: nat) requires i < |nodes| => Min0(nodes[i]))
  }

  function InterpretOpenTime(nodes: seq<Option.T<Right.Node>>) : Option.T<(bool, nat)> {
    if InterpretOpen(nodes) then
      if LatentPollFlow.AllNodesLate(nodes) then
        var sendts := FillOpenTimes(nodes);
        var idx := Seq.FindMax(sendts);
        if idx < |sendts| then
          Option.Some((true, sendts[idx]))
        else
          // unreachable
          Option.Some((true, 0))
      else
        if RankedOpen(nodes).Some? then
          Option.Some((false, RankedOpen(nodes).v))
        else
          // unreachable
          Option.None
    else
      Option.None
  }

  predicate {:opaque} AllDormant(nodes: seq<Option.T<Right.Node>>) {
    forall id: nat | id < |nodes| && nodes[id].Some? :: nodes[id].v.code.phase.Dormant?
  }

  ghost function InterpretStatus(st: Concrete.State) : LatentQuorum.Status {
    if Right.InterpretNullOk(st.1.nodes) then
      LatentQuorum.NullOk
    else if Fixed(st.0.decision) && Concrete.InterpretFixed(st.0.decision.v, st.1.nodes) then
      LatentQuorum.Fixed
    else
      LatentQuorum.Default
  }

  ghost function RightInterpretState(st: Concrete.State) : LatentQuorum.State {
    LatentQuorum.State(
      delay := st.0.delay,
      time := st.1.time,
      stable := st.1.stable,
      reg := if Fixed(st.0.decision) then Option.Some(st.0.decision.v) else Option.None,
      open := InterpretOpenTime(st.1.nodes),
      alldormant := AllDormant(st.1.nodes),
      status := InterpretStatus(st),
      phase := Right.InterpretPhase(st.1.nodes),
      nodes := InterpretNodes(st.0.decision, st.1.nodes))
  }

  ghost function RightInterpretTransition(trans: Concrete.Transition) : LatentQuorum.Transition {
    if trans.0.Decide? && (trans.0.decision.Provisional? || trans.0.decision.Unanimous?) then
      if trans.1.Noop? && !trans.1.fault then
        LatentQuorum.Assign(v := Option.Some(trans.0.decision.v))
      else
        // unreachable
        LatentQuorum.Noop
    else if trans.1.Stabilize? then
      LatentQuorum.Stabilize
    else if trans.1.Tick? then
      LatentQuorum.Tick
    else if trans.1.Timeout? then
      if trans.1.openq then
        LatentQuorum.Set(nullok := trans.1.nullok, allx := trans.1.allx)
      else
        LatentQuorum.Noop
    else if trans.1.Start? then
      var prev := if trans.1.ok then ComputePrev(trans.1.prev) else Option.None;
      LatentQuorum.Start(phase := ConcreteLatentPoll.InterpretPhase(trans.1.active), id := trans.1.dest, open := trans.1.openq, wakeup := trans.1.wakeup, prev := prev)
    else if trans.1.Claim? then
      LatentQuorum.Fix(id := trans.1.dest, fixed := trans.1.fixed)
    else if trans.1.Message? then
      if trans.1.hasq.Some? then
        LatentQuorum.Done(phase := ConcreteLatentPoll.InterpretPhase(trans.1.active), id := trans.1.dest, entry := trans.1.hasq.v, allx := trans.1.allx, nullok := trans.1.nullok, allq := trans.1.allq)
      else
        LatentQuorum.MaybeOpen(phase := ConcreteLatentPoll.InterpretPhase(trans.1.active), open := trans.1.openq, openm := trans.1.openm, allx := trans.1.allx, nullok := trans.1.nullok)
    else
      LatentQuorum.Noop
  }

  function RightMeasure<Value, Carrier>(
    less: Order.T<Carrier>,
    task: LatentQuorum.Task,
    st: Concrete.State,
    trans: Concrete.Transition,
    mu: Concrete.Task -> Carrier)
    : (nat, Carrier)
  {
    if task.StabilizeF? then
      (0, mu(Copair.I1(Right.StabilizeF)))
    else if task.TickF? then
      (0, mu(Copair.I1(Right.TickF)))
    else
      assert task.DoneF?;
      if Right.Honest(st.1, task.id) then
        var rnode := st.1.nodes[task.id].v;
        var waiting := MapWaiting(st.1.nodes, rnode);
        var pick := Seq.Find(waiting);
        (Partition.Count(waiting), mu(Copair.I1(Right.MessageF(dest := task.id, src := pick))))
      else
        // irrelevant
        (0, mu(Copair.I1(Right.StabilizeF)))
  }

  ghost function RightNew<Value(!new), Carrier(!new)>() : RightRefinement {
    Inductive.Refinement(
      lessf := Orders.NatThen,
      interp := Abstraction.T(RightInterpretState, RightInterpretTransition),
      measure := RightMeasure,
      invar := Invar)
  }

  ghost predicate {:opaque} ExistsReportEntryInCert(cert: Shared.ViewCert) {
    exists src: nat ::
      && src < |cert.reports|
      && cert.reports[src].Some?
      && cert.reports[src].v.ReportEntry?
  }

  ghost predicate NodeInvar(st: Concrete.State, node: Right.Node) {
    && (|node.code.cert.reports| == |st.1.nodes|)
    && (node.code.cert.val.Some? ==> (Fixed(st.0.decision) && (node.code.cert.val == Option.Some(st.0.decision.v)) && ExistsReportEntryInCert(node.code.cert)))
    && (node.code.view == st.1.view)
    && (node.code.claim.AuthEntry? ==> Fixed(st.0.decision) && node.code.claim.val == st.0.decision.v)
    && (!node.code.claim.AuthOld?)
    && (node.sendt <= st.1.time)
  }

  ghost predicate {:opaque} NodesInvar(st: Concrete.State) {
    forall i: nat | Right.Honest(st.1, i) :: NodeInvar(st, st.1.nodes[i].v)
  }

  ghost predicate NodeReportInvar(st: Concrete.State, dnode: Right.Node, src: nat) {
    && src < |dnode.code.cert.reports|
    && dnode.code.cert.reports[src].Some?
    && Right.Honest(st.1, src)
    ==>
    var report := dnode.code.cert.reports[src].v;
    && st.1.nodes[src].v.code.phase.Late?
    && (report.ReportEntry? == st.1.nodes[src].v.code.claim.AuthEntry?)
    // && (report.ReportOld? == st.1.nodes[src].v.code.claim.AuthOld?)
    && (st.1.nodes[src].v.code.claim.AuthEntry? ==> dnode.code.cert.val.Some? && (dnode.code.cert.val.v == st.1.nodes[src].v.code.claim.val))
    && var prev := ComputePrev(st.1.nodes[src].v.code.prev);
      && (report.ReportNull? ==> prev.None? || prev.v.AuthNull?)
      && (report.ReportOld? ==> prev.Some? && prev.v.AuthOld? && prev.v.view == report.view && prev.v.val == report.val)
  }

  ghost predicate NodeNullReportInvar(dnode: Right.Node, src: nat) {
    && src < |dnode.code.cert.reports|
    && dnode.code.cert.reports[src].Some?
    && dnode.code.cert.val.None?
    ==>
    !dnode.code.cert.reports[src].v.ReportEntry?
  }

  ghost predicate NodeLateInvar(dnode: Right.Node) {
    Shared.CheckMinorViewCertNoProofs(dnode.code.cert) ==> dnode.code.phase.Late?
  }

  ghost predicate {:opaque} NodesLateInvar(st: Concrete.State) {
    forall i: nat | Right.Honest(st.1, i) :: NodeLateInvar(st.1.nodes[i].v)
  }

  ghost predicate {:opaque} NodeNullReportsInvar(st: Concrete.State) {
    forall i: nat, k: nat | Right.Honest(st.1, i) && k < |st.1.nodes| :: NodeNullReportInvar(st.1.nodes[i].v, k)
  }


  ghost predicate {:opaque} NodeReportsInvar(st: Concrete.State) {
    forall i: nat, k: nat | Right.Honest(st.1, i) && Right.Honest(st.1, k) :: NodeReportInvar(st, st.1.nodes[i].v, k)
  }

  ghost predicate {:opaque} RegisterAuthNull(st: Concrete.State) {
    !Fixed(st.0.decision) ==> (forall i: nat | Right.Honest(st.1, i) :: st.1.nodes[i].v.code.claim.AuthNull?)
  }

  ghost predicate {:opaque} NodeVacuousMatchInvar(st: Concrete.State) {
    forall src: nat, dest: nat | LatentPollFlow.Honest(st.1, src) && LatentPollFlow.Honest(st.1, dest) :: !LatentPollFlow.VacuousMismatch(st.1.nodes[src].v, st.1.nodes[dest].v)
  }

  ghost predicate Invar(st: Concrete.State) {
    && NodesInvar(st)
    && NodeReportsInvar(st)
    && NodeNullReportsInvar(st)
    && RegisterAuthNull(st)
    && NodesLateInvar(st)
    && NodeVacuousMatchInvar(st)
    && Concrete.HonestMatch(st)
    && Quorum.Supermajority(|st.1.nodes|, Partition.Count(Shared.MapSome(st.1.nodes)))
    && (st.0.decision.Failed? ==> InterpretOpen(st.1.nodes))
  }

  lemma SoundnessInit<Value(!new)>(st: Concrete.State)
    requires Concrete.New(st.0.delay, st.0.duration0).init(st)
    ensures Invar(st)
    ensures LatentQuorum.New(st.0.delay).init(RightInterpretState(st))
  {
    var ast := (RightInterpretState(st));

    forall i: nat | i < |ast.nodes|
      ensures LatentQuorum.NodeInit(ast, i)
    {
      reveal InterpretNodes();
      if LatentQuorum.Honest(ast, i) {
        var node := ast.nodes[i].v;
        assert node == InterpretNode(st.0.decision, st.1.nodes[i].v);
        reveal Shared.ViewCertPartition();
        var cert := st.1.nodes[i].v.code.cert;
        assert Shared.ViewCertPartition(cert) == Partition.NoneN(|cert.reports|) by {
          reveal Partition.NoneN();
        }
        Partition.CountNone(Partition.NoneN(|cert.reports|));
        assert Partition.Count(Shared.ViewCertPartition(cert)) == 0;
        assert node.entry.None?;
      }
    }
    reveal NodesInvar();
    reveal NodeReportsInvar();
    reveal NodeNullReportsInvar();
    reveal RegisterAuthNull();
    reveal NodeVacuousMatchInvar();

    var timeouts := LatentPollFlow.MapTimedOut(st.1.nodes);
    assert timeouts == Partition.NoneN(|timeouts|) by {
      reveal LatentPollFlow.MapTimedOut();
      reveal Partition.NoneN();
    }
    Partition.CountNone(timeouts);

    var nvotes := LatentPollFlow.MapNotEntryVote(st.1.nodes);
    assert nvotes == Partition.NoneN(|nvotes|) by {
      reveal LatentPollFlow.MapNotEntryVote();
      reveal Partition.NoneN();
    }
    Partition.CountNone(nvotes);

    var honest := Shared.MapSome(st.1.nodes);
    var active := LatentPollFlow.MapActive(st.1.nodes);
    Partition.Count1(honest);
    var i: nat :| i < |honest| && honest[i];
    reveal LatentPollFlow.MapActive();
    assert !active[i];
    assert honest != active;
    assert active == Partition.NoneN(|st.1.nodes|) by {
      reveal Partition.NoneN();
    }
    Partition.CountNone(Partition.NoneN(|st.1.nodes|));

    forall i: nat | Right.Honest(st.1, i)
      ensures !Shared.CheckMinorViewCertNoProofs(st.1.nodes[i].v.code.cert)
    {
      var cert := st.1.nodes[i].v.code.cert;
      reveal Shared.ViewCertPartition();
      Partition.Count1(Shared.ViewCertPartition(cert));
    }
    reveal NodesLateInvar();

    assert ast.alldormant by {
      reveal AllDormant();
    }

    assert LatentQuorum.Init(st.0.delay)(ast);
  }

  lemma SoundnessNodeInvar<Value(!new)>(st: Concrete.State, st': Concrete.State, trans: Concrete.Transition, i: nat)
    requires st' == Concrete.New(st.0.delay, st.0.duration0).next(st, trans)
    requires Concrete.New(st.0.delay, st.0.duration0).invar(st, trans)
    requires Invar(st)
    requires Right.Honest(st'.1, i)
    requires NodeInvar(st, st.1.nodes[i].v)
    ensures NodeInvar(st', st'.1.nodes[i].v)
  {
    var node := st.1.nodes[i].v;
    var node' := st'.1.nodes[i].v;
    assert (|node.code.cert.reports| == |st.1.nodes|);
    assert (|node'.code.cert.reports| == |st'.1.nodes|);

    var cert := node.code.cert;
    var cert' := node'.code.cert;
    if node'.code.cert.val.Some? {
      if node.code.cert.val.Some? {
        assert ExistsReportEntryInCert(node.code.cert);
        reveal ExistsReportEntryInCert();
        var src: nat :| src < |cert.reports| && cert.reports[src].Some? && cert.reports[src].v.ReportEntry?;
        assert src < |cert'.reports| && cert'.reports[src].Some? && cert'.reports[src].v.ReportEntry?;
        assert ExistsReportEntryInCert(node'.code.cert);
      } else {
        reveal ExistsReportEntryInCert();
        var src := trans.1.src;
        assert src < |cert'.reports| && cert'.reports[src].Some? && cert'.reports[src].v.ReportEntry?;
        assert ExistsReportEntryInCert(node'.code.cert);
      }
    }
  }

  lemma SoundnessNodeReportsInvar<Value(!new)>(st: Concrete.State, st': Concrete.State, trans: Concrete.Transition, i: nat, k: nat)
    requires st' == Concrete.New(st.0.delay, st.0.duration0).next(st, trans)
    requires Concrete.New(st.0.delay, st.0.duration0).invar(st, trans)
    requires Invar(st)
    requires Right.Honest(st'.1, i)
    requires NodeInvar(st, st.1.nodes[i].v)
    requires NodeReportInvar(st, st.1.nodes[i].v, k)
    ensures NodeReportInvar(st', st'.1.nodes[i].v, k)
  {
    var src := k;

    var dnode := st.1.nodes[i].v;
    var dnode' := st'.1.nodes[i].v;

    var cond := src < |dnode.code.cert.reports| && dnode.code.cert.reports[src].Some? && Right.Honest(st.1, src);
    var cond' := src < |dnode'.code.cert.reports| && dnode'.code.cert.reports[src].Some? && Right.Honest(st.1, src);

    if cond' {
      if cond {
        assert (dnode.code.cert.reports[src].v.ReportEntry? == st.1.nodes[src].v.code.claim.AuthEntry?);
        assert (dnode'.code.cert.reports[src].v.ReportEntry? == st'.1.nodes[src].v.code.claim.AuthEntry?);
      } else {
        assert trans.1.Message?;
      }

    }
  }

  lemma SoundnessNext<Value(!new)>(st: Concrete.State, trans: Concrete.Transition)
    requires Concrete.New(st.0.delay, st.0.duration0).invar(st, trans)
    requires Invar(st)
    ensures Invar(Concrete.New(st.0.delay, st.0.duration0).next(st, trans))
  {
    var st' := Concrete.New(st.0.delay, st.0.duration0).next(st, trans);

    assert Concrete.HonestMatch(st') by {
      reveal Concrete.HonestMatch();
    }

    assert Shared.MapSome(st'.1.nodes) == Shared.MapSome(st.1.nodes);
    assert Quorum.Supermajority(|st'.1.nodes|, Partition.Count(Shared.MapSome(st'.1.nodes)));

    forall i: nat | Right.Honest(st'.1, i)
      ensures NodeInvar(st', st'.1.nodes[i].v)
    {
      assert NodeInvar(st, st.1.nodes[i].v) by { reveal NodesInvar(); }
      SoundnessNodeInvar(st, st', trans, i);
    }

    assert NodesInvar(st') by { reveal NodesInvar(); }

    forall i: nat, k: nat | Right.Honest(st'.1, i) && Right.Honest(st'.1, k)
      ensures NodeReportInvar(st', st'.1.nodes[i].v, k)
    {
      assert NodeInvar(st, st.1.nodes[i].v) by { reveal NodesInvar(); }
      reveal NodeReportsInvar();
      SoundnessNodeReportsInvar(st, st', trans, i, k);
    }

    assert NodeReportsInvar(st') by { reveal NodeReportsInvar(); }

    forall i: nat, k: nat | Right.Honest(st'.1, i) && k < |st'.1.nodes|
      ensures NodeNullReportInvar(st'.1.nodes[i].v, k)
    {
      assert NodeInvar(st, st.1.nodes[i].v) by { reveal NodesInvar(); }

      var dnode := st.1.nodes[i].v;
      var dnode' := st'.1.nodes[i].v;

      reveal NodeNullReportsInvar();
      assert NodeNullReportInvar(dnode, k);
      assert NodeNullReportInvar(dnode', k);
    }

    assert NodeNullReportsInvar(st') by { reveal NodeNullReportsInvar(); }

    if !Fixed(st'.0.decision) {
      forall i: nat | Right.Honest(st'.1, i)
        ensures st'.1.nodes[i].v.code.claim.AuthNull?
      {
        reveal RegisterAuthNull();
        assert st.1.nodes[i].v.code.claim.AuthNull?;
        if !st'.1.nodes[i].v.code.claim.AuthNull? {
          assert trans.1.Claim?;
          assert trans.0.Done?;

          assert false;
        }
      }
    }

    assert RegisterAuthNull(st') by { reveal RegisterAuthNull(); }

    if st'.0.decision.Failed? {
      if st.0.decision.Failed? {
        assert InterpretOpen(st.1.nodes);
        
        var honest := Shared.MapSome(st.1.nodes);
        var honest' := Shared.MapSome(st'.1.nodes);
        var timeouts := Right.MapTimedOut(st.1.nodes);
        var timeouts' := Right.MapTimedOut(st'.1.nodes);

        assert honest == honest';
        assert Partition.Sub(timeouts, timeouts') by {
          reveal Right.MapTimedOut();
          reveal Partition.SubOver();
        }
        Partition.LessEq(timeouts, timeouts');

        assert InterpretOpen(st'.1.nodes);
      } else {
        assert InterpretOpen(st'.1.nodes);
      }
    }

    assert NodesLateInvar(st);
    forall i: nat | Right.Honest(st'.1, i)
      ensures NodeLateInvar(st'.1.nodes[i].v)
    {
      reveal NodesLateInvar();
      assert NodeLateInvar(st.1.nodes[i].v);

      var cert := st.1.nodes[i].v.code.cert;
      var cert' := st'.1.nodes[i].v.code.cert;
      if !Shared.CheckMinorViewCertNoProofs(cert) && Shared.CheckMinorViewCertNoProofs(cert') {
        assert st'.1.nodes[i].v.code.phase.Late?;
      }
    }
    assert NodesLateInvar(st') by { reveal NodesLateInvar(); }

    forall src: nat, dest: nat | LatentPollFlow.Honest(st'.1, src) && LatentPollFlow.Honest(st'.1, dest)
      ensures !LatentPollFlow.VacuousMismatch(st'.1.nodes[src].v, st'.1.nodes[dest].v)
    {
      assert !LatentPollFlow.VacuousMismatch(st.1.nodes[src].v, st.1.nodes[dest].v) by {
        reveal NodeVacuousMatchInvar();
      }
      if LatentPollFlow.VacuousMismatch(st'.1.nodes[src].v, st'.1.nodes[dest].v) {
        assert NodeInvar(st', st'.1.nodes[dest].v) by {
          reveal NodesInvar();
        }
        assert NodeInvar(st', st'.1.nodes[src].v) by {
          reveal NodesInvar();
        }
        assert false;
      }
    }

    assert NodeVacuousMatchInvar(st') by { reveal NodeVacuousMatchInvar(); }
  }

  lemma CertTimedOutOverlap(st: Concrete.State, dest: nat)
    requires Right.Honest(st.1, dest)
    requires NodeInvar(st, st.1.nodes[dest].v)
    requires NodeReportsInvar(st)
    requires var honest := Shared.MapSome(st.1.nodes); Quorum.Supermajority(|honest|, Partition.Count(honest))
    requires var reps := Shared.ViewCertPartition(st.1.nodes[dest].v.code.cert); Quorum.Supermajority(|reps|, Partition.Count(reps))
    ensures Quorum.Majority(Partition.Count(Shared.MapSome(st.1.nodes)), Partition.Count(LatentPollFlow.MapTimedOut(st.1.nodes)))
  {
    var honest := Shared.MapSome(st.1.nodes);
    var super := Shared.CheckViewCertNoProofs(st.1.nodes[dest].v.code.cert);
    var reps := Shared.ViewCertPartition(st.1.nodes[dest].v.code.cert);
    assert Quorum.Supermajority(|reps|, Partition.Count(reps));

    var timeouts := LatentPollFlow.MapTimedOut(st.1.nodes);

    assert NodeInvar(st, st.1.nodes[dest].v) by {
      reveal NodesInvar();
    }

    var rh := Partition.And(reps, honest);
    Partition.SubAllN(reps);
    Partition.SubAllN(honest);
    Partition.Multiply(reps, honest, Partition.AllN(|reps|));
    Partition.AndSub(reps, honest);
    Partition.Negate(rh, reps);
    Partition.Negate(rh, honest);
    assert Quorum.Majority(Partition.Count(honest), Partition.Count(rh));

    assert Partition.Sub(rh, timeouts) by {
      assert NodeReportsInvar(st);

      forall i: nat | i < |rh| && rh[i]
        ensures timeouts[i]
      {
        reveal Partition.And();
        assert reps[i];
        assert honest[i];

        reveal LatentPollFlow.MapTimedOut();
        reveal Shared.ViewCertPartition();

        assert NodeReportInvar(st, st.1.nodes[dest].v, i) by {
          reveal NodeReportsInvar();
        }
      }

      reveal Partition.SubOver();
    }
    Partition.LessEq(rh, timeouts);
  }

  lemma SoundnessLocalMessageNodeHelper<Value(!new)>(st: Concrete.State, i: nat)
    requires Invar(st)
    requires Right.Honest(st.1, i)
    requires var reps := Shared.ViewCertPartition(st.1.nodes[i].v.code.cert); Quorum.Supermajority(|reps|, Partition.Count(reps))
    requires !LatentPollFlow.InterpretNullOk(st.1.nodes)
    ensures Fixed(st.0.decision)
    ensures st.1.nodes[i].v.code.cert.val == Option.Some(st.0.decision.v)
  {
    var node := st.1.nodes[i].v;
    var reps := Shared.ViewCertPartition(node.code.cert);
    assert Quorum.Supermajority(|reps|, Partition.Count(reps));

    var honest := Shared.MapSome(st.1.nodes);
    
    assert NodeInvar(st, node) by {
      reveal NodesInvar();
    }

    var rh := Partition.And(reps, honest);
    Partition.SubAllN(reps);
    Partition.SubAllN(honest);
    Partition.Multiply(reps, honest, Partition.AllN(|reps|));
    Partition.AndSub(reps, honest);
    Partition.Negate(rh, reps);
    Partition.Negate(rh, honest);
    assert Quorum.Majority(Partition.Count(honest), Partition.Count(rh));

    if node.code.cert.val.None? {
      var nvotes := Right.MapNotEntryVote(st.1.nodes);
      assert Partition.Sub(rh, nvotes) by {
        forall k: nat | k < |rh| && rh[k]
          ensures nvotes[k]
        {
          assert reps[k] && honest[k] by { reveal Partition.And(); }
          assert NodeNullReportInvar(node, k) by { reveal NodeNullReportsInvar(); }
          reveal Shared.ViewCertPartition();
          assert NodeReportInvar(st, node, k) by { reveal NodeReportsInvar(); }
          assert NodeInvar(st, st.1.nodes[k].v) by { reveal NodesInvar(); }
          reveal Right.MapNotEntryVote();
        }
        reveal Partition.SubOver();
      }
      Partition.LessEq(rh, nvotes);

      assert Right.InterpretNullOk(st.1.nodes);
      assert false;
    }
    assert node.code.cert.val.Some?;
  }

  lemma InterpretOpenRankedSome(nodes: seq<Option.T<Right.Node>>)
    ensures Quorum.Majority(Partition.Count(Shared.MapSome(nodes)), Partition.Count(LatentPollFlow.MapTimedOut(nodes))) ==> RankedOpen(nodes).Some?
  {
    var honest := Shared.MapSome(nodes);
    var timeouts := LatentPollFlow.MapTimedOut(nodes);
    var smajority := Quorum.SmallestMajority(Partition.Count(honest)) - 1;
    if Quorum.Majority(Partition.Count(honest), Partition.Count(timeouts)) {
      var sendts := LatentPollFlow.MapSendTimes(nodes);
      assert Shared.MapSome(sendts) == timeouts by {
        reveal LatentPollFlow.MapTimedOut();
        reveal LatentPollFlow.MapSendTimes();
      }
      Quorum.SmallestMajorityMinimal(Partition.Count(honest), Partition.Count(Shared.MapSome(sendts)));
      RankSome(sendts, smajority);
      
      assert Rank(LatentPollFlow.MapSendTimes(nodes), smajority).Some?;
      assert InterpretOpen(nodes);
      assert RankedOpen(nodes).Some?;
    }
  }

  lemma SoundnessInvarClaim<Value(!new)>(st: Concrete.State, trans: Concrete.Transition)
    requires Invar(st)
    requires Concrete.New(st.0.delay, st.0.duration0).invar(st, trans)
    requires RightInterpretState(Concrete.New(st.0.delay, st.0.duration0).next(st, trans)) == LatentQuorum.New(st.0.delay).next(RightInterpretState(st), RightInterpretTransition(trans))
    requires trans.1.Claim?
    ensures LatentQuorum.Invar(RightInterpretState(st), RightInterpretTransition(trans))
  {
    SoundnessNext(st, trans);

    var goal := LatentQuorum.Invar(RightInterpretState(st), RightInterpretTransition(trans));

    var cspec := Concrete.New(st.0.delay, st.0.duration0);
    var st' := cspec.next(st, trans);

    var ast := RightInterpretState(st);
    var atrans := RightInterpretTransition(trans);

    var honest := Shared.MapSome(st.1.nodes);
    var honest' := Shared.MapSome(st'.1.nodes);
    assert honest == honest';

    var active := LatentPollFlow.MapActive(st.1.nodes);
    var active' := LatentPollFlow.MapActive(st'.1.nodes);

    if ast.phase.Active? && atrans.Start? {
      assert LatentPollFlow.InterpretPhase(st.1.nodes).Active?;
      assert active == active' by {
        reveal LatentPollFlow.MapActive();
      }
    }

    if atrans.Fix? && atrans.fixed {
      assert RightInterpretState(st') == LatentQuorum.Next(RightInterpretState(st), RightInterpretTransition(trans));

      assert trans.1.fixed;
      assert (Right.Honest(st.1, trans.1.dest) && Right.InterpretFixed(trans.1.val, st'.1.nodes));

      var fixed' := Right.MapFixed(trans.1.val, st'.1.nodes);
      assert Quorum.Majority(Partition.Count(honest), Partition.Count(fixed'));

      if LatentPollFlow.InterpretNullOk(st'.1.nodes) {
        var nvotes' := Right.MapNotEntryVote(st'.1.nodes);

        assert Partition.Sub(nvotes', honest') by {
          reveal Partition.SubOver();
          reveal LatentPollFlow.MapNotEntryVote();
        }
        Partition.Negate(nvotes', honest');

        assert Partition.Sub(fixed', Partition.Compl(nvotes', honest')) by {
          reveal Partition.SubOver();
          reveal Partition.Compl();
          reveal LatentPollFlow.MapNotEntryVote();
          reveal LatentPollFlow.MapFixed();
        }
        Partition.LessEq(fixed', Partition.Compl(nvotes', honest'));

        assert false;
      }
      assert !LatentPollFlow.InterpretNullOk(st'.1.nodes);
    }

    if atrans.Start? {
      assert trans.1.Message? || trans.1.Start? || trans.1.Claim?;
      if trans.1.Message? {
        assert trans.1.openm == (InterpretOpen(st.1.nodes) == trans.1.openq);
      } else {
        assert LatentPollFlow.MapTimedOut(st'.1.nodes) == LatentPollFlow.MapTimedOut(st.1.nodes) by {
          reveal LatentPollFlow.MapTimedOut();
        }
        InterpretOpenRankedSome(st.1.nodes);
        assert atrans.open == ast.open.Some?;
      }

      if atrans.open {
        assert Partition.Sub(LatentPollFlow.MapTimedOut(st'.1.nodes), LatentPollFlow.MapActive(st'.1.nodes)) by {
          reveal LatentPollFlow.MapTimedOut();
          reveal LatentPollFlow.MapActive();
          reveal Partition.SubOver();
        }
        Partition.LessEq(LatentPollFlow.MapTimedOut(st'.1.nodes), LatentPollFlow.MapActive(st'.1.nodes));
      }
    }
      
    assert LatentQuorum.Invar(RightInterpretState(st), RightInterpretTransition(trans));
    assert goal;
  }

  lemma SoundnessAllHonestComplete(st: Concrete.State)
    ensures LatentQuorum.AllHonestComplete(RightInterpretState(st)) == LatentPollFlow.AllCertsReceived(st.1)
  {
    var ast := RightInterpretState(st);
    reveal InterpretNodes();
    reveal LatentQuorum.AllHonestComplete();
    reveal LatentPollFlow.AllCertsReceived();

    if LatentQuorum.AllHonestComplete(ast) {
      forall i: nat | i < |st.1.nodes| && LatentPollFlow.Honest(st.1, i)
        ensures Shared.CheckViewCertNoProofs(st.1.nodes[i].v.code.cert)
      {
        assert LatentQuorum.Honest(ast, i);
        assert ast.nodes[i].v.entry.Some?;
      }
    }

    assert LatentQuorum.AllHonestComplete(ast) ==> LatentPollFlow.AllCertsReceived(st.1);
    assert LatentQuorum.AllHonestComplete(ast) <== LatentPollFlow.AllCertsReceived(st.1);
  }

  predicate PartialAbstractDoneInvar(st: LatentQuorum.State, trans: LatentQuorum.Transition) {
    var st' := LatentQuorum.Next(st, trans);
    && (trans.Done? ==>
      && !st.phase.Blocked?
      && st.open.Some?
      && (!trans.entry.AuthEntry? ==> st.status.NullOk?)
      && (trans.entry.AuthEntry? ==> st.reg.Some?)
      && LatentQuorum.Honest(st, trans.id))
    && (trans.MaybeOpen? ==>
      && ((trans.nullok || trans.allx) ==> !st'.phase.Blocked?)
      && (st.phase.Active? ==> trans.phase.Active?)
      && (trans.nullok ==> trans.open)
      && (trans.open ==> !st'.phase.Blocked?)
      && (trans.nullok ==> trans.open)
      && (trans.allx ==> trans.open)
      && (trans.openm == (trans.open == st.open.Some?)))
  }

  lemma SoundnessInvarMessagePartial<Value(!new)>(st: Concrete.State, trans: Concrete.Transition)
    requires Invar(st)
    requires Concrete.New(st.0.delay, st.0.duration0).invar(st, trans)
    requires trans.1.Message?
    ensures PartialAbstractDoneInvar(RightInterpretState(st), RightInterpretTransition(trans))
  {
    SoundnessNext(st, trans);

    var cspec := Concrete.New(st.0.delay, st.0.duration0);
    var st' := cspec.next(st, trans);

    var ast := RightInterpretState(st);
    var atrans := RightInterpretTransition(trans);

    var honest := Shared.MapSome(st.1.nodes);
    var honest' := Shared.MapSome(st'.1.nodes);
    assert honest == honest';

    var active := LatentPollFlow.MapActive(st.1.nodes);
    var active' := LatentPollFlow.MapActive(st'.1.nodes);

    if atrans.MaybeOpen? && atrans.nullok {
      var timeouts' := Right.MapTimedOut(st'.1.nodes);
      var nvotes' := Right.MapNotEntryVote(st'.1.nodes);
      assert Partition.Sub(nvotes', timeouts') by {
        reveal Partition.SubOver();
        reveal Right.MapTimedOut();
        reveal Right.MapNotEntryVote();
      }
      Partition.LessEq(nvotes', timeouts');
      assert atrans.open;
    }

    if ast.phase.Active? && (atrans.Start? || atrans.MaybeOpen?) {
      assert LatentPollFlow.InterpretPhase(st.1.nodes).Active?;
      assert active == active' by {
        reveal LatentPollFlow.MapActive();
      }
    }

    if trans.1.hasq.Some? {
      // TODO factor out this chunk
      var timeouts := Right.MapTimedOut(st.1.nodes);
      var timeouts' := Right.MapTimedOut(st'.1.nodes);
      var active := LatentPollFlow.MapActive(st.1.nodes);
      assert Quorum.Majority(Partition.Count(honest), Partition.Count(timeouts)) && Quorum.Majority(Partition.Count(honest), Partition.Count(active)) by {
        assert NodeInvar(st', st'.1.nodes[trans.1.dest].v) by {
          reveal NodesInvar();
        }

        var reps' := Shared.ViewCertPartition(st'.1.nodes[trans.1.dest].v.code.cert);
        assert Quorum.Supermajority(|reps'|, Partition.Count(reps'));
        
        var rh' := Partition.And(reps', honest);
        Partition.SubAllN(reps');
        Partition.SubAllN(honest);
        Partition.Multiply(reps', honest, Partition.AllN(|reps'|));
        assert Quorum.Majority(Partition.Count(honest), Partition.Count(rh'));

        assert Partition.Sub(rh', timeouts) && Partition.Sub(rh', active) by {
          assert NodeReportsInvar(st);

          forall i: nat | i < |rh'| && rh'[i]
            ensures timeouts[i]
            ensures active[i]
          {
            reveal Partition.And();
            assert reps'[i];
            assert honest[i];

            reveal LatentPollFlow.MapTimedOut();
            reveal LatentPollFlow.MapActive();
            reveal Shared.ViewCertPartition();

            assert NodeReportInvar(st, st.1.nodes[trans.1.dest].v, i) by {
              reveal NodeReportsInvar();
            }
          }

          reveal Partition.SubOver();
        }
        Partition.LessEq(rh', timeouts);
        Partition.LessEq(rh', active);
      }
      InterpretOpenRankedSome(st.1.nodes);
      assert ast.open.Some?;
      assert !ast.phase.Blocked?;

      if trans.1.hasq.v.AuthEntry? {
        if LatentPollFlow.Honest(st.1, trans.1.dest) {
          assert Shared.CheckViewCertNoProofs(st'.1.nodes[trans.1.dest].v.code.cert);
          assert st'.1.nodes[trans.1.dest].v.code.cert.val.Some?;
          assert NodeInvar(st', st'.1.nodes[trans.1.dest].v) by { reveal NodesInvar(); }
          assert Fixed(st.0.decision);
          assert ast.reg.Some?;
        }
      }

      if !atrans.entry.AuthEntry? {
        assert !trans.1.hasq.v.AuthEntry?;
        if st'.1.nodes[trans.1.dest].v.code.cert.val.Some? {
          var cert' := st'.1.nodes[trans.1.dest].v.code.cert;

          // assert NodeReportInvar(st, st.1.nodes[trans.1.dest].v, trans.

          assert NodeInvar(st', st'.1.nodes[trans.1.dest].v) by {
            reveal NodesInvar();
          }

          reveal ExistsReportEntryInCert();

          var src: nat :| 
            && src < |cert'.reports|
            && cert'.reports[src].Some?
            && cert'.reports[src].v.ReportEntry?;

          // assert trans.1.meta.Some?;

          // assert Shared.AuthSlotVal(Shared.LatestClaim(st'.1.nodes[trans.1.dest].v.code.cert)).None?;
          Shared.LatestClaimEntry(st'.1.nodes[trans.1.dest].v.code.cert.reports, src);

          assert false;
          
        }
        assert !st'.1.nodes[trans.1.dest].v.code.cert.val.Some?;
        assert !st.1.nodes[trans.1.dest].v.code.cert.val.Some?;

        var nvotes := Right.MapNotEntryVote(st.1.nodes);
        var nvotes' := Right.MapNotEntryVote(st'.1.nodes);
        assert ast.status.NullOk? == LatentPollFlow.InterpretNullOk(st.1.nodes);

        var reps' := Shared.ViewCertPartition(st'.1.nodes[trans.1.dest].v.code.cert);
        var reports' := st'.1.nodes[trans.1.dest].v.code.cert.reports;
        forall i: nat | i < |reports'| && reports'[i].Some?
          ensures !reports'[i].v.ReportEntry?
        {
          assert NodeInvar(st', st'.1.nodes[trans.1.dest].v) by {
            reveal NodesInvar();
          }

          reveal NodeNullReportsInvar();
          assert NodeNullReportInvar(st'.1.nodes[trans.1.dest].v, i);
        }

        assert NodeInvar(st', st'.1.nodes[trans.1.dest].v) by {
          reveal NodesInvar();
        }

        var rh' := Partition.And(reps', honest);
        Partition.SubAllN(reps');
        Partition.SubAllN(honest);
        Partition.Multiply(reps', honest, Partition.AllN(|reps'|));
        assert Quorum.Majority(Partition.Count(honest), Partition.Count(rh'));

        assert Partition.Sub(rh', nvotes) by {
          forall i: nat | i < |rh'| && rh'[i]
            ensures nvotes[i]
          {
            assert reps'[i] && honest[i] by { reveal Partition.And(); }
            reveal Right.MapNotEntryVote();
            reveal Shared.ViewCertPartition();
            assert NodeReportInvar(st, st.1.nodes[trans.1.dest].v, i) by { reveal NodeReportsInvar(); }
            assert nvotes[i];
          }
          reveal Partition.SubOver();
        }
        Partition.LessEq(rh', nvotes);

        assert LatentPollFlow.InterpretNullOk(st.1.nodes);
      }
    }

    if ((atrans.Start? && atrans.fixed) || (atrans.MaybeOpen? && (atrans.nullok || atrans.allx))) && ast.phase.Blocked? {
      if atrans.phase.Blocked? {
        var active' := LatentPollFlow.MapActive(st'.1.nodes);
        if atrans.Start? {
          var fixed' := Right.MapFixed(st'.0.decision.v, st'.1.nodes);
          Partition.LessEq(fixed', active');
        } else {
          var nvotes' := Right.MapNotEntryVote(st'.1.nodes);
          assert Partition.Sub(nvotes', active') by {
            reveal Right.MapNotEntryVote();
            reveal LatentPollFlow.MapActive();
            reveal Partition.SubOver();
          }
          Partition.LessEq(nvotes', active');

          var timeouts' := Right.MapTimedOut(st'.1.nodes);
          assert honest'[trans.1.dest];
          Partition.Count1(honest');
          assert Partition.Sub(timeouts', active') by {
            reveal Right.MapTimedOut();
            reveal LatentPollFlow.MapActive();
            reveal Partition.SubOver();
          }
          Partition.LessEq(timeouts', active');
          assert Quorum.Majority(Partition.Count(honest'), Partition.Count(active'));

        }
        assert Quorum.Majority(Partition.Count(honest'), Partition.Count(active'));
        assert false;
      }
      assert !atrans.phase.Blocked?;
    }

    assert (atrans.Done? ==> ast.open.Some?);
    assert (atrans.Done? && !atrans.entry.AuthEntry? ==> ast.status.NullOk?);
    assert (atrans.Done? && atrans.entry.AuthEntry? ==> ast.reg.Some?);
    assert (atrans.Start? && (atrans.fixed || atrans.nullok) && ast.phase.Blocked? ==> !atrans.phase.Blocked?);
    assert (atrans.Start? && (atrans.fixed || atrans.nullok) ==> !LatentQuorum.Next(ast, atrans).phase.Blocked?);

    if (atrans.Start? || atrans.MaybeOpen?) && atrans.open {
      assert Partition.Sub(LatentPollFlow.MapTimedOut(st'.1.nodes), LatentPollFlow.MapActive(st'.1.nodes)) by {
        reveal LatentPollFlow.MapTimedOut();
        reveal LatentPollFlow.MapActive();
        reveal Partition.SubOver();
      }
      Partition.LessEq(LatentPollFlow.MapTimedOut(st'.1.nodes), LatentPollFlow.MapActive(st'.1.nodes));
    }

    if atrans.Done? {
      assert trans.1.hasq.Some?;
      reveal InterpretNodes();
      assert LatentQuorum.Honest(ast, trans.1.dest);
    }


    InterpretOpenRankedSome(st.1.nodes);
    InterpretOpenRankedSome(st'.1.nodes);
  }

  lemma SoundnessInvarMessage<Value(!new)>(st: Concrete.State, trans: Concrete.Transition)
    requires Invar(st)
    requires Concrete.New(st.0.delay, st.0.duration0).invar(st, trans)
    requires RightInterpretState(Concrete.New(st.0.delay, st.0.duration0).next(st, trans)) == LatentQuorum.New(st.0.delay).next(RightInterpretState(st), RightInterpretTransition(trans))
    requires trans.1.Message?
    ensures LatentQuorum.Invar(RightInterpretState(st), RightInterpretTransition(trans))
  {
    SoundnessNext(st, trans);

    var goal := LatentQuorum.Invar(RightInterpretState(st), RightInterpretTransition(trans));

    var cspec := Concrete.New(st.0.delay, st.0.duration0);
    var st' := cspec.next(st, trans);

    var ast := RightInterpretState(st);
    var atrans := RightInterpretTransition(trans);

    SoundnessInvarMessagePartial(st, trans);

    if atrans.Done? {
      assert trans.1.hasq.Some?;
      reveal InterpretNodes();
      assert LatentQuorum.Honest(ast, trans.1.dest);

      var meta := if trans.1.Message? && LatentPollFlow.Honest(st.1, trans.1.dest) then Impl.NodeInfo(st.1.nodes[trans.1.dest].v.code, API.Message(trans.1.src, Impl.Message(trans.1.slot), ())) else Option.None;
      var newset3 := trans.1.Message? && meta.Some? && meta.v.Receive? && meta.v.cert.Some?;
      assert trans.1.allq == (newset3 && LatentPollFlow.AllCertsReceived(st'.1));

      var ast' := RightInterpretState(st');

      assert newset3 == ast.nodes[atrans.id].v.entry.None? by {
        reveal InterpretNodes();
      }

      SoundnessAllHonestComplete(st');
      assert LatentQuorum.AllHonestComplete(ast') == LatentPollFlow.AllCertsReceived(st'.1) by {
      }

      assert atrans.allq == (ast.nodes[atrans.id].v.entry.None? && LatentQuorum.AllHonestComplete(ast'));
    }

    var ast' := RightInterpretState(st');
    assert ast' == LatentQuorum.Next(ast, atrans);

    assert LatentQuorum.Invar(RightInterpretState(st), RightInterpretTransition(trans));

    assert goal;
  }

  function {:opaque} PartitionAtMost(xs: seq<Option.T<nat>>, elem: nat) : (part: Partition.T)
    ensures |xs| == |part|
  {
    seq(|xs|, (i: nat) requires i < |xs| => xs[i].Some? && xs[i].v <= elem)
  }

  function EarlySenders(nodes: seq<Option.T<Right.Node>>, sendt: nat) : Partition.T {
    PartitionAtMost(LatentPollFlow.MapSendTimes(nodes), sendt)
  }

  lemma RankPartitionCount(xs: seq<Option.T<nat>>, k: nat)
    requires Rank(xs, k).Some?
    ensures Partition.Count(PartitionAtMost(xs, Rank(xs, k).v)) > k
    decreases k
  {
    var elem := Rank(xs, k).v;
    var part := PartitionAtMost(xs, elem);
    assert Option.Some(elem) in xs;
    var i: nat :| i < |xs| && xs[i] == Option.Some(elem);

    if k == 0 {
      reveal PartitionAtMost();
      assert part[i];
      Partition.Count1(part);
      assert Partition.Count(part) > 0;
    } else {
      reveal Rank();
      var idx := MinIndex(xs);
      var elem0 := xs[idx].v;
      var del := FirstIndex(xs, elem0);
      assert del < |xs| by { reveal PrefixNot(); }
      var xs' := xs[del := Option.None];
      RankPartitionCount(xs', k-1);
      var part' := PartitionAtMost(xs', Rank(xs', k-1).v);
      
      assert !part'[del] by { reveal PartitionAtMost(); }
      assert part[del] by {
        reveal PartitionAtMost();
        assert elem0 <= elem by { reveal Infimum(); }
      }
      assert part == part'[del := true] by { reveal PartitionAtMost(); }
      Partition.Set(part', del);
    }
      
  }

  lemma EarlySendersMajority(nodes: seq<Option.T<Right.Node>>)
    requires RankedOpen(nodes).Some?
    ensures Quorum.Majority(Partition.Count(Shared.MapSome(nodes)), Partition.Count(EarlySenders(nodes, RankedOpen(nodes).v)))
  {
    var honest := Shared.MapSome(nodes);
    var sendts := LatentPollFlow.MapSendTimes(nodes);
    var smajority := Quorum.SmallestMajority(Partition.Count(honest)) - 1;
    assert Rank(sendts, smajority).Some?;

    assert Quorum.Majority(Partition.Count(honest), 1 + smajority);

    var early := EarlySenders(nodes, Rank(sendts, smajority).v);
    RankPartitionCount(sendts, smajority);
    assert Partition.Count(PartitionAtMost(sendts, Rank(sendts, smajority).v)) > smajority;
    assert Quorum.Majority(Partition.Count(honest), Partition.Count(early));
  }

  lemma SoundnessInvar<Value(!new)>(st: Concrete.State, trans: Concrete.Transition)
    requires Invar(st)
    requires Concrete.New(st.0.delay, st.0.duration0).invar(st, trans)
    requires RightInterpretState(Concrete.New(st.0.delay, st.0.duration0).next(st, trans)) == LatentQuorum.New(st.0.delay).next(RightInterpretState(st), RightInterpretTransition(trans))
    ensures LatentQuorum.New(st.0.delay).invar(RightInterpretState(st), RightInterpretTransition(trans))
  {
    SoundnessNext(st, trans);

    var goal := LatentQuorum.Invar(RightInterpretState(st), RightInterpretTransition(trans));

    var cspec := Concrete.New(st.0.delay, st.0.duration0);
    var st' := cspec.next(st, trans);

    var ast := RightInterpretState(st);
    var atrans := RightInterpretTransition(trans);

    var honest := Shared.MapSome(st.1.nodes);
    var honest' := Shared.MapSome(st'.1.nodes);
    assert honest == honest';

    var active := LatentPollFlow.MapActive(st.1.nodes);
    var active' := LatentPollFlow.MapActive(st'.1.nodes);

    if ast.phase.Active? && atrans.Start? {
      assert LatentPollFlow.InterpretPhase(st.1.nodes).Active?;
      assert active == active' by {
        reveal LatentPollFlow.MapActive();
      }
    }

    if trans.1.Claim? {
      SoundnessInvarClaim(st, trans);
    }

    if trans.1.Message? {
      SoundnessInvarMessage(st, trans);
    }

    if trans.1.Timeout? {
      var timeouts := LatentPollFlow.MapTimedOut(st.1.nodes);
      var timeouts' := LatentPollFlow.MapTimedOut(st'.1.nodes);
      if atrans.Set? {
        assert trans.1.openq;
        assert trans.1.openq == InterpretOpen(st'.1.nodes);
        assert Quorum.Majority(Partition.Count(honest'), Partition.Count(timeouts'));
        assert Partition.Sub(timeouts', active') by {
          reveal LatentPollFlow.MapTimedOut();
          reveal LatentPollFlow.MapActive();
          reveal Partition.SubOver();
        }
        Partition.LessEq(timeouts', active');
        assert Quorum.Majority(Partition.Count(honest'), Partition.Count(active'));
        assert active == active' by { reveal LatentPollFlow.MapActive(); }
        assert !ast.phase.Blocked?;
      }

      assert LatentQuorum.Invar(RightInterpretState(st), RightInterpretTransition(trans));
      assert goal;
    }

    InterpretOpenRankedSome(st.1.nodes);
    InterpretOpenRankedSome(st'.1.nodes);

    if trans.1.Noop? {
      assert goal;
    } else if trans.1.Stabilize? {
      assert goal;
    } else if trans.1.Tick? {
      if ast.stable && ast.open.Some? && !ast.open.v.0 && ast.open.v.1 + ast.delay < ast.time {
        assert st.1.stable;
        assert LatentPollFlow.InterpretOpen(st.1.nodes);
        assert RankedOpen(st.1.nodes).Some?;
        assert RankedOpen(st.1.nodes).v + st.0.delay < st.1.time;

        forall i: nat | i < |st.1.nodes| && st.1.nodes[i].Some?
          ensures st.1.nodes[i].v.code.phase.Late?
        {
          var early := EarlySenders(st.1.nodes, RankedOpen(st.1.nodes).v);
          EarlySendersMajority(st.1.nodes);
          assert Quorum.Majority(Partition.Count(honest), Partition.Count(early));
          assert Quorum.Supermajority(|honest|, Partition.Count(honest));
          
          var cert := st.1.nodes[i].v.code.cert;
          var part := Shared.ViewCertPartition(cert);
          assert |part| == |honest| by {
            reveal Shared.ViewCertPartition();
            reveal NodesInvar();
            assert NodeInvar(st, st.1.nodes[i].v);
          }

          if !Shared.CheckViewCertNoProofs(cert) {
            assert Partition.Sub(early, part) by {
              reveal PartitionAtMost();
              reveal LatentPollFlow.MapSendTimes();
              reveal Partition.SubOver();
              reveal Shared.ViewCertPartition();
              forall j: nat | j < |early|
                ensures early[j] ==> part[j]
              {
                if early[j] {
                  assert st.1.nodes[j].v.sendt + st.0.delay < st.1.time;
                  assert LatentPollFlow.TimelyPending(st.0.delay, st.1, j, i);
                  assert LatentPollFlow.AllTimelyPendingComplete(st.0.delay, st.1);
                  reveal LatentPollFlow.AllTimelyPendingComplete();
                  assert !LatentPollFlow.VacuousMismatch(st.1.nodes[j].v, st.1.nodes[i].v) by {
                    reveal NodeVacuousMatchInvar();
                  }
                  assert cert.reports[j].Some?;
                  assert part[j];
                }
              }
            }
            Partition.LessEq(early, part);
            assert Quorum.Superminority(|part|, Partition.Count(part));
          }

          assert Shared.CheckMinorViewCertNoProofs(cert);
          assert NodeLateInvar(st.1.nodes[i].v) by {
            reveal NodesLateInvar();
          }
        }

        assert LatentPollFlow.AllNodesLate(st.1.nodes) by {
          reveal LatentPollFlow.MapTimedOut();
        }
      }

      if ast.stable && ast.open.Some? && ast.open.v.1 + ast.delay < ast.time {
        assert ast.open.v.0;
        forall dest: nat | LatentQuorum.Honest(ast, dest)
          ensures ast.nodes[dest].v.entry.Some?
        {
          reveal LatentPollFlow.AllTimelyPendingComplete();
          reveal InterpretNodes();
          assert LatentPollFlow.AllNodesLate(st.1.nodes);
          var timeouts := LatentPollFlow.MapTimedOut(st.1.nodes);
          assert honest == timeouts;
          var cert := st.1.nodes[dest].v.code.cert;
          var part := Shared.ViewCertPartition(cert);

          assert NodeInvar(st, st.1.nodes[dest].v) by {
            reveal NodesInvar();
          }

          if !Shared.CheckViewCertNoProofs(cert) {
            assert Partition.Sub(honest, part) by {
              reveal LatentPollFlow.MapTimedOut();
              reveal Shared.ViewCertPartition();
              forall i: nat | i < |timeouts| && timeouts[i]
                ensures part[i]
              {
                assert NodeInvar(st, st.1.nodes[i].v) by {
                  reveal NodesInvar();
                }

                var sendts := FillOpenTimes(st.1.nodes);
                var idx := Seq.FindMax(sendts);
                Seq.FindMaxAt(sendts, i);
                assert sendts[i] <= ast.open.v.1;

                assert st.1.nodes[i].v.sendt <= ast.open.v.1 by {
                  reveal FillOpenTimes();
                }

                assert LatentPollFlow.TimelyPending(st.0.delay, st.1, i, dest);
                assert !LatentPollFlow.VacuousMismatch(st.1.nodes[i].v, st.1.nodes[dest].v) by {
                  reveal NodeVacuousMatchInvar();
                }
              }
              reveal Partition.SubOver();
            }
            Partition.LessEq(honest, part);
            assert Shared.CheckViewCertNoProofs(cert);
          }

          assert Shared.CheckViewCertNoProofs(cert);
        }
        reveal LatentQuorum.AllHonestComplete();
      }

      assert LatentQuorum.Invar(RightInterpretState(st), RightInterpretTransition(trans));
      assert goal;
    } else if trans.1.Timeout? {
      assert goal;
    } else if trans.1.Start? {
      assert LatentPollFlow.MapTimedOut(st'.1.nodes) == LatentPollFlow.MapTimedOut(st.1.nodes) by {
        reveal LatentPollFlow.MapTimedOut();
      }
      assert Partition.Sub(LatentPollFlow.MapTimedOut(st'.1.nodes), LatentPollFlow.MapActive(st'.1.nodes)) by {
        reveal LatentPollFlow.MapTimedOut();
        reveal LatentPollFlow.MapActive();
        reveal Partition.SubOver();
      }
      Partition.LessEq(LatentPollFlow.MapTimedOut(st'.1.nodes), LatentPollFlow.MapActive(st'.1.nodes));
      assert LatentQuorum.Invar(RightInterpretState(st), RightInterpretTransition(trans));
      assert goal;
    } else if trans.1.Claim? {
      assert goal;
    } else if trans.1.Message? {
      assert goal;
    } else {
      assert goal;
    }
  }

  lemma SoundnessLocalClaim<Value(!new)>(st: Concrete.State, trans: Concrete.Transition)
    requires Invar(st)
    requires Concrete.New(st.0.delay, st.0.duration0).invar(st, trans)
    requires trans.1.Claim?
    ensures RightInterpretState(Concrete.New(st.0.delay, st.0.duration0).next(st, trans)) == LatentQuorum.New(st.0.delay).next(RightInterpretState(st), RightInterpretTransition(trans))
  {
    SoundnessNext(st, trans);

    var cspec := Concrete.New(st.0.delay, st.0.duration0);
    var aspec := LatentQuorum.New(st.0.delay);

    var st' := cspec.next(st, trans);
    var ast := RightInterpretState(st);
    var ast' := RightInterpretState(st');
    var atrans := RightInterpretTransition(trans);

    var honest := Shared.MapSome(st.1.nodes);
    var honest' := Shared.MapSome(st'.1.nodes);
    assert honest == honest';

    var timeouts := LatentPollFlow.MapTimedOut(st.1.nodes);
    var timeouts' := LatentPollFlow.MapTimedOut(st'.1.nodes);
    var sendts := LatentPollFlow.MapSendTimes(st.1.nodes);
    var sendts' := LatentPollFlow.MapSendTimes(st'.1.nodes);
    var osendts := FillOpenTimes(st.1.nodes);
    var osendts' := FillOpenTimes(st'.1.nodes);
    if !trans.1.Timeout? {
      assert timeouts == timeouts' by {
        reveal LatentPollFlow.MapTimedOut();
      }
      assert sendts == sendts' by {
        reveal LatentPollFlow.MapSendTimes();
      }
      assert osendts == osendts' by {
        reveal FillOpenTimes();
      }
      InterpretOpenRankedSome(st.1.nodes);
      InterpretOpenRankedSome(st'.1.nodes);
      assert ast'.open == aspec.next(ast, atrans).open;
    }

      assert trans.0.Done?;
      assert Fixed(st'.0.decision);

      var nvotes := Right.MapNotEntryVote(st.1.nodes);
      var nvotes' := Right.MapNotEntryVote(st'.1.nodes);
      var fixed := Right.MapFixed(st.0.decision.v, st.1.nodes);
      var fixed' := Right.MapFixed(st'.0.decision.v, st'.1.nodes);

      assert Partition.Sub(nvotes, honest) by {
        reveal Partition.SubOver();
        reveal LatentPollFlow.MapNotEntryVote();
      }
      assert Partition.Sub(nvotes', honest') by {
        reveal Partition.SubOver();
        reveal LatentPollFlow.MapNotEntryVote();
      }
      Partition.Negate(nvotes, honest);
      Partition.Negate(nvotes', honest');

      assert Partition.Sub(fixed, Partition.Compl(nvotes, honest)) by {
        reveal Partition.SubOver();
        reveal Partition.Compl();
        reveal LatentPollFlow.MapNotEntryVote();
        reveal LatentPollFlow.MapFixed();
      }
      assert Partition.Sub(fixed', Partition.Compl(nvotes', honest')) by {
        reveal Partition.SubOver();
        reveal Partition.Compl();
        reveal LatentPollFlow.MapNotEntryVote();
        reveal LatentPollFlow.MapFixed();
      }
      Partition.LessEq(fixed, Partition.Compl(nvotes, honest));
      Partition.LessEq(fixed', Partition.Compl(nvotes', honest'));

      assert Partition.Sub(nvotes, nvotes') by {
        reveal Partition.SubOver();
        reveal Right.MapNotEntryVote();
      }
      Partition.LessEq(nvotes, nvotes');

      var lhonest := Shared.MapSome(st'.0.nodes);

      var rhonest := Shared.MapSome(st'.1.nodes);
      var rfixed := Right.MapFixed(trans.1.val, st'.1.nodes);

      assert Concrete.HonestMatch(st);

      assert lhonest == rhonest by { reveal Concrete.HonestMatch(); }

      assert st'.0.decision.v == trans.1.val;

      assert rfixed == Right.MapFixed(st'.0.decision.v, st'.1.nodes);

      if Fixed(st.0.decision) {

        assert Fixed(st'.0.decision);

        if ast.status.Fixed? {
          reveal Partition.SubOver();
          reveal Right.MapFixed();
          Partition.LessEq(Right.MapFixed(st.0.decision.v, st.1.nodes), Right.MapFixed(st'.0.decision.v, st'.1.nodes));
          assert ast'.status.Fixed? == aspec.next(ast, atrans).status.Fixed?;
          assert ast'.status == aspec.next(ast, atrans).status;
        } else if !trans.1.fixed {
          var newset := (trans.1.Claim? || trans.1.Timeout?) && LatentPollFlow.Honest(st.1, trans.1.dest) && st.1.nodes[trans.1.dest].v.code.claim.AuthNull? && !st.1.nodes[trans.1.dest].v.code.phase.Late?;
          assert !newset || !Concrete.InterpretFixed(trans.1.val, st'.1.nodes);
          if !newset {
            assert nvotes == nvotes' by {
              reveal Right.MapNotEntryVote();
            }
            assert fixed == fixed' by {
              reveal Right.MapFixed();
            }
            assert ast'.status == aspec.next(ast, atrans).status;
          } else {
            assert ast'.status.Fixed? == aspec.next(ast, atrans).status.Fixed?;
            assert nvotes == nvotes' by {
              reveal Right.MapNotEntryVote();
            }
            assert ast'.status == ast.status;
            assert ast'.status == aspec.next(ast, atrans).status;
          }
          assert ast'.status == aspec.next(ast, atrans).status;
        } else {
          assert trans.1.fixed;
          assert atrans.fixed;
          assert ast'.status.Fixed?;
          reveal Right.MapActive();
          reveal Right.MapFixed();

          var active := Right.MapActive(st'.1.nodes);
          var fixed := Right.MapFixed(st'.0.decision.v, st'.1.nodes);

          assert ast.status.Default?;
          assert aspec.next(ast, atrans).status.Fixed?;
          assert ast'.status == aspec.next(ast, atrans).status;
        }

        assert ast'.status.Fixed? == aspec.next(ast, atrans).status.Fixed?;
        assert ast'.status == aspec.next(ast, atrans).status;
      } else {
        assert false;
      }

      var active := LatentPollFlow.MapActive(st.1.nodes);
      var active' := LatentPollFlow.MapActive(st'.1.nodes);
      assert Partition.Sub(active, active') by {
        reveal Partition.SubOver();
        reveal LatentPollFlow.MapActive();
      }
      Partition.LessEq(active, active');

      assert active == active' by {
        reveal LatentPollFlow.MapActive();
      }
      assert ast'.phase == ast.phase;
      assert ast'.phase == aspec.next(ast, atrans).phase;

      if ast.alldormant {
        reveal AllDormant();
        assert ast'.alldormant;
      } else {
        reveal AllDormant();
        var id: nat :| id < |st.1.nodes| && st.1.nodes[id].Some? && !st.1.nodes[id].v.code.phase.Dormant?;
        assert !st'.1.nodes[id].v.code.phase.Dormant?;
        assert !ast'.alldormant;
      }

      forall i: nat | i < |st.1.nodes|
        ensures ast'.nodes[i] == ast.nodes[i]
      {
        reveal InterpretNodes();
        if st.1.nodes[i].Some? {
          var node := st.1.nodes[i].v;
          var node' := st'.1.nodes[i].v;

          assert NodeReportsSome(node.code.cert.reports) == NodeReportsSome(node'.code.cert.reports) by {
            reveal NodeReportsSome();
          }
        }
      }

      assert ast' == aspec.next(ast, atrans);
  }

  lemma RankLowerBound(elems: seq<Option.T<nat>>, i: nat, k: nat)
    requires i < |elems|
    requires elems[i].Some?
    requires k+1 == Partition.Count(Shared.MapSome(elems))
    requires Rank(elems, k).Some?
    ensures Rank(elems, k).v >= elems[i].v
    decreases k
  {
    reveal Rank();
    assert Shared.MapSome(elems)[i];
    var idx := MinIndex(elems);
    assert idx < |elems|;
    if k == 0 {
      if idx != i {
        assert elems[idx].Some?;
        Partition.Count1(Shared.MapSome(elems));
        assert Partition.Count(Shared.MapSome(elems)) > 0;
        Partition.Set(Shared.MapSome(elems), i);
        Partition.Count1(Shared.MapSome(elems)[i := false]);
        assert Shared.MapSome(elems)[i := false][idx];
        assert Partition.Count(Shared.MapSome(elems)[i := false]) > 0;
        assert Partition.Count(Shared.MapSome(elems)) > 1;
        assert false;
      }
      assert idx == i;
      assert Rank(elems, k).v == elems[i].v;
      assert Rank(elems, k).v >= elems[i].v;
    } else {
      var elem := elems[idx].v;
      var del := FirstIndex(elems, elem);
      assert del < |elems| by { reveal PrefixNot(); }
      assert Rank(elems, k) == Rank(elems[del := Option.None], k-1);
      if i == del {
        assert elems[del] == elems[idx];
        assert Rank(elems, k) in elems[del := Option.None];
        var j: nat :| j < |elems| && elems[del := Option.None][j] == Rank(elems, k);
        assert elems[j] == Rank(elems, k);
        assert elems[del].v <= elems[j].v by { reveal Infimum(); }
        assert Rank(elems, k).v >= elems[i].v;
      } else {
        Partition.Set(Shared.MapSome(elems), del);
        assert Partition.Count(Shared.MapSome(elems)) == k+1;
        assert Partition.Count(Shared.MapSome(elems)[del := false]) == k;
        assert Shared.MapSome(elems[del := Option.None]) == (Shared.MapSome(elems)[del := false]);
        RankLowerBound(elems[del := Option.None], i, k-1);
        assert Rank(elems, k).v >= elems[i].v;
      }
    }
  }


  lemma RankExact(elems: seq<Option.T<nat>>, i: nat, v: nat, k: nat)
    requires i < |elems|
    requires elems[i] == Option.Some(v)
    requires k+1 == Partition.Count(Shared.MapSome(elems))
    requires SeqOptionBoundedAbove(elems, v)
    ensures Rank(elems, k) == Option.Some(v)
  {
    RankSome(elems, k);
    RankLowerBound(elems, i, k);
    reveal Rank();
    var ok := Shared.MapSome(elems);
    Partition.Count1(ok);
    if k == 0 {
      reveal SeqOptionBoundedAbove();
      assert Rank(elems, k) == Option.Some(v);
    } else {
      reveal SeqOptionBoundedAbove();
      assert Rank(elems, k) == Option.Some(v);
    }
  }

  lemma RankSome(elems: seq<Option.T<nat>>, k: nat)
    requires k < Partition.Count(Shared.MapSome(elems))
    ensures Rank(elems, k).Some?
    decreases k
  {
    reveal Rank();
    reveal AllNone();
    var ok := Shared.MapSome(elems);
    Partition.Count1(ok);
    if k == 0 {
      assert Rank(elems, k).Some?;
    } else {
      var idx := MinIndex(elems);
      var elem := elems[idx].v;
      var del := FirstIndex(elems, elem);
      assert del < |elems| by { reveal PrefixNot(); }
      var elems' := elems[del := Option.None];
      Partition.Set(Shared.MapSome(elems), del);
      assert Shared.MapSome(elems)[del];
      assert Shared.MapSome(elems)[del := false] == Shared.MapSome(elems');
      assert k-1 < Partition.Count(Shared.MapSome(elems'));
      RankSome(elems', k-1);
      assert Rank(elems, k).Some?;
    }
      
  }

  lemma RankUpdate(elems: seq<Option.T<nat>>, i: nat, v: nat, k: nat)
    requires i < |elems|
    requires elems[i].None?
    requires Rank(elems, k).Some?
    requires SeqOptionBoundedAbove(elems, v)
    requires k < |elems|
    ensures var elems' := elems[i := Option.Some(v)]; Rank(elems, k) == Rank(elems', k)
    decreases k
  {
    var elems' := elems[i := Option.Some(v)];
    reveal Rank();

    var idx := MinIndex(elems);
    var idx' := MinIndex(elems');

    assert elems'[idx] == elems[idx];
    assert elems'[idx].Some?;

    assert idx < |elems|;
    assert idx' < |elems'| by { reveal AllNone(); }

    assert elems[idx] == elems'[idx'] by {
      reveal Infimum();
      reveal SeqOptionBoundedAbove();
    }      

    if k == 0 {
      if idx == idx' {
        assert Rank(elems, k) == Rank(elems', k);
      } else {
        assert Rank(elems, k) == Rank(elems', k);
      }
    } else {
      var elem := elems[idx].v;

      var del := FirstIndex(elems, elem);
      var del' := FirstIndex(elems', elem);

      assert del < |elems| by { reveal PrefixNot(); }
      assert del' < |elems'| by { reveal PrefixNot(); }

      var elemsx := elems[del := Option.None];
      var elemsx' := elems'[del' := Option.None];

      assert Rank(elems, k) == Rank(elemsx, k-1);
      assert Rank(elems', k) == Rank(elemsx', k-1);

      if del == del' {
        assert elemsx' == elemsx[i := Option.Some(v)];
        reveal SeqOptionBoundedAbove();
        RankUpdate(elemsx, i, v, k-1);
        assert Rank(elems, k) == Rank(elems', k);
      } else {
        assert elems[del] == elems'[del];
        assert del' < del by {
          if del < del' {
            reveal PrefixNot();
            assert elems'[del'] == Option.Some(elem);
            assert elems'[del] == Option.Some(elem);
            assert PrefixNot(elems', elem, del');
            assert false;
          }
        }
        assert del' == i by {
          reveal PrefixNot();
        }
        var v' := elems'[del].v; // note: can prove stronger cond that v' == v
        assert elemsx' == elemsx[del := Option.Some(v')];
        reveal SeqOptionBoundedAbove();
        RankUpdate(elemsx, del, v', k-1);
        assert Rank(elems, k) == Rank(elems', k);
      }
    }
  }

  lemma SoundnessLocalTimeout<Value(!new)>(st: Concrete.State, trans: Concrete.Transition)
    requires Invar(st)
    requires Concrete.New(st.0.delay, st.0.duration0).invar(st, trans)
    requires trans.1.Timeout?
    ensures RightInterpretState(Concrete.New(st.0.delay, st.0.duration0).next(st, trans)) == LatentQuorum.New(st.0.delay).next(RightInterpretState(st), RightInterpretTransition(trans))
  {
    SoundnessNext(st, trans);

    var cspec := Concrete.New(st.0.delay, st.0.duration0);
    var aspec := LatentQuorum.New(st.0.delay);

    var st' := cspec.next(st, trans);
    var ast := RightInterpretState(st);
    var ast' := RightInterpretState(st');
    var atrans := RightInterpretTransition(trans);

    var honest := Shared.MapSome(st.1.nodes);
    var honest' := Shared.MapSome(st'.1.nodes);
    assert honest == honest';

    var timeouts := LatentPollFlow.MapTimedOut(st.1.nodes);
    var timeouts' := LatentPollFlow.MapTimedOut(st'.1.nodes);

    if Fixed(st.0.decision) {
      assert Right.MapFixed(st.0.decision.v, st.1.nodes) == Right.MapFixed(st'.0.decision.v, st'.1.nodes) by {
        reveal Right.MapFixed();
      }
    } else {
      assert ast'.status.Fixed? == ast.status.Fixed?;
    }

    var nvotes := Right.MapNotEntryVote(st.1.nodes);
    var nvotes' := Right.MapNotEntryVote(st'.1.nodes);

    assert Partition.Sub(nvotes, nvotes') by {
      reveal Partition.SubOver();
      reveal Right.MapNotEntryVote();
    }
    Partition.LessEq(nvotes, nvotes');


    assert Partition.Sub(nvotes, timeouts) by {
      reveal Partition.SubOver();
      reveal Right.MapNotEntryVote();
      reveal Right.MapTimedOut();
    }
    Partition.LessEq(nvotes, timeouts);
    assert Partition.Sub(nvotes', timeouts') by {
      reveal Partition.SubOver();
      reveal Right.MapNotEntryVote();
      reveal Right.MapTimedOut();
    }
    Partition.LessEq(nvotes', timeouts');

    assert Right.MapActive(st.1.nodes) == Right.MapActive(st'.1.nodes) by {
      reveal Right.MapActive();
    }

    forall i: nat | i < |st.1.nodes|
      ensures ast'.nodes[i] == ast.nodes[i]
    {
      reveal InterpretNodes();
      if st.1.nodes[i].Some? {
        var node := st.1.nodes[i].v;
        var node' := st'.1.nodes[i].v;

        assert NodeReportsSome(node.code.cert.reports) == NodeReportsSome(node'.code.cert.reports) by {
          reveal NodeReportsSome();
        }
      }
    }

    var active := LatentPollFlow.MapActive(st.1.nodes);
    var active' := LatentPollFlow.MapActive(st'.1.nodes);
    assert honest == honest';

    if atrans.Set? {
      assert trans.1.openq;
      assert trans.1.openq == InterpretOpen(st'.1.nodes);
      assert Quorum.Majority(Partition.Count(honest'), Partition.Count(timeouts'));
      assert Partition.Sub(timeouts', active') by {
        reveal LatentPollFlow.MapTimedOut();
        reveal LatentPollFlow.MapActive();
        reveal Partition.SubOver();
      }
      Partition.LessEq(timeouts', active');
      assert Quorum.Majority(Partition.Count(honest'), Partition.Count(active'));
      assert honest == honest';
      assert active == active' by { reveal LatentPollFlow.MapActive(); }
      assert !ast.phase.Blocked?;
    }

    if atrans.Start? {
      assert ast'.status == aspec.next(ast, atrans).status;
    } else if atrans.Set? {
      assert !ast.phase.Blocked?;
      if atrans.nullok {
        assert LatentPollFlow.InterpretNullOk(st'.1.nodes);
        assert ast'.status.NullOk?;

        if ast.status.Fixed? {
          assert Fixed(st.0.decision);

          var fixed := Right.MapFixed(st.0.decision.v, st.1.nodes);
          var fixed' := Right.MapFixed(st'.0.decision.v, st'.1.nodes);
          assert fixed == fixed' by  {
            reveal Right.MapFixed();
          }

          assert Partition.Sub(nvotes, honest) by {
            reveal Partition.SubOver();
            reveal LatentPollFlow.MapNotEntryVote();
          }
          assert Partition.Sub(nvotes', honest') by {
            reveal Partition.SubOver();
            reveal LatentPollFlow.MapNotEntryVote();
          }
          Partition.Negate(nvotes, honest);
          Partition.Negate(nvotes', honest');

          assert Partition.Sub(fixed', Partition.Compl(nvotes', honest')) by {
            reveal Partition.SubOver();
            reveal Partition.Compl();
            reveal LatentPollFlow.MapNotEntryVote();
            reveal LatentPollFlow.MapFixed();
          }
          Partition.LessEq(fixed', Partition.Compl(nvotes', honest'));

          assert false;
        }
        assert !ast.status.Fixed?;

        assert ast.status.NullOk? || ast.status.Default?;
        assert ast'.status == aspec.next(ast, atrans).status;
      } else {
        if st.0.decision.Provisional? || st.0.decision.Unanimous? {
          var fixed := Right.MapFixed(st.0.decision.v, st.1.nodes);
          var fixed' := Right.MapFixed(st'.0.decision.v, st'.1.nodes);
          assert fixed == fixed' by  {
            reveal Right.MapFixed();
          }
        }

        var newset := (trans.1.Claim? || trans.1.Timeout?) && LatentPollFlow.Honest(st.1, trans.1.dest) && st.1.nodes[trans.1.dest].v.code.claim.AuthNull? && !st.1.nodes[trans.1.dest].v.code.phase.Late?;

        if !newset {
          if LatentPollFlow.Honest(st.1, trans.1.dest) {
            assert NodeInvar(st, st.1.nodes[trans.1.dest].v) by {
              reveal NodesInvar();
            }
            assert !st.1.nodes[trans.1.dest].v.code.claim.AuthOld?;
          }
          assert nvotes == nvotes' by {
            reveal Right.MapNotEntryVote();
          }
        }

        assert ast'.status == aspec.next(ast, atrans).status;
      }
    } else {
      assert !trans.1.openq;
      assert !InterpretOpen(st'.1.nodes);
      if ast.status.Fixed? {
        assert ast'.status == ast.status;
      } else if ast.status.NullOk? {
        assert ast'.status == ast.status;
      } else {
        assert ast.status.Default?;
        assert !ast'.status.Fixed?;
        if ast'.status.NullOk? {
          assert Quorum.Majority(Partition.Count(honest'), Partition.Count(nvotes'));
          assert Quorum.Majority(Partition.Count(honest'), Partition.Count(timeouts'));
          assert InterpretOpen(st'.1.nodes);
          assert false;
        }
        assert !ast'.status.NullOk?;
        assert ast'.status == ast.status;
      }
      assert ast'.status == aspec.next(ast, atrans).status;
    }

    if ast.alldormant {
      reveal AllDormant();
      assert ast'.alldormant;
    } else {
      reveal AllDormant();
      var id: nat :| id < |st.1.nodes| && st.1.nodes[id].Some? && !st.1.nodes[id].v.code.phase.Dormant?;
      assert !st'.1.nodes[id].v.code.phase.Dormant?;
      assert !ast'.alldormant;
    }

    SoundnessLocalMessageTimeoutOpen(st, trans);

    assert ast'.stable == ast.stable;
    assert ast'.time == ast.time;
    assert ast'.reg == ast.reg;
    assert ast'.phase == ast.phase;
    assert ast'.status.Fixed? == ast.status.Fixed?;
    assert ast'.status == aspec.next(ast, atrans).status;
    assert ast'.open == aspec.next(ast, atrans).open;
    assert ast'.nodes == ast.nodes;

    assert ast' == aspec.next(ast, atrans);
  }

  lemma SoundnessLocalStart<Value(!new)>(st: Concrete.State, trans: Concrete.Transition)
    requires Invar(st)
    requires Concrete.New(st.0.delay, st.0.duration0).invar(st, trans)
    requires trans.1.Start?
    ensures RightInterpretState(Concrete.New(st.0.delay, st.0.duration0).next(st, trans)) == LatentQuorum.New(st.0.delay).next(RightInterpretState(st), RightInterpretTransition(trans))
  {
    SoundnessNext(st, trans);

    var cspec := Concrete.New(st.0.delay, st.0.duration0);
    var aspec := LatentQuorum.New(st.0.delay);

    var st' := cspec.next(st, trans);
    var ast := RightInterpretState(st);
    var ast' := RightInterpretState(st');
    var atrans := RightInterpretTransition(trans);

    var honest := Shared.MapSome(st.1.nodes);
    var honest' := Shared.MapSome(st'.1.nodes);
    assert honest == honest';

    var timeouts := LatentPollFlow.MapTimedOut(st.1.nodes);
    var timeouts' := LatentPollFlow.MapTimedOut(st'.1.nodes);
    var sendts := LatentPollFlow.MapSendTimes(st.1.nodes);
    var sendts' := LatentPollFlow.MapSendTimes(st'.1.nodes);
    var osendts := FillOpenTimes(st.1.nodes);
    var osendts' := FillOpenTimes(st'.1.nodes);
    if !trans.1.Timeout? {
      assert timeouts == timeouts' by {
        reveal LatentPollFlow.MapTimedOut();
      }
      assert sendts == sendts' by {
        reveal LatentPollFlow.MapSendTimes();
      }
      assert osendts == osendts' by {
        reveal FillOpenTimes();
      }
      InterpretOpenRankedSome(st.1.nodes);
      InterpretOpenRankedSome(st'.1.nodes);
      assert ast'.open == aspec.next(ast, atrans).open;
    }

    var active := LatentPollFlow.MapActive(st.1.nodes);
    var active' := LatentPollFlow.MapActive(st'.1.nodes);
    assert Partition.Sub(active, active') by {
      reveal Partition.SubOver();
      reveal LatentPollFlow.MapActive();
    }
    Partition.LessEq(active, active');

    if ast.phase.Active? {
      assert active == active' by {
        reveal LatentPollFlow.MapActive();
      }
    }

    assert ConcreteLatentPoll.InterpretPhase(trans.1.active) == Right.InterpretPhase(st'.1.nodes);

    assert Right.MapNotEntryVote(st.1.nodes) == Right.MapNotEntryVote(st'.1.nodes) by {
      reveal Right.MapNotEntryVote();
    }

    if Fixed(st.0.decision) {
      assert Right.MapFixed(st.0.decision.v, st.1.nodes) == Right.MapFixed(st'.0.decision.v, st'.1.nodes) by {
        reveal Right.MapFixed();
      }
    }

    if trans.0.Decide? && (trans.0.decision.Provisional? || trans.0.decision.Unanimous?) {
      assert ast'.stable == aspec.next(ast, atrans).stable;
      assert ast'.time == aspec.next(ast, atrans).time;
      assert ast'.reg == aspec.next(ast, atrans).reg;
      assert ast'.phase == aspec.next(ast, atrans).phase;
      if Fixed(st.0.decision) {
        assert ast'.status.Fixed? == aspec.next(ast, atrans).status.Fixed?;
      } else {
        if ast'.status.Fixed? {
          reveal Right.MapFixed();
          var fixed' := Right.MapFixed(st'.0.decision.v, st'.1.nodes);
          Partition.Count1(fixed');
          reveal RegisterAuthNull();
          assert false;
        }
        assert !ast'.status.Fixed?;
        assert !aspec.next(ast, atrans).status.Fixed?;
        assert ast'.status.Fixed? == aspec.next(ast, atrans).status.Fixed?;
      }

      reveal InterpretNodes();

      forall i: nat | Right.Honest(st.1, i)
        ensures InterpretNode(st'.0.decision, st'.1.nodes[i].v).entry == InterpretNode(st.0.decision, st.1.nodes[i].v).entry
      {
        var node := st.1.nodes[i].v;
        var node' := st'.1.nodes[i].v;
        var anode := InterpretNode(st.0.decision, node);
        var anode' := InterpretNode(st'.0.decision, node');
        if anode'.entry.Some? {
          var part' := Shared.ViewCertPartition(node'.code.cert);
          assert Quorum.Supermajority(|part'|, Partition.Count(part'));
          assert NodeInvar(st, node) by {
            reveal NodesInvar();
          }
          assert NodeInvar(st', node') by {
            reveal NodesInvar();
          }
          assert Quorum.Supermajority(|st'.1.nodes|, Partition.Count(honest'));

          var ph' := Partition.And(part', honest');
          Partition.SubAllN(part');
          Partition.SubAllN(honest');
          Partition.Multiply(part', honest', Partition.AllN(|part'|));
          Partition.AndSub(part', honest');
          Partition.Negate(ph', part');
          Partition.Negate(ph', honest');
          assert Quorum.Majority(Partition.Count(honest'), Partition.Count(ph'));

          assert |part'| == |honest'|;
          assert |part'| == |ph'|;
          assert |part'| == |ph'|;
          Partition.Count1(ph');
          var k: nat :| k < |ph'| && ph'[k];
          reveal Partition.And();
          reveal Shared.ViewCertPartition();
          assert Right.Honest(st'.1, k) && node'.code.cert.reports[k].Some?;
          assert Right.Honest(st.1, k) && node.code.cert.reports[k].Some?;
          assert anode.entry == anode'.entry;
        } else {
          assert anode.entry == anode'.entry;
        }
      }

      assert ast'.nodes == aspec.next(ast, atrans).nodes;

      assert ast' == aspec.next(ast, atrans);
    } else {

      assert ast'.stable == aspec.next(ast, atrans).stable;
      assert ast'.time == aspec.next(ast, atrans).time;
      assert ast'.reg == aspec.next(ast, atrans).reg;
      assert ast'.phase == aspec.next(ast, atrans).phase;
      assert ast'.status.Fixed? == aspec.next(ast, atrans).status.Fixed?;

      if ast.alldormant {
        reveal AllDormant();
        if trans.1.dest < |st'.1.nodes| && st'.1.nodes[trans.1.dest].Some? {
          assert !st'.1.nodes[trans.1.dest].v.code.phase.Dormant?;
          assert !ast'.alldormant;
        } else {
          assert ast.alldormant;
        }
      } else {
        reveal AllDormant();
        var id: nat :| id < |st.1.nodes| && st.1.nodes[id].Some? && !st.1.nodes[id].v.code.phase.Dormant?;
        assert !st'.1.nodes[id].v.code.phase.Dormant?;
        assert !ast'.alldormant;
      }

      reveal InterpretNodes();

      assert ast'.nodes == aspec.next(ast, atrans).nodes;

      assert ast' == aspec.next(ast, atrans);
    }
  }

  lemma SoundnessLocalMessageStatus<Value(!new)>(st: Concrete.State, trans: Concrete.Transition)
    requires Invar(st)
    requires Concrete.New(st.0.delay, st.0.duration0).invar(st, trans)
    requires trans.1.Message?
    requires PartialAbstractDoneInvar(RightInterpretState(st), RightInterpretTransition(trans))
    ensures RightInterpretState(Concrete.New(st.0.delay, st.0.duration0).next(st, trans)).status == LatentQuorum.New(st.0.delay).next(RightInterpretState(st), RightInterpretTransition(trans)).status
  {
    SoundnessNext(st, trans);

    var cspec := Concrete.New(st.0.delay, st.0.duration0);
    var aspec := LatentQuorum.New(st.0.delay);

    var st' := cspec.next(st, trans);
    var ast := RightInterpretState(st);
    var ast' := RightInterpretState(st');
    var atrans := RightInterpretTransition(trans);

    var honest := Shared.MapSome(st.1.nodes);
    var honest' := Shared.MapSome(st'.1.nodes);
    assert honest == honest';

    var timeouts := LatentPollFlow.MapTimedOut(st.1.nodes);
    var timeouts' := LatentPollFlow.MapTimedOut(st'.1.nodes);

    var nvotes := Right.MapNotEntryVote(st.1.nodes);
    var nvotes' := Right.MapNotEntryVote(st'.1.nodes);
    assert Partition.Sub(nvotes, nvotes') by {
      reveal Right.MapNotEntryVote();
      reveal Partition.SubOver();
    }
    Partition.LessEq(nvotes, nvotes');

    if Fixed(st.0.decision) {
      assert Right.MapFixed(st.0.decision.v, st.1.nodes) == Right.MapFixed(st'.0.decision.v, st'.1.nodes) by {
        reveal Right.MapFixed();
      }
    }

    if trans.1.nullok {
      if ast.status.Fixed? {
        assert Fixed(st'.0.decision);
        assert Concrete.InterpretFixed(st'.0.decision.v, st'.1.nodes);

        var fixed' := Right.MapFixed(st'.0.decision.v, st'.1.nodes);
        assert Quorum.Majority(Partition.Count(honest'), Partition.Count(fixed'));
        assert Quorum.Majority(Partition.Count(honest'), Partition.Count(nvotes'));

        assert Partition.Sub(fixed', honest') by {
          reveal Right.MapFixed();
          reveal Partition.SubOver();
        }
        Partition.Negate(fixed', honest');
        assert Partition.Sub(nvotes', Partition.Compl(fixed', honest')) by {
          reveal Right.MapFixed();
          reveal Right.MapNotEntryVote();
          reveal Partition.Compl();
          reveal Partition.SubOver();
        }
        Partition.LessEq(nvotes', Partition.Compl(fixed', honest'));

        assert false;
      }
      assert !ast.status.Fixed?;
    }
    
    if trans.1.hasq.Some? {
      if trans.1.nullok {
        assert !ast.status.Fixed?;

        assert atrans.Done?;
        assert atrans.nullok;

        assert ast.open.Some?;

        assert LatentPollFlow.InterpretNullOk(st'.1.nodes);

        assert Right.Honest(st.1, trans.1.dest);
        assert LatentQuorum.Honest(ast, trans.1.dest) by {
          reveal InterpretNodes();
        }

        assert ast'.status.NullOk?;
        assert aspec.next(ast, atrans).status.NullOk?;

        assert ast'.status.NullOk? == aspec.next(ast, atrans).status.NullOk?;
      } else {
        if !LatentPollFlow.InterpretNullOk(st'.1.nodes) {
          assert !LatentPollFlow.InterpretNullOk(st.1.nodes);
        } else {
          assert nvotes == nvotes' by {
            reveal Right.MapNotEntryVote();
          }
        }

        assert ast'.status.NullOk? == aspec.next(ast, atrans).status.NullOk?;
      }
    } else if trans.1.nullok {
      assert !ast.status.Fixed?;

      assert atrans.MaybeOpen?;
      assert atrans.nullok;

      var active' := LatentPollFlow.MapActive(st'.1.nodes);
      assert Partition.Sub(nvotes', active') by {
        reveal Right.MapNotEntryVote();
        reveal LatentPollFlow.MapActive();
        reveal Partition.SubOver();
      }
      Partition.LessEq(nvotes', active');

      assert !ast'.phase.Blocked?;

      assert LatentPollFlow.InterpretNullOk(st'.1.nodes);

      assert ast'.status.NullOk?;
      assert aspec.next(ast, atrans).status.NullOk?;
      assert ast'.status.NullOk? == aspec.next(ast, atrans).status.NullOk?;
    } else {
      if !LatentPollFlow.InterpretNullOk(st'.1.nodes) {
        assert !LatentPollFlow.InterpretNullOk(st.1.nodes);
      } else {
        assert nvotes == nvotes' by {
          reveal Right.MapNotEntryVote();
        }
      }
      assert ast'.status.NullOk? == ast.status.NullOk?;
      assert ast'.status.NullOk? == aspec.next(ast, atrans).status.NullOk?;
    }
    if !ast'.status.NullOk? {
      assert ast'.status.Fixed? == aspec.next(ast, atrans).status.Fixed?;
    }
    assert ast'.status == aspec.next(ast, atrans).status;
  }

  lemma SoundnessLocalMessageTimeoutOpenRankExact<Value(!new)>(st: Concrete.State, trans: Concrete.Transition)
    requires Invar(st)
    requires Concrete.New(st.0.delay, st.0.duration0).invar(st, trans)
    requires trans.1.Message? || trans.1.Timeout?
    requires PartialAbstractDoneInvar(RightInterpretState(st), RightInterpretTransition(trans))
    requires !trans.1.Message? ==> LatentQuorum.Invar(RightInterpretState(st), RightInterpretTransition(trans))
    requires !RightInterpretTransition(trans).Done? && RightInterpretState(st).open.None?
    ensures RightInterpretState(Concrete.New(st.0.delay, st.0.duration0).next(st, trans)).open == LatentQuorum.New(st.0.delay).next(RightInterpretState(st), RightInterpretTransition(trans)).open
  {
    SoundnessNext(st, trans);

    var cspec := Concrete.New(st.0.delay, st.0.duration0);
    var aspec := LatentQuorum.New(st.0.delay);

    var st' := cspec.next(st, trans);
    var ast := RightInterpretState(st);
    var ast' := RightInterpretState(st');
    var atrans := RightInterpretTransition(trans);

    var honest := Shared.MapSome(st.1.nodes);
    var honest' := Shared.MapSome(st'.1.nodes);
    assert honest == honest';

    var timeouts := LatentPollFlow.MapTimedOut(st.1.nodes);
    var timeouts' := LatentPollFlow.MapTimedOut(st'.1.nodes);

    assert Partition.Sub(timeouts, timeouts') by {
      reveal LatentPollFlow.MapTimedOut();
      reveal Partition.SubOver();
    }
    Partition.LessEq(timeouts, timeouts');

    InterpretOpenRankedSome(st.1.nodes);
    InterpretOpenRankedSome(st'.1.nodes);
    if trans.1.openq {
      assert ast'.open.Some?;

      var sendts := LatentPollFlow.MapSendTimes(st.1.nodes);
      var sendts' := LatentPollFlow.MapSendTimes(st'.1.nodes);
      var smajority := Quorum.SmallestMajority(Partition.Count(honest)) - 1;

      var updated := trans.1.dest < |st.1.nodes| && st.1.nodes[trans.1.dest].Some? && sendts[trans.1.dest].None? && st'.1.nodes[trans.1.dest].v.code.phase.Late?;


      if !atrans.Done? && ast.open.None? {
        assert trans.1.openq;

        assert Quorum.Majority(Partition.Count(honest'), Partition.Count(timeouts'));

        var active' := LatentPollFlow.MapActive(st'.1.nodes);
        assert Partition.Sub(timeouts', active') by {
          reveal LatentPollFlow.MapTimedOut();
          reveal LatentPollFlow.MapActive();
          reveal Partition.SubOver();
        }
        Partition.LessEq(timeouts', active');

        assert Quorum.Majority(Partition.Count(honest'), Partition.Count(active'));

        assert !LatentPollFlow.InterpretPhase(st'.1.nodes).Blocked?;
        assert !aspec.next(ast, atrans).phase.Blocked?;
        assert aspec.next(ast, atrans).open.Some?;
        assert SeqOptionBoundedAbove(sendts', st.1.time) by {
          reveal SeqOptionBoundedAbove();
          reveal LatentPollFlow.MapSendTimes();
          forall k: nat | k < |st.1.nodes|
            ensures st.1.nodes[k].Some? ==> st.1.nodes[k].v.sendt <= st.1.time
          {
            if st.1.nodes[k].Some? {
              assert NodeInvar(st, st.1.nodes[k].v) by {
                reveal NodesInvar();
              }
            }
          }
        }

        assert Shared.MapSome(sendts) == timeouts by {
          reveal LatentPollFlow.MapTimedOut();
          reveal LatentPollFlow.MapSendTimes();
        }
        assert Shared.MapSome(sendts') == timeouts' by {
          reveal LatentPollFlow.MapTimedOut();
          reveal LatentPollFlow.MapSendTimes();
        }

        Quorum.SmallestMajorityMinimal(Partition.Count(honest), Partition.Count(Shared.MapSome(sendts')));

        assert updated by {
          reveal LatentPollFlow.MapSendTimes();
          reveal LatentPollFlow.MapTimedOut();
          if trans.1.dest >= |timeouts| ||  timeouts[trans.1.dest] == timeouts'[trans.1.dest] {
            assert timeouts == timeouts';
            if InterpretOpen(st.1.nodes) {
              RankSome(sendts, smajority);
              assert false;
            }
            assert !InterpretOpen(st.1.nodes);
            assert !InterpretOpen(st'.1.nodes);
            assert ast'.open.None?;
            assert false;
          }
        }

        assert sendts[trans.1.dest] == Option.None;
        assert sendts[trans.1.dest := Option.Some(st.1.time)] == sendts' by {
          reveal LatentPollFlow.MapSendTimes();
          assert sendts'[trans.1.dest].Some?;
        }

        assert smajority+1 <= Partition.Count(Shared.MapSome(sendts'));
        if smajority+1 <= Partition.Count(Shared.MapSome(sendts)) {
          Quorum.SmallestMajorityMinimal(Partition.Count(honest), Partition.Count(Shared.MapSome(sendts)));
          assert Quorum.Majority(Partition.Count(honest), Partition.Count(timeouts));
          RankSome(sendts, smajority);
          assert Rank(sendts, smajority).Some?;
          assert ast.open.Some?;
          assert false;
        }
        assert Partition.Count(Shared.MapSome(sendts)) < smajority+1;
        Partition.Set(Shared.MapSome(sendts), trans.1.dest);
        assert !Shared.MapSome(sendts)[trans.1.dest];
        assert Shared.MapSome(sendts)[trans.1.dest := true] == Shared.MapSome(sendts');
        assert Partition.Count(Shared.MapSome(sendts')) <= smajority+1;

        RankExact(sendts', trans.1.dest, st.1.time, smajority);
        assert trans.1.openq;
        assert ast'.open.Some?;
        if ast'.open.v.0 {
          if ast.open.None? {
            reveal LatentPollFlow.MapTimedOut();

            if atrans.allx {
              reveal FillOpenTimes();
              reveal LatentPollFlow.MapTimedOut();
              assert LatentPollFlow.AllNodesLate(st'.1.nodes);
              assert aspec.next(ast, atrans).open.v.0;
              assert ast'.open.v.0 == aspec.next(ast, atrans).open.v.0;
              var osendts := FillOpenTimes(st'.1.nodes);
              var idx := Seq.FindMax(osendts);
              assert osendts[trans.1.dest] == st.1.time by {
                reveal FillOpenTimes();
              }
              Seq.FindMaxAt(osendts, trans.1.dest);
              assert osendts[idx] >= st.1.time;
              assert osendts[idx] <= st.1.time by {
                reveal FillOpenTimes();
                if st'.1.nodes[idx].Some? {
                  assert NodeInvar(st', st'.1.nodes[idx].v) by {
                    reveal NodesInvar();
                  }
                }
              }
              assert osendts[idx] == st.1.time;

              assert ast'.open.v.0 == aspec.next(ast, atrans).open.v.0;
              assert ast'.open.v.1 == aspec.next(ast, atrans).open.v.1;
              assert ast'.open == aspec.next(ast, atrans).open;
            } else {
              reveal LatentPollFlow.MapTimedOut();
              if ast'.open.v.0 {
                assert LatentPollFlow.AllNodesLate(st'.1.nodes);
                assert honest' == timeouts';
                assert false;
              }
              assert !ast'.open.v.0;
              assert !aspec.next(ast, atrans).open.v.0;
              assert ast'.open == aspec.next(ast, atrans).open;
            }
          } else if ast.open.v.0 {
            assert ast'.open == aspec.next(ast, atrans).open;
          } else {
            assert ast'.open == aspec.next(ast, atrans).open;
          }
        } else {
          assert ast'.open == aspec.next(ast, atrans).open;
        }
      }
    }
  }

  lemma SoundnessLocalMessageTimeoutOpenRankUpdate<Value(!new)>(st: Concrete.State, trans: Concrete.Transition)
    requires Invar(st)
    requires Concrete.New(st.0.delay, st.0.duration0).invar(st, trans)
    requires trans.1.Message? || trans.1.Timeout?
    requires PartialAbstractDoneInvar(RightInterpretState(st), RightInterpretTransition(trans))
    requires !trans.1.Message? ==> LatentQuorum.Invar(RightInterpretState(st), RightInterpretTransition(trans))
    requires RightInterpretTransition(trans).Done? || RightInterpretState(st).open.Some?
    ensures RightInterpretState(Concrete.New(st.0.delay, st.0.duration0).next(st, trans)).open == LatentQuorum.New(st.0.delay).next(RightInterpretState(st), RightInterpretTransition(trans)).open
  {
    SoundnessNext(st, trans);

    var cspec := Concrete.New(st.0.delay, st.0.duration0);
    var aspec := LatentQuorum.New(st.0.delay);

    var st' := cspec.next(st, trans);
    var ast := RightInterpretState(st);
    var ast' := RightInterpretState(st');
    var atrans := RightInterpretTransition(trans);

    var honest := Shared.MapSome(st.1.nodes);
    var honest' := Shared.MapSome(st'.1.nodes);
    assert honest == honest';

    var timeouts := LatentPollFlow.MapTimedOut(st.1.nodes);
    var timeouts' := LatentPollFlow.MapTimedOut(st'.1.nodes);

    assert Partition.Sub(timeouts, timeouts') by {
      reveal LatentPollFlow.MapTimedOut();
      reveal Partition.SubOver();
    }
    Partition.LessEq(timeouts, timeouts');

    InterpretOpenRankedSome(st.1.nodes);
    InterpretOpenRankedSome(st'.1.nodes);
    if trans.1.openq {
      assert ast'.open.Some?;

      var sendts := LatentPollFlow.MapSendTimes(st.1.nodes);
      var sendts' := LatentPollFlow.MapSendTimes(st'.1.nodes);
      var smajority := Quorum.SmallestMajority(Partition.Count(honest)) - 1;

      var updated := trans.1.dest < |st.1.nodes| && st.1.nodes[trans.1.dest].Some? && sendts[trans.1.dest].None? && st'.1.nodes[trans.1.dest].v.code.phase.Late?;

      assert ast.open.Some?;

      assert Shared.MapSome(sendts) == timeouts by {
        reveal LatentPollFlow.MapTimedOut();
        reveal LatentPollFlow.MapSendTimes();
      }

      Quorum.SmallestMajorityMinimal(Partition.Count(honest), Partition.Count(Shared.MapSome(sendts)));

      assert SeqOptionBoundedAbove(sendts, st.1.time) by {
        reveal SeqOptionBoundedAbove();
        reveal LatentPollFlow.MapSendTimes();
        forall k: nat | k < |st.1.nodes|
          ensures st.1.nodes[k].Some? ==> st.1.nodes[k].v.sendt <= st.1.time
        {
          if st.1.nodes[k].Some? {
            assert NodeInvar(st, st.1.nodes[k].v) by {
              reveal NodesInvar();
            }
          }
        }
      }

      if updated {
        RankUpdate(sendts, trans.1.dest, st.1.time, smajority);
        assert sendts[trans.1.dest] == Option.None;
        assert sendts[trans.1.dest := Option.Some(st.1.time)] == sendts' by {
          reveal LatentPollFlow.MapSendTimes();
          assert sendts'[trans.1.dest].Some?;
        }

        if ast.open.None? {
          assert ast'.open == aspec.next(ast, atrans).open;
        } else if ast.open.v.0 {
          var timeouts := LatentPollFlow.MapTimedOut(st.1.nodes);
          var timeouts' := LatentPollFlow.MapTimedOut(st'.1.nodes);
          var osendts := FillOpenTimes(st.1.nodes);
          var osendts' := FillOpenTimes(st'.1.nodes);

          assert timeouts == timeouts' by {
            reveal LatentPollFlow.MapTimedOut();
          }
          assert honest == honest';

          assert LatentPollFlow.AllNodesLate(st.1.nodes);

          assert osendts == osendts' by {
            reveal LatentPollFlow.MapTimedOut();
            reveal FillOpenTimes();
            forall i: nat | i < |osendts|
              ensures osendts[i] == osendts'[i]
            {
              if st.1.nodes[i].Some? {
                assert honest[i];
                assert timeouts[i];
                assert st.1.nodes[i].v.code.phase.Late?;
                assert osendts[i] == osendts'[i];
              }
              assert osendts[i] == osendts'[i];
            }
          }

          assert ast'.open.v.1 == ast.open.v.1;

          assert ast'.open == ast.open;


          assert ast'.open.v.0;
          assert aspec.next(ast, atrans).open.v.0;
          assert ast'.open == aspec.next(ast, atrans).open;
        } else {
          assert !ast.open.v.0;
          if atrans.allx {
            assert ast'.open.Some? == aspec.next(ast, atrans).open.Some?;
            reveal LatentPollFlow.MapTimedOut();
            assert LatentPollFlow.AllNodesLate(st'.1.nodes);
            assert aspec.next(ast, atrans).open.v.0;
            assert ast'.open.v.0 == aspec.next(ast, atrans).open.v.0;
            var osendts := FillOpenTimes(st'.1.nodes);
            var idx := Seq.FindMax(osendts);
            assert osendts[trans.1.dest] == st.1.time by {
              reveal FillOpenTimes();
            }
            Seq.FindMaxAt(osendts, trans.1.dest);
            assert osendts[idx] >= st.1.time;
            assert osendts[idx] <= st.1.time by {
              reveal FillOpenTimes();
              if st'.1.nodes[idx].Some? {
                assert NodeInvar(st', st'.1.nodes[idx].v) by {
                  reveal NodesInvar();
                }
              }
            }
            assert osendts[idx] == st.1.time;
            assert ast'.open.v.1 == osendts[idx];
            assert ast'.open.v.1 == st.1.time;
            assert aspec.next(ast, atrans).open.v.1 == st.1.time;
            assert ast'.open.v.1 == aspec.next(ast, atrans).open.v.1;
            assert ast'.open == aspec.next(ast, atrans).open;
          } else {
            assert ast'.open.Some? == aspec.next(ast, atrans).open.Some?;
            assert !trans.1.allx;
            if LatentPollFlow.AllNodesLate(st'.1.nodes) {
              assert !LatentPollFlow.AllNodesLate(st.1.nodes);
              reveal LatentPollFlow.MapTimedOut();
              assert false;
            }
            assert !LatentPollFlow.AllNodesLate(st'.1.nodes);
            assert !ast'.open.v.0;
            assert ast'.open.v.0 == aspec.next(ast, atrans).open.v.0;
            assert ast'.open == aspec.next(ast, atrans).open;
          }
        }

        assert ast'.open == aspec.next(ast, atrans).open;
      } else {
        var osendts := FillOpenTimes(st.1.nodes);
        var osendts' := FillOpenTimes(st'.1.nodes);
        assert sendts == sendts' by {
          reveal LatentPollFlow.MapSendTimes();
        }
        assert osendts == osendts' by {
          reveal LatentPollFlow.MapSendTimes();
          reveal FillOpenTimes();
        }
        assert timeouts == timeouts' by {
          reveal LatentPollFlow.MapTimedOut();
        }
        assert ast'.open == ast.open;
        assert aspec.next(ast, atrans).open == ast.open;
        assert ast'.open == aspec.next(ast, atrans).open;
      }
      assert ast'.open == aspec.next(ast, atrans).open;
    } else {
      assert ast'.open == aspec.next(ast, atrans).open;
    }
  }

  lemma SoundnessLocalMessageTimeoutOpen<Value(!new)>(st: Concrete.State, trans: Concrete.Transition)
    requires Invar(st)
    requires Concrete.New(st.0.delay, st.0.duration0).invar(st, trans)
    requires trans.1.Message? || trans.1.Timeout?
    requires PartialAbstractDoneInvar(RightInterpretState(st), RightInterpretTransition(trans))
    requires !trans.1.Message? ==> LatentQuorum.Invar(RightInterpretState(st), RightInterpretTransition(trans))
    ensures RightInterpretState(Concrete.New(st.0.delay, st.0.duration0).next(st, trans)).open == LatentQuorum.New(st.0.delay).next(RightInterpretState(st), RightInterpretTransition(trans)).open
  {
    var ast := RightInterpretState(st);
    var atrans := RightInterpretTransition(trans);
    if !atrans.Done? && ast.open.None? {
      SoundnessLocalMessageTimeoutOpenRankExact(st, trans);
    } else {
      SoundnessLocalMessageTimeoutOpenRankUpdate(st, trans);
    }
  }

  lemma SoundnessLocalMessage<Value(!new)>(st: Concrete.State, trans: Concrete.Transition)
    requires Invar(st)
    requires Concrete.New(st.0.delay, st.0.duration0).invar(st, trans)
    requires trans.1.Message?
    requires PartialAbstractDoneInvar(RightInterpretState(st), RightInterpretTransition(trans))
    ensures RightInterpretState(Concrete.New(st.0.delay, st.0.duration0).next(st, trans)) == LatentQuorum.New(st.0.delay).next(RightInterpretState(st), RightInterpretTransition(trans))
  {
    SoundnessNext(st, trans);

    var cspec := Concrete.New(st.0.delay, st.0.duration0);
    var aspec := LatentQuorum.New(st.0.delay);

    var st' := cspec.next(st, trans);
    var ast := RightInterpretState(st);
    var ast' := RightInterpretState(st');
    var atrans := RightInterpretTransition(trans);

    var honest := Shared.MapSome(st.1.nodes);
    var honest' := Shared.MapSome(st'.1.nodes);
    assert honest == honest';

    var timeouts := LatentPollFlow.MapTimedOut(st.1.nodes);
    var timeouts' := LatentPollFlow.MapTimedOut(st'.1.nodes);

    assert Partition.Sub(timeouts, timeouts') by {
      reveal LatentPollFlow.MapTimedOut();
      reveal Partition.SubOver();
    }
    Partition.LessEq(timeouts, timeouts');

    InterpretOpenRankedSome(st.1.nodes);
    InterpretOpenRankedSome(st'.1.nodes);
    SoundnessLocalMessageTimeoutOpen(st, trans);

    assert ConcreteLatentPoll.InterpretPhase(trans.1.active) == Right.InterpretPhase(st'.1.nodes);
    assert !Right.Honest(st'.1, trans.1.dest) ==> trans.1.hasq.None?;
    assert Right.Honest(st'.1, trans.1.dest) ==> (trans.1.hasq.Some? == (!Shared.CheckViewCertNoProofs(st.1.nodes[trans.1.dest].v.code.cert) && Shared.CheckViewCertNoProofs(st'.1.nodes[trans.1.dest].v.code.cert)));

    // assert Right.Honest(st'.1, trans.1.dest) && trans.1.hasq.Some? ==> (trans.1.hasq.v == st'.1.nodes[trans.1.dest].v.code.cert.val);

    SoundnessLocalMessageStatus(st, trans);

    assert ast'.status == aspec.next(ast, atrans).status;
    assert ast'.stable == aspec.next(ast, atrans).stable;
    assert ast'.time == aspec.next(ast, atrans).time;
    assert ast'.reg == aspec.next(ast, atrans).reg;
    assert ast'.open == aspec.next(ast, atrans).open;

    if trans.1.hasq.Some? {
      assert Right.Honest(st.1, trans.1.dest) == LatentQuorum.Honest(ast, atrans.id) by { reveal InterpretNodes(); }
    }

    if Right.Honest(st.1, trans.1.dest) {
      if trans.1.hasq.Some? {
        assert atrans.Done?;
        assert atrans.phase == ConcreteLatentPoll.InterpretPhase(trans.1.active);
        assert Shared.CheckViewCertNoProofs(st'.1.nodes[trans.1.dest].v.code.cert);

        var super' := Shared.CheckViewCertNoProofs(st'.1.nodes[trans.1.dest].v.code.cert);
        var reps' := Shared.ViewCertPartition(st'.1.nodes[trans.1.dest].v.code.cert);
        assert Quorum.Supermajority(|reps'|, Partition.Count(reps'));

        assert Quorum.Majority(Partition.Count(honest), Partition.Count(timeouts)) by {
          assert NodeInvar(st', st'.1.nodes[trans.1.dest].v) by {
            reveal NodesInvar();
          }
          CertTimedOutOverlap(st', trans.1.dest);
        }
      }

      if (ast.phase.Blocked? || atrans.phase.Active?) {
        assert aspec.next(ast, atrans).phase == atrans.phase;
      } else {
        assert aspec.next(ast, atrans).phase == ast.phase;
      }
      assert aspec.next(ast, atrans).phase == (if (ast.phase.Blocked? || atrans.phase.Active?) then atrans.phase else ast.phase);

      var active := Right.MapActive(st.1.nodes);
      var active' := Right.MapActive(st'.1.nodes);
      if !ast.phase.Blocked? && !atrans.phase.Active? {
        if ast.phase.Active? {
          assert honest == active;
          assert active == active' by {
            reveal Right.MapActive();
          }

          assert atrans.phase.Active?;
          assert false;
        }
        assert ast.phase.Ambivalent?;

        assert honest' != active';

        assert Quorum.Majority(Partition.Count(honest), Partition.Count(active));

        assert Partition.Sub(active, active') by {
          reveal Partition.SubOver();
          reveal Right.MapActive();
        }
        Partition.LessEq(active, active');

        assert Quorum.Majority(Partition.Count(honest'), Partition.Count(active'));
        assert atrans.phase.Ambivalent?;
        assert atrans.phase == ast.phase;
      }
      assert (atrans.phase == ast.phase) || ast.phase.Blocked? || atrans.phase.Active?;
      assert aspec.next(ast, atrans).phase == atrans.phase;
      assert ast'.phase == atrans.phase;
    }
    assert ast'.open == aspec.next(ast, atrans).open;
    assert ast'.phase == aspec.next(ast, atrans).phase;
    assert ast'.status.Fixed? == aspec.next(ast, atrans).status.Fixed?;


    if ast.alldormant {
      reveal AllDormant();
      if trans.1.dest < |st'.1.nodes| && st'.1.nodes[trans.1.dest].Some? {
        if !st'.1.nodes[trans.1.dest].v.code.phase.Dormant? {
          var node := st.1.nodes[trans.1.dest].v.code;
          var recv := Right.AsReceive(st.1, trans.1);
          var cert' := Impl.UpdateCert(node.cert, recv.src, recv.msg.slot, recv.sig);
          assert Impl.NodeValidReceive(node, recv) && !Shared.CheckViewCertNoProofs(node.cert);
          assert Shared.CheckMinorViewCertNoProofs(cert');

          var part' := NodeReportsSome(cert'.reports);
          assert part' == Shared.ViewCertPartition(cert') by {
            reveal NodeReportsSome();
            reveal Shared.ViewCertPartition();
          }
          assert Quorum.Superminority(|cert'.reports|, Partition.Count(part'));

          var honest' := Shared.MapSome(st'.1.nodes);
          assert Quorum.Supermajority(|st'.1.nodes|, Partition.Count(honest'));

          assert NodeInvar(st, st.1.nodes[trans.1.dest].v) by {
            reveal NodesInvar();
          }
            
          Partition.SubAllN(part');
          Partition.SubAllN(honest');

          Partition.Multiply(part', honest', Partition.AllN(|part'|));
          assert Partition.Count(Partition.And(part', honest')) > 0;
          Partition.Count1(Partition.And(part', honest'));
          var idx: nat :| idx < |part'| && Partition.And(part', honest')[idx];

          assert part'[idx] && honest'[idx] by {
            reveal Partition.And();
          }

          assert cert'.reports[idx].Some? by {
            reveal Shared.ViewCertPartition();
          }
          assert honest'[idx] by {
            // reveal Shared.MapSome();
          }

          if idx == trans.1.src {
            assert st.1.nodes[idx].v.code.phase.Late?;
          } else {
            assert Right.Honest(st.1, idx);
            assert NodeReportInvar(st, st.1.nodes[trans.1.dest].v, idx) by {
              reveal NodeReportsInvar();
            }
            assert st.1.nodes[idx].v.code.phase.Late?;
          }
          assert st.1.nodes[idx].v.code.phase.Late?;
          assert false;
        }
        assert ast'.alldormant;
      } else {
        assert ast.alldormant;
      }
      assert ast'.alldormant;
    } else {
      reveal AllDormant();
      var id: nat :| id < |st.1.nodes| && st.1.nodes[id].Some? && !st.1.nodes[id].v.code.phase.Dormant?;
      assert !st'.1.nodes[id].v.code.phase.Dormant?;
      assert !ast'.alldormant;
    }

    forall i: nat | i < |st.1.nodes|
      ensures ast'.nodes[i] == aspec.next(ast, atrans).nodes[i]
    {
      SoundnessLocalMessageNode(st, trans, i);
    }
    assert ast'.nodes == aspec.next(ast, atrans).nodes;

    assert ast' == aspec.next(ast, atrans);
  }

  // TODO proof performance is very brittle
  lemma ReportRecency<Value(!new)>(st: Concrete.State, trans: Concrete.Transition, k: nat)
    requires trans.1.Message?
    requires Invar(st)
    requires Concrete.New(st.0.delay, st.0.duration0).invar(st, trans)
    requires PartialAbstractDoneInvar(RightInterpretState(st), RightInterpretTransition(trans))
    requires trans.1.dest < |st.1.nodes| && st.1.nodes[trans.1.dest].Some?
    requires
      var cspec := Concrete.New(st.0.delay, st.0.duration0);
      var st' := cspec.next(st, trans);
      var ast := RightInterpretState(st);
      var node' := st'.1.nodes[trans.1.dest].v;
      var cpart := Shared.ViewCertPartition(node'.code.cert);
      var honest := Shared.MapSome(ast.nodes);
      var hcpart := Partition.And(cpart, honest);
      k < |hcpart| && hcpart[k]
    requires RightInterpretTransition(trans).Done?
    requires RightInterpretTransition(trans).entry.AuthOld?
    requires 
      var cspec := Concrete.New(st.0.delay, st.0.duration0);
      var st' := cspec.next(st, trans);
      var ast := RightInterpretState(st);
      var node' := st'.1.nodes[trans.1.dest].v;
      var atrans := RightInterpretTransition(trans);
      Shared.AllReportsBounded(node'.code.cert.reports, atrans.entry.view)
    ensures
      var ast := RightInterpretState(st);
      var atrans := RightInterpretTransition(trans);
      var vpart := LatentQuorum.NodesNotPastView(ast.nodes, atrans.entry.view);
      k < |vpart| && vpart[k]
  {
    var cspec := Concrete.New(st.0.delay, st.0.duration0);
    var st' := cspec.next(st, trans);
    var ast := RightInterpretState(st);
    var ast' := RightInterpretState(st');
    var node := st.1.nodes[trans.1.dest].v;
    var node' := st'.1.nodes[trans.1.dest].v;
    var cpart := Shared.ViewCertPartition(node'.code.cert);
    var honest := Shared.MapSome(ast.nodes);
    var hcpart := Partition.And(cpart, honest);
    var atrans := RightInterpretTransition(trans);
    var vpart := LatentQuorum.NodesNotPastView(ast.nodes, atrans.entry.view);

    // reveal Shared.MapSome();
    // reveal LatentQuorum.NodesNotPastView();

    assert honest[k] by {
      reveal Partition.And();
    }
    assert cpart[k] by {
      reveal Partition.And();
    }

    assert ast.nodes[k].v == InterpretNode(st.0.decision, st.1.nodes[k].v) by { reveal InterpretNodes(); }
    assert ast'.nodes[k].v == InterpretNode(st'.0.decision, st'.1.nodes[k].v) by { reveal InterpretNodes(); }

    var prev := ComputePrev(st.1.nodes[k].v.code.prev);
    if k == trans.1.src {
      assert node'.code.cert.reports[k].Some? by {
        reveal Shared.ViewCertPartition();
      }
      var report := node'.code.cert.reports[k].v;
      assert Shared.ReportBounded(report, atrans.entry.view) by {
        reveal Shared.AllReportsBounded();
      }
      assert report.ReportNull? || (report.ReportOld? && report.view <= atrans.entry.view);

      if report.ReportNull? {
        assert prev.None? || prev.v.AuthNull?;
      } else {
        assert (report.ReportOld? && report.view <= atrans.entry.view);
        assert prev.None? || (prev.v.AuthOld? && prev.v.view <= atrans.entry.view);
      }
      assert vpart[k] by {
        reveal LatentQuorum.NodesNotPastView();
      }
    } else {
      assert node'.code.cert.reports[k].Some? by {
        reveal Shared.ViewCertPartition();
      }
      var report := node.code.cert.reports[k].v;
      var report' := node'.code.cert.reports[k].v;
      assert Shared.ReportBounded(report', atrans.entry.view) by {
        reveal Shared.AllReportsBounded();
      }
      assert report'.ReportNull? || (report'.ReportOld? && report'.view <= atrans.entry.view);

      assert report == report';

      assert NodeReportInvar(st, st.1.nodes[trans.1.dest].v, k) by {
        reveal NodeReportsInvar();
      }
      
      assert report.ReportNull? ==> prev.None? || prev.v.AuthNull?;
      assert report.ReportOld? ==> (prev.Some? && prev.v.AuthOld? && prev.v.view == report.view && prev.v.val == report.val);
      // var pslot := Shared.ReportAsSlot(
      if report'.ReportNull? {
        assert prev.None? || prev.v.AuthNull?;
      } else {
        assert (report'.ReportOld? && report'.view <= atrans.entry.view);
        assert prev.None? || (prev.v.AuthOld? && prev.v.view <= atrans.entry.view);
      }
      assert vpart[k] by {
        reveal LatentQuorum.NodesNotPastView();
      }
    }
  }

  lemma SoundnessLocalMessageNode<Value(!new)>(st: Concrete.State, trans: Concrete.Transition, i: nat)
    requires i < |st.1.nodes|
    requires trans.1.Message?
    requires Invar(st)
    requires Concrete.New(st.0.delay, st.0.duration0).invar(st, trans)
    requires PartialAbstractDoneInvar(RightInterpretState(st), RightInterpretTransition(trans))
    ensures RightInterpretState(Concrete.New(st.0.delay, st.0.duration0).next(st, trans)).nodes[i] == LatentQuorum.New(st.0.delay).next(RightInterpretState(st), RightInterpretTransition(trans)).nodes[i]
  {
    SoundnessNext(st, trans);

    var cspec := Concrete.New(st.0.delay, st.0.duration0);
    var aspec := LatentQuorum.New(st.0.delay);

    var st' := cspec.next(st, trans);
    var ast := RightInterpretState(st);
    var ast' := RightInterpretState(st');
    var atrans := RightInterpretTransition(trans);

    var honest := Shared.MapSome(st.1.nodes);
    var honest' := Shared.MapSome(st'.1.nodes);
    assert honest == honest';

    var nvotes := Right.MapNotEntryVote(st.1.nodes);
    var nvotes' := Right.MapNotEntryVote(st'.1.nodes);
    assert Partition.Sub(nvotes, nvotes') by {
      reveal Partition.SubOver();
      reveal Right.MapNotEntryVote();
    }
    Partition.LessEq(nvotes, nvotes');

    if Fixed(st.0.decision) {
      var fixed := Right.MapFixed(st.0.decision.v, st.1.nodes);
      var fixed' := Right.MapFixed(st'.0.decision.v, st'.1.nodes);
      assert fixed == fixed' by  {
        reveal Right.MapFixed();
      }
    }

    SoundnessLocalMessageStatus(st, trans);
    assert ast'.status == aspec.next(ast, atrans).status;

    assert Partition.Sub(nvotes, honest) by {
      reveal Partition.SubOver();
      reveal LatentPollFlow.MapNotEntryVote();
    }
    assert Partition.Sub(nvotes', honest') by {
      reveal Partition.SubOver();
      reveal LatentPollFlow.MapNotEntryVote();
    }
    Partition.Negate(nvotes, honest);
    Partition.Negate(nvotes', honest');

    assert ast.nodes[i].Some? == st.1.nodes[i].Some? by { reveal InterpretNodes(); }
    assert ast'.nodes[i].Some? == st'.1.nodes[i].Some? by { reveal InterpretNodes(); }

    if st.1.nodes[i].Some? {
      var node := st.1.nodes[i].v;
      var node' := st'.1.nodes[i].v;

      assert ast.nodes[i].v == InterpretNode(st.0.decision, st.1.nodes[i].v) by { reveal InterpretNodes(); }
      assert ast'.nodes[i].v == InterpretNode(st'.0.decision, st'.1.nodes[i].v) by { reveal InterpretNodes(); }

      if i != trans.1.dest {
        assert NodeReportsSome(node.code.cert.reports) == NodeReportsSome(node'.code.cert.reports) by {
          reveal NodeReportsSome();
        }
        assert ast'.nodes[i] == ast.nodes[i] by {
          reveal InterpretNodes();
        }
      } else {
        var node := st.1.nodes[trans.1.dest].v;
        var node' := st'.1.nodes[trans.1.dest].v;

        var reps := Shared.ViewCertPartition(node.code.cert);
        var reps' := Shared.ViewCertPartition(node'.code.cert);

        var super := Shared.CheckViewCertNoProofs(node.code.cert);
        var super' := Shared.CheckViewCertNoProofs(node'.code.cert);

        assert Partition.Sub(reps, reps') by {
          reveal Partition.SubOver();
          reveal Shared.ViewCertPartition();
        }
        Partition.LessEq(reps, reps');

        assert NodeInvar(st, node) by {
          reveal NodesInvar();
        }
        assert NodeInvar(st', node') by {
          reveal NodesInvar();
        }

        if trans.1.hasq.Some? {
          assert Quorum.Supermajority(|reps'|, Partition.Count(reps'));

          var timeouts := LatentPollFlow.MapTimedOut(st.1.nodes);
          var timeouts' := LatentPollFlow.MapTimedOut(st'.1.nodes);
          assert Quorum.Majority(Partition.Count(honest), Partition.Count(timeouts)) by {
            assert NodeInvar(st', st'.1.nodes[trans.1.dest].v) by {
              reveal NodesInvar();
            }

            var reps' := Shared.ViewCertPartition(st'.1.nodes[trans.1.dest].v.code.cert);
            assert Quorum.Supermajority(|reps'|, Partition.Count(reps'));

            var rh' := Partition.And(reps', honest);
            Partition.SubAllN(reps');
            Partition.SubAllN(honest);
            Partition.Multiply(reps', honest, Partition.AllN(|reps'|));
            assert Quorum.Majority(Partition.Count(honest), Partition.Count(rh'));

            assert Partition.Sub(rh', timeouts) by {
              assert NodeReportsInvar(st);

              forall i: nat | i < |rh'| && rh'[i]
                ensures timeouts[i]
              {
                reveal Partition.And();
                assert reps'[i];
                assert honest[i];

                reveal LatentPollFlow.MapTimedOut();
                reveal Shared.ViewCertPartition();

                assert NodeReportInvar(st, st.1.nodes[trans.1.dest].v, i) by {
                  reveal NodeReportsInvar();
                }
              }

              reveal Partition.SubOver();
            }
            Partition.LessEq(rh', timeouts);
          }

          assert !super && super';

          assert ast.nodes[i].v.entry.None?;
          assert ast'.nodes[i].v.entry.Some?;
          if !atrans.entry.AuthEntry? {
            assert ast.status.NullOk?;
          }
          if atrans.entry.AuthOld? {
            assert atrans.entry == trans.1.hasq.v;
            assert trans.1.hasq.v == LatentPollFlow.AbstractEntry(Shared.LatestClaim(node'.code.cert));
            assert Shared.LatestClaim(node'.code.cert).AuthOld?;
            Shared.LatestClaimOld(node'.code.cert.reports);
            assert Shared.AllReportsBounded(node'.code.cert.reports, atrans.entry.view);
            assert atrans.entry.view == Shared.LatestClaim(node'.code.cert).view;
            assert Shared.CheckViewCertNoProofs(node'.code.cert);

            var cpart := Shared.ViewCertPartition(node'.code.cert);
            assert Quorum.Supermajority(|cpart|, Partition.Count(cpart));

            var honest := Shared.MapSome(ast.nodes);

            var vpart := LatentQuorum.NodesNotPastView(ast.nodes, atrans.entry.view);

            assert Shared.MapSome(ast.nodes) == Shared.MapSome(st.1.nodes) by {
              reveal InterpretNodes();
              // reveal Shared.MapSome();
            }

            assert Shared.MapSome(st.1.nodes) == Shared.MapSome(st'.1.nodes) by {
              // reveal Shared.MapSome();
            }
            assert Quorum.Supermajority(|honest|, Partition.Count(honest));

            Partition.SubAllN(cpart);
            Partition.SubAllN(honest);
            Partition.Multiply(cpart, honest, Partition.AllN(|cpart|));
            var hcpart := Partition.And(cpart, honest);

            assert |cpart| == |honest| by {
              assert NodeInvar(st', st'.1.nodes[i].v) by {
                reveal NodesInvar();
              }
            }

            assert Quorum.Majority(Partition.Count(honest), Partition.Count(hcpart));

            assert Partition.Sub(hcpart, vpart) by {
              forall k: nat | k < |hcpart| && hcpart[k]
                ensures vpart[k]
              {
                ReportRecency(st, trans, k);
              }
              reveal Partition.SubOver();
            }
            Partition.LessEq(hcpart, vpart);

            assert Quorum.Majority(Partition.Count(honest), Partition.Count(vpart));

            assert LatentQuorum.ViewsBoundedBelow(ast.nodes, atrans.entry.view);
          }
          assert aspec.next(ast, atrans).nodes[i].v.entry.Some?;

          assert ast'.reg == aspec.next(ast, atrans).reg;

          if ast'.nodes[i].v.entry.v.AuthEntry? {
            if !Fixed(st'.0.decision) {
              assert false;
            }
            assert Fixed(st'.0.decision);
            var cert' := st'.1.nodes[trans.1.dest].v.code.cert;
            assert cert'.val == Option.Some(st'.0.decision.v);

            assert NodeInvar(st', st'.1.nodes[trans.1.dest].v) by {
              reveal NodesInvar();
            }
            assert ExistsReportEntryInCert(cert');
            reveal ExistsReportEntryInCert();
            var src: nat :| src < |cert'.reports| && cert'.reports[src].Some? && cert'.reports[src].v.ReportEntry?;
            Shared.LatestClaimEntry(cert'.reports, src);

            assert Shared.LatestClaim(cert').AuthEntry?;
            assert LatentPollFlow.AbstractEntry(Shared.LatestClaim(cert')).AuthEntry?;
            assert atrans.entry == trans.1.hasq.v;
            assert atrans.entry.AuthEntry?;
            assert ast.reg.Some?;
            assert aspec.next(ast, atrans).nodes[i].v.entry.v.AuthEntry?;
            assert aspec.next(ast, atrans).nodes[i].v.entry.v.val == ast'.nodes[i].v.entry.v.val;
            assert ast'.nodes[i].v.entry == aspec.next(ast, atrans).nodes[i].v.entry;
          } else if ast'.nodes[i].v.entry.v.AuthOld? {
            assert ast'.nodes[i].v.entry == aspec.next(ast, atrans).nodes[i].v.entry;
          } else {
            if ast.reg.Some? {
              assert Fixed(st'.0.decision);
              assert node'.code.cert.val != Option.Some(st'.0.decision.v);

              if ast.status.Fixed? {
                assert ast'.status.Fixed?;
                assert Fixed(st'.0.decision);
                var fixed' := Right.MapFixed(st'.0.decision.v, st'.1.nodes);
                assert Quorum.Supermajority(|reps'|, Partition.Count(reps'));
                assert Quorum.Majority(Partition.Count(honest'), Partition.Count(fixed'));
                assert Quorum.Supermajority(|st'.1.nodes|, Partition.Count(honest'));
                assert |reps'| == |st'.1.nodes|;

                var rh' := Partition.And(reps', honest');
                Partition.SubAllN(reps');
                Partition.SubAllN(honest');
                Partition.Multiply(reps', honest', Partition.AllN(|reps'|));
                Partition.AndSub(reps', honest');
                Partition.Negate(rh', reps');
                Partition.Negate(rh', honest');
                assert Quorum.Majority(Partition.Count(honest'), Partition.Count(rh'));

                var rhf' := Partition.And(rh', fixed');
                assert Partition.Sub(fixed', honest') by {
                  reveal Partition.SubOver();
                  reveal Right.MapFixed();
                }
                Partition.Multiply(rh', fixed', honest');
                Partition.AndSub(rh', fixed');
                Partition.Negate(rhf', rh');
                Partition.Negate(rhf', fixed');
                assert Partition.Count(rhf') > 0;

                Partition.Count1(rhf');
                var k: nat :| k < |rhf'| && rhf'[k];
                assert honest'[k] && reps'[k] && fixed'[k] by { reveal Partition.And(); }
                assert st'.1.nodes[k].Some?;
                assert node'.code.cert.reports[k].Some? by { reveal Shared.ViewCertPartition(); }
                assert (st'.1.nodes[k].v.code.claim.AuthEntry? || st'.1.nodes[k].v.code.claim.AuthOld?) && st'.1.nodes[k].v.code.claim.val == st'.0.decision.v by { reveal Right.MapFixed(); }

                assert NodeReportInvar(st', node', k) by { reveal NodeReportsInvar(); }

                assert node'.code.cert.val.Some?;
                assert false;
              }
              assert !ast.status.Fixed?;

              if node'.code.cert.val.Some? {
                assert false;
              }
              assert node'.code.cert.val.None?;
              assert !ast.status.Fixed?;
            }

            assert ast'.status.NullOk? == LatentPollFlow.InterpretNullOk(st'.1.nodes);

            // assert ast'.nodes[i].v.entry.v == (Fixed(st'.0.decision) && st'.1.nodes[i].v.code.cert.val == Option.Some(st'.0.decision.v));

            if Quorum.Supermajority(|reps'|, Partition.Count(reps')) && !LatentPollFlow.InterpretNullOk(st'.1.nodes) {
              SoundnessLocalMessageNodeHelper(st', i);
            }

            assert Quorum.Supermajority(|reps'|, Partition.Count(reps')) && !LatentPollFlow.InterpretNullOk(st'.1.nodes) ==> (Fixed(st'.0.decision) && st'.1.nodes[i].v.code.cert.val == Option.Some(st'.0.decision.v));
            // assert !ast'.nodes[i].v.entry.v ==> ast'.status.NullOk?;

            assert ast'.status.NullOk?;
            assert !ast.status.Fixed?;
            assert ast.status.NullOk?;
            // assert !aspec.next(ast, atrans).nodes[i].v.entry.v;

            assert ast'.nodes[i].v.entry.v == aspec.next(ast, atrans).nodes[i].v.entry.v;
          }
          assert ast'.nodes[i] == aspec.next(ast, atrans).nodes[i];
        } else {
          assert super == super';

          if super {
            assert Partition.Sub(reps, reps') by {
              reveal NodeReportsSome();
              reveal Partition.SubOver();
            }

            Partition.LessEq(reps, reps');
            assert ast.nodes[i].v.entry.Some? by {
              reveal InterpretNodes();
            }

            assert ast'.nodes[i].v.entry.Some?;
            assert node.code.cert.val == node'.code.cert.val;
            assert ast'.nodes[i] == ast.nodes[i];
          } else {
            assert ast.nodes[i].v.entry.None?;
            assert ast'.nodes[i].v.entry.None?;
            assert ast'.nodes[i] == ast.nodes[i];
          }
          assert ast'.nodes[i] == aspec.next(ast, atrans).nodes[i];
        }
      }
      assert ast'.nodes[i] == aspec.next(ast, atrans).nodes[i];
    }
    assert ast'.nodes[i] == aspec.next(ast, atrans).nodes[i];
  }

  // lemma SoundnessLocalMessageNode<Value(!new)>(st: Concrete.State, trans: Concrete.Transition, i: nat)
  //   requires i < |st.1.nodes|
  //   requires trans.1.Message?
  //   requires Invar(st)
  //   requires Concrete.New(st.0.delay, st.0.duration0).invar(st, trans)
  //   requires PartialAbstractDoneInvar(RightInterpretState(st), RightInterpretTransition(trans))
  //   ensures RightInterpretState(Concrete.New(st.0.delay, st.0.duration0).next(st, trans)).nodes[i] == LatentQuorum.New(st.0.delay).next(RightInterpretState(st), RightInterpretTransition(trans)).nodes[i]
  // {
  //   SoundnessNext(st, trans);

  //   var cspec := Concrete.New(st.0.delay, st.0.duration0);
  //   var aspec := LatentQuorum.New(st.0.delay);

  //   var st' := cspec.next(st, trans);
  //   var ast := RightInterpretState(st);
  //   var ast' := RightInterpretState(st');
  //   var atrans := RightInterpretTransition(trans);

  //   var honest := Shared.MapSome(st.1.nodes);
  //   var honest' := Shared.MapSome(st'.1.nodes);
  //   assert honest == honest';

  //   var nvotes := Right.MapNotEntryVote(st.1.nodes);
  //   var nvotes' := Right.MapNotEntryVote(st'.1.nodes);
  //   assert Partition.Sub(nvotes, nvotes') by {
  //     reveal Partition.SubOver();
  //     reveal Right.MapNotEntryVote();
  //   }
  //   Partition.LessEq(nvotes, nvotes');

  //   if Fixed(st.0.decision) {
  //     var fixed := Right.MapFixed(st.0.decision.v, st.1.nodes);
  //     var fixed' := Right.MapFixed(st'.0.decision.v, st'.1.nodes);
  //     assert fixed == fixed' by  {
  //       reveal Right.MapFixed();
  //     }
  //   }

  //   SoundnessLocalMessageStatus(st, trans);
  //   assert ast'.status == aspec.next(ast, atrans).status;

  //   assert Partition.Sub(nvotes, honest) by {
  //     reveal Partition.SubOver();
  //     reveal LatentPollFlow.MapNotEntryVote();
  //   }
  //   assert Partition.Sub(nvotes', honest') by {
  //     reveal Partition.SubOver();
  //     reveal LatentPollFlow.MapNotEntryVote();
  //   }
  //   Partition.Negate(nvotes, honest);
  //   Partition.Negate(nvotes', honest');

  //     assert ast.nodes[i].Some? == st.1.nodes[i].Some? by { reveal InterpretNodes(); }
  //     assert ast'.nodes[i].Some? == st'.1.nodes[i].Some? by { reveal InterpretNodes(); }

  //     if st.1.nodes[i].Some? {
  //       var node := st.1.nodes[i].v;
  //       var node' := st'.1.nodes[i].v;

  //       assert ast.nodes[i].v == InterpretNode(st.0.decision, st.1.nodes[i].v) by { reveal InterpretNodes(); }
  //       assert ast'.nodes[i].v == InterpretNode(st'.0.decision, st'.1.nodes[i].v) by { reveal InterpretNodes(); }

  //       if i != trans.1.dest {
  //         assert NodeReportsSome(node.code.cert.reports) == NodeReportsSome(node'.code.cert.reports) by {
  //           reveal NodeReportsSome();
  //         }
  //         assert ast'.nodes[i] == ast.nodes[i] by {
  //           reveal InterpretNodes();
  //         }
  //       } else {
  //         var node := st.1.nodes[trans.1.dest].v;
  //         var node' := st'.1.nodes[trans.1.dest].v;

  //         var reps := Shared.ViewCertPartition(node.code.cert);
  //         var reps' := Shared.ViewCertPartition(node'.code.cert);

  //         var super := Shared.CheckViewCertNoProofs(node.code.cert);
  //         var super' := Shared.CheckViewCertNoProofs(node'.code.cert);

  //         assert Partition.Sub(reps, reps') by {
  //           reveal Partition.SubOver();
  //           reveal Shared.ViewCertPartition();
  //         }
  //         Partition.LessEq(reps, reps');

  //         assert NodeInvar(st, node) by {
  //           reveal NodesInvar();
  //         }
  //         assert NodeInvar(st', node') by {
  //           reveal NodesInvar();
  //         }

  //         if trans.1.hasq.Some? {
  //           assert Quorum.Supermajority(|reps'|, Partition.Count(reps'));

  //           var timeouts := LatentPollFlow.MapTimedOut(st.1.nodes);
  //           var timeouts' := LatentPollFlow.MapTimedOut(st'.1.nodes);
  //           assert Quorum.Majority(Partition.Count(honest), Partition.Count(timeouts)) by {
  //             assert NodeInvar(st', st'.1.nodes[trans.1.dest].v) by {
  //               reveal NodesInvar();
  //             }

  //             var reps' := Shared.ViewCertPartition(st'.1.nodes[trans.1.dest].v.code.cert);
  //             assert Quorum.Supermajority(|reps'|, Partition.Count(reps'));

  //             var rh' := Partition.And(reps', honest);
  //             Partition.SubAllN(reps');
  //             Partition.SubAllN(honest);
  //             Partition.Multiply(reps', honest, Partition.AllN(|reps'|));
  //             assert Quorum.Majority(Partition.Count(honest), Partition.Count(rh'));

  //             assert Partition.Sub(rh', timeouts) by {
  //               assert NodeReportsInvar(st);

  //               forall i: nat | i < |rh'| && rh'[i]
  //                 ensures timeouts[i]
  //               {
  //                 reveal Partition.And();
  //                 assert reps'[i];
  //                 assert honest[i];

  //                 reveal LatentPollFlow.MapTimedOut();
  //                 reveal Shared.ViewCertPartition();

  //                 assert NodeReportInvar(st, st.1.nodes[trans.1.dest].v, i) by {
  //                   reveal NodeReportsInvar();
  //                 }
  //               }

  //               reveal Partition.SubOver();
  //             }
  //             Partition.LessEq(rh', timeouts);
  //           }

  //           assert !super && super';

  //           assert ast.nodes[i].v.entry.None?;
  //           assert ast'.nodes[i].v.entry.Some?;
  //           assert aspec.next(ast, atrans).nodes[i].v.entry.Some?;

  //           assert ast'.reg == aspec.next(ast, atrans).reg;

  //           if ast'.nodes[i].v.entry.v.AuthEntry? {
  //             if !Fixed(st'.0.decision) {
  //               assert false;
  //             }
  //             assert Fixed(st'.0.decision);
  //             var cert' := st'.1.nodes[trans.1.dest].v.code.cert;
  //             assert cert'.val == Option.Some(st'.0.decision.v);

  //             assert NodeInvar(st', st'.1.nodes[trans.1.dest].v) by {
  //               reveal NodesInvar();
  //             }
  //             assert ExistsReportEntryInCert(cert');
  //             reveal ExistsReportEntryInCert();
  //             var src: nat :| src < |cert'.reports| && cert'.reports[src].Some? && cert'.reports[src].v.ReportEntry?;
  //             Shared.LatestClaimEntry(cert'.val.v, cert'.reports, src);

  //             assert Shared.LatestClaim(cert').AuthEntry?;
  //             assert LatentPollFlow.AbstractEntry(Shared.LatestClaim(cert')).AuthEntry?;
  //             assert atrans.entry == trans.1.hasq.v;
  //             assert atrans.entry.AuthEntry?;
  //             assert ast.reg.Some?;
  //             assert aspec.next(ast, atrans).nodes[i].v.entry.v.AuthEntry?;
  //             assert aspec.next(ast, atrans).nodes[i].v.entry.v.val == ast'.nodes[i].v.entry.v.val;
  //             assert ast'.nodes[i].v.entry == aspec.next(ast, atrans).nodes[i].v.entry;
  //           } else if ast'.nodes[i].v.entry.v.AuthOld? {
  //             assert ast'.nodes[i].v.entry == aspec.next(ast, atrans).nodes[i].v.entry;
  //           } else {
  //             if ast.reg.Some? {
  //               assert Fixed(st'.0.decision);
  //               assert node'.code.cert.val != Option.Some(st'.0.decision.v);

  //               if ast.status.Fixed? {
  //                 assert ast'.status.Fixed?;
  //                 assert Fixed(st'.0.decision);
  //                 var fixed' := Right.MapFixed(st'.0.decision.v, st'.1.nodes);
  //                 assert Quorum.Supermajority(|reps'|, Partition.Count(reps'));
  //                 assert Quorum.Majority(Partition.Count(honest'), Partition.Count(fixed'));
  //                 assert Quorum.Supermajority(|st'.1.nodes|, Partition.Count(honest'));
  //                 assert |reps'| == |st'.1.nodes|;

  //                 var rh' := Partition.And(reps', honest');
  //                 Partition.SubAllN(reps');
  //                 Partition.SubAllN(honest');
  //                 Partition.Multiply(reps', honest', Partition.AllN(|reps'|));
  //                 Partition.AndSub(reps', honest');
  //                 Partition.Negate(rh', reps');
  //                 Partition.Negate(rh', honest');
  //                 assert Quorum.Majority(Partition.Count(honest'), Partition.Count(rh'));

  //                 var rhf' := Partition.And(rh', fixed');
  //                 assert Partition.Sub(fixed', honest') by {
  //                   reveal Partition.SubOver();
  //                   reveal Right.MapFixed();
  //                 }
  //                 Partition.Multiply(rh', fixed', honest');
  //                 Partition.AndSub(rh', fixed');
  //                 Partition.Negate(rhf', rh');
  //                 Partition.Negate(rhf', fixed');
  //                 assert Partition.Count(rhf') > 0;

  //                 Partition.Count1(rhf');
  //                 var k: nat :| k < |rhf'| && rhf'[k];
  //                 assert honest'[k] && reps'[k] && fixed'[k] by { reveal Partition.And(); }
  //                 assert st'.1.nodes[k].Some?;
  //                 assert node'.code.cert.reports[k].Some? by { reveal Shared.ViewCertPartition(); }
  //                 assert (st'.1.nodes[k].v.code.claim.AuthEntry? || st'.1.nodes[k].v.code.claim.AuthOld?) && st'.1.nodes[k].v.code.claim.val == st'.0.decision.v by { reveal Right.MapFixed(); }

  //                 assert NodeReportInvar(st', node', k) by { reveal NodeReportsInvar(); }

  //                 assert node'.code.cert.val.Some?;
  //                 assert false;
  //               }
  //               assert !ast.status.Fixed?;

  //               if node'.code.cert.val.Some? {
  //                 assert false;
  //               }
  //               assert node'.code.cert.val.None?;
  //               assert !ast.status.Fixed?;
  //             }

  //             assert ast'.status.NullOk? == LatentPollFlow.InterpretNullOk(st'.1.nodes);

  //             // assert ast'.nodes[i].v.entry.v == (Fixed(st'.0.decision) && st'.1.nodes[i].v.code.cert.val == Option.Some(st'.0.decision.v));

  //             if Quorum.Supermajority(|reps'|, Partition.Count(reps')) && !LatentPollFlow.InterpretNullOk(st'.1.nodes) {
  //               SoundnessLocalMessageNodeHelper(st', i);
  //             }

  //             assert Quorum.Supermajority(|reps'|, Partition.Count(reps')) && !LatentPollFlow.InterpretNullOk(st'.1.nodes) ==> (Fixed(st'.0.decision) && st'.1.nodes[i].v.code.cert.val == Option.Some(st'.0.decision.v));
  //             // assert !ast'.nodes[i].v.entry.v ==> ast'.status.NullOk?;

  //             assert ast'.status.NullOk?;
  //             assert !ast.status.Fixed?;
  //             assert ast.status.NullOk?;
  //             // assert !aspec.next(ast, atrans).nodes[i].v.entry.v;

  //             assert ast'.nodes[i].v.entry.v == aspec.next(ast, atrans).nodes[i].v.entry.v;
  //           }
  //           assert ast'.nodes[i] == aspec.next(ast, atrans).nodes[i];
  //         } else {
  //           assert super == super';

  //           if super {
  //             assert Partition.Sub(reps, reps') by {
  //               reveal NodeReportsSome();
  //               reveal Partition.SubOver();
  //             }

  //             Partition.LessEq(reps, reps');
  //             assert ast.nodes[i].v.entry.Some? by {
  //               reveal InterpretNodes();
  //             }

  //             assert ast'.nodes[i].v.entry.Some?;
  //             assert node.code.cert.val == node'.code.cert.val;
  //             assert ast'.nodes[i] == ast.nodes[i];
  //           } else {
  //             assert ast.nodes[i].v.entry.None?;
  //             assert ast'.nodes[i].v.entry.None?;
  //             assert ast'.nodes[i] == ast.nodes[i];
  //           }
  //           assert ast'.nodes[i] == aspec.next(ast, atrans).nodes[i];
  //         }
  //       }
  //       assert ast'.nodes[i] == aspec.next(ast, atrans).nodes[i];
  //     }
  //     assert ast'.nodes[i] == aspec.next(ast, atrans).nodes[i];
  // }

  lemma SoundnessLocalNoop<Value(!new)>(st: Concrete.State, trans: Concrete.Transition)
    requires Invar(st)
    requires Concrete.New(st.0.delay, st.0.duration0).invar(st, trans)
    requires trans.1.Noop?
    ensures RightInterpretState(Concrete.New(st.0.delay, st.0.duration0).next(st, trans)) == LatentQuorum.New(st.0.delay).next(RightInterpretState(st), RightInterpretTransition(trans))
  {
    SoundnessNext(st, trans);

    var cspec := Concrete.New(st.0.delay, st.0.duration0);

    var st' := cspec.next(st, trans);
    var ast := RightInterpretState(st);
    var ast' := RightInterpretState(st');
    var atrans := RightInterpretTransition(trans);

    var honest := Shared.MapSome(st.1.nodes);
    var honest' := Shared.MapSome(st'.1.nodes);
    assert honest == honest';

    var timeouts := LatentPollFlow.MapTimedOut(st.1.nodes);
    var timeouts' := LatentPollFlow.MapTimedOut(st'.1.nodes);

    if !trans.1.fault {
      if trans.0.Decide? && (trans.0.decision.Provisional? || trans.0.decision.Unanimous?) {
        assert atrans.Assign?;
        assert Right.InterpretNullOk(st.1.nodes) == Right.InterpretNullOk(st'.1.nodes);

        if Fixed(st.0.decision) {
          assert Concrete.InterpretFixed(st.0.decision.v, st.1.nodes) == Concrete.InterpretFixed(st'.0.decision.v, st'.1.nodes);
        } else {

          var fixed := LatentPollFlow.MapFixed(st'.0.decision.v, st'.1.nodes);
          var lhonest := Shared.MapSome(st'.1.nodes);
          if Concrete.InterpretFixed(st'.0.decision.v, st'.1.nodes) {
            assert Quorum.Majority(Partition.Count(lhonest), Partition.Count(fixed));

            assert fixed == Partition.NoneN(|fixed|) by {
              forall i: nat | i < |fixed|
                ensures !fixed[i]
              {
                if st.1.nodes[i].Some? {
                  assert st.1.nodes[i].v.code.claim.AuthNull? by {
                    reveal RegisterAuthNull();
                  }
                }
                reveal LatentPollFlow.MapFixed();
              }
              reveal Partition.NoneN();
            }
            Partition.CountNone(fixed);
            assert false;
          }

          assert !Concrete.InterpretFixed(st'.0.decision.v, st'.1.nodes);
        }
        assert ast'.status == ast.status;
        assert ast'.nodes == ast.nodes by {
          reveal InterpretNodes();
          forall i: nat | i < |ast.nodes|
            ensures ast.nodes[i] == ast'.nodes[i]
          {
            if ast.nodes[i].Some? {
              var node := st.1.nodes[i].v;
              var node' := st'.1.nodes[i].v;
              assert node == node';
              assert NodeInvar(st, node) by {
                reveal NodesInvar();
              }
              assert ast.nodes[i] == ast'.nodes[i];
            }
          }
        }
      }
      assert RightInterpretState(Concrete.New(st.0.delay, st.0.duration0).next(st, trans)) == LatentQuorum.New(st.0.delay).next(RightInterpretState(st), RightInterpretTransition(trans));
    } else {
      assert RightInterpretTransition(trans).Noop?;
      assert ast' == ast;
      assert RightInterpretState(Concrete.New(st.0.delay, st.0.duration0).next(st, trans)) == LatentQuorum.New(st.0.delay).next(RightInterpretState(st), RightInterpretTransition(trans));
    }
  }

  lemma SoundnessLocal<Value(!new)>(st: Concrete.State, trans: Concrete.Transition)
    requires Invar(st)
    requires Concrete.New(st.0.delay, st.0.duration0).invar(st, trans)
    ensures LatentQuorum.New(st.0.delay).invar(RightInterpretState(st), RightInterpretTransition(trans))
    ensures Invar(Concrete.New(st.0.delay, st.0.duration0).next(st, trans))
    ensures RightInterpretState(Concrete.New(st.0.delay, st.0.duration0).next(st, trans)) == LatentQuorum.New(st.0.delay).next(RightInterpretState(st), RightInterpretTransition(trans))
  {
    SoundnessNext(st, trans);

    var cspec := Concrete.New(st.0.delay, st.0.duration0);
    var aspec := LatentQuorum.New(st.0.delay);

    var st' := cspec.next(st, trans);
    var ast := RightInterpretState(st);
    var ast' := RightInterpretState(st');
    var atrans := RightInterpretTransition(trans);

    var honest := Shared.MapSome(st.1.nodes);
    var honest' := Shared.MapSome(st'.1.nodes);
    assert honest == honest';

    if trans.1.Noop? {
      SoundnessLocalNoop(st, trans);
      assert ast' == aspec.next(ast, atrans);
    } else if trans.1.Stabilize? {
      assert ast' == aspec.next(ast, atrans);
    } else if trans.1.Tick? {
      assert ast' == aspec.next(ast, atrans);
    } else if trans.1.Timeout? {
      SoundnessLocalTimeout(st, trans);
      assert ast' == aspec.next(ast, atrans);
    } else if trans.1.Start? {
      SoundnessLocalStart(st, trans);
      assert ast' == aspec.next(ast, atrans);
    } else if trans.1.Claim? {
      SoundnessLocalClaim(st, trans);
      assert ast' == aspec.next(ast, atrans);
    } else if trans.1.Message? {
      SoundnessInvarMessagePartial(st, trans);
      SoundnessLocalMessage(st, trans);
      SoundnessInvarMessage(st, trans);
      assert ast' == aspec.next(ast, atrans);
    } else {
      assert ast' == aspec.next(ast, atrans);
    }

    SoundnessInvar(st, trans);
  }

  lemma SoundnessTask<Value(!new), Carrier(!new)>(less: Order.T<Carrier>, atask: LatentQuorum.Task, st: Concrete.State, st': Concrete.State, trans: Concrete.Transition, trans': Concrete.Transition, mu: Concrete.Task -> Carrier, mu': Concrete.Task -> Carrier)
    ensures Inductive.RefinesTask(RightNew<Value, Carrier>(), Concrete.New(st.0.delay, st.0.duration0), LatentQuorum.New(st.0.delay), less, atask, st, st', trans, trans', mu, mu')
  {
    var ref := RightNew<Value, Carrier>();
    var cspec := Concrete.New(st.0.delay, st.0.duration0);
    var aspec := LatentQuorum.New(st.0.delay);

    var ast := ref.interp.st(st);
    var atrans := ref.interp.trans(trans);
    var amu := ref.measure(less, atask, st, trans, mu);
    var amu' := ref.measure(less, atask, st', trans', mu');

    if Inductive.LivenessAssumptions(ref, cspec, less, st, st', trans, trans', mu, mu') {
      if atask.StabilizeF? {
        assert Inductive.MeasuresFor(cspec.fair, less, Copair.I1(Right.StabilizeF), st, trans, mu(Copair.I1(Right.StabilizeF)), mu'(Copair.I1(Right.StabilizeF)));
        assert aspec.fair(atask, ast, atrans) || ref.lessf(less)(amu', amu);
      }
      if atask.TickF? {
        assert Inductive.MeasuresFor(cspec.fair, less, Copair.I1(Right.TickF), st, trans, mu(Copair.I1(Right.TickF)), mu'(Copair.I1(Right.TickF)));
        assert aspec.fair(atask, ast, atrans) || ref.lessf(less)(amu', amu);
      }
      if atask.DoneF? {
        if LatentQuorum.Honest(ast, atask.id) && ast.phase.Active? && ast.nodes[atask.id].v.entry.None? {
          var ast' := ref.interp.st(st');
          var atrans' := ref.interp.trans(trans');

          assert Right.Honest(st.1, atask.id) by {
            reveal InterpretNodes();
          }

          assert LatentQuorum.Honest(ast, atask.id) && ast.nodes[atask.id].v == InterpretNode(st.0.decision, st.1.nodes[atask.id].v) by {
            reveal InterpretNodes();
          }
          assert LatentQuorum.Honest(ast', atask.id) && ast'.nodes[atask.id].v == InterpretNode(st'.0.decision, st'.1.nodes[atask.id].v) by {
            reveal InterpretNodes();
          }

          var rnode := st.1.nodes[atask.id].v;
          var rnode' := st'.1.nodes[atask.id].v;
          var waiting := MapWaiting(st.1.nodes, rnode);
          var waiting' := MapWaiting(st'.1.nodes, rnode');
          var pick := Seq.Find(waiting);
          var pick' := Seq.Find(waiting');
          
          assert NodeInvar(st, rnode) by {
            reveal NodesInvar();
          }

          var honest := Shared.MapSome(st.1.nodes);
          var active := Right.MapActive(st.1.nodes);
          assert honest == active;

          var task := Copair.I1(Right.MessageF(dest := atask.id, src := pick));
          assert Inductive.MeasuresFor(cspec.fair, less, task, st, trans, mu(task), mu'(task));
          if Partition.Count(waiting) == 0 {
            var reps := Shared.ViewCertPartition(rnode.code.cert);
            assert Quorum.Supermajority(|st.1.nodes|, Partition.Count(honest));
            reveal Shared.ViewCertPartition();
            if !Partition.SubOver(honest, reps) {
              reveal Partition.SubOver();
              var k: nat :| k < |honest| && honest[k] && !reps[k];
              reveal MapWaiting();
              assert waiting[k];
              Partition.CountNone(waiting);
              reveal Partition.Count();
              reveal Partition.NoneN();
              assert false;
            }
            assert Partition.SubOver(honest, reps);
            Partition.LessEq(honest, reps);
            assert Quorum.Supermajority(|rnode.code.cert.reports|, Partition.Count(reps));
            assert Shared.CheckViewCertNoProofs(rnode.code.cert);
            assert ast.nodes[atask.id].v.entry.Some?;
            assert aspec.fair(atask, ast, atrans);
          } else {
            Partition.Count1(waiting);
            var pending: nat :| pending < |waiting| && waiting[pending];
            Seq.FindFirstTrueAt(waiting, pending);
            assert pick <= pending && waiting[pick];

            assert Right.FairMessage(task.1, st.1, trans.1) by {
                reveal InterpretNodes();
                reveal MapWaiting();
                assert st.1.nodes[task.1.src].Some?;
                reveal Right.MapActive();
                assert honest[task.1.src] == active[task.1.src];
                assert !LatentPollFlow.VacuousMismatch(st.1.nodes[task.1.src].v, st.1.nodes[task.1.dest].v) by {
                  reveal NodeVacuousMatchInvar();
                }
            }

            if cspec.fair(task, st, trans) {
              reveal MapWaiting();

              assert trans.1.Message?;
              
              assert Right.Honest(st.1, trans.1.src);
              assert st.1.nodes[trans.1.src].v.code.phase.Late?;
              if trans.1.slot.AuthEntry? || trans.1.slot.AuthOld? {
                assert (|trans.1.slot.proof| == |st.1.nodes|);
                assert Shared.CheckProof(trans.1.slot.proof);
              }

              assert rnode'.code == Impl.Run(rnode.code, Right.AsReceive(st.1, trans.1)).0;

              assert rnode.code.cert.reports[pick].None?;
              if trans.1.slot.AuthEntry? || trans.1.slot.AuthOld? {
                if trans.1.slot.AuthEntry? {
                  assert rnode'.code.cert.reports[pick].Some?;
                } else {
                  assert LatentPollFlow.EntryAccepted(st.1, trans.1);
                  assert rnode'.code.cert.reports[pick].Some?;
                }
              } else {
                assert rnode'.code.cert.reports[pick].Some?;
              }

              assert !waiting'[pick];
              assert waiting != waiting';
            }            

            if waiting == waiting' {
              assert !cspec.fair(task, st, trans);
              assert pick == pick';
              assert cspec.fair(task, st, trans) || less(mu'(task), mu(task));
              assert ref.lessf(less)(amu', amu);
              assert aspec.fair(atask, ast, atrans) || ref.lessf(less)(amu', amu);
            } else {
              reveal Partition.SubOver();
              reveal MapWaiting();
              Partition.Less(waiting', waiting);
              assert Partition.Count(waiting') < Partition.Count(waiting);
              assert aspec.fair(atask, ast, atrans) || ref.lessf(less)(amu', amu);
            }
          }
        } else {
          reveal InterpretNodes();
          assert aspec.fair(atask, ast, atrans) || ref.lessf(less)(amu', amu);
        }
      }
    }
  }

  lemma RightSoundness<Value(!new), Carrier(!new)>(delay: nat, duration0: nat)
    ensures Inductive.Refines(RightNew<Value, Carrier>(), Concrete.New(delay, duration0), LatentQuorum.New(delay))
  {
    reveal Inductive.Refines();

    var ref := RightNew<Value, Carrier>();
    var cspec := Concrete.New(delay, duration0);
    var aspec := LatentQuorum.New(delay);

    assert (forall less :: Order.WellFounded(less) ==> Order.WellFounded(ref.lessf(less)));

    forall st
      ensures Inductive.RefinesInit(Inductive.SafeCore(ref), cspec, aspec, st)
    {
      if cspec.init(st) {
        SoundnessInit(st);
      }
    }

    forall st, trans
      ensures Inductive.RefinesLocal(Inductive.SafeCore(ref), cspec, aspec, st, trans)
    {
      if Invar(st) && cspec.invar(st, trans) {
        SoundnessLocal(st, trans);
      }
    }

    forall less, atask, st, st', trans, trans', mu, mu'
      ensures Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu')
    {
      if Inductive.LivenessAssumptions(ref, cspec, less, st, st', trans, trans', mu, mu') {
        SoundnessTask<Value, Carrier>(less, atask, st, st', trans, trans', mu, mu');
      }
    }
  }

  lemma Soundness<Value(!new), Carrier(!new)>(delay: nat, duration0: nat)
    ensures Inductive.Refines(New<Value, Carrier>(), Concrete.New(delay, duration0), Abstract.New(delay, duration0))
  {
    reveal Inductive.Refines();

    var ref := New<Value, Carrier>();
    var rref := RightNew<Value, Carrier>();
    var cspec := Concrete.New(delay, duration0);
    var rspec := LatentQuorum.New(delay);
    var aspec := Abstract.New(delay, duration0);

    RightSoundness<Value, Carrier>(delay, duration0);

    assert (forall less :: Order.WellFounded(less) ==> Order.WellFounded(ref.lessf(less)));

    forall st
      ensures Inductive.RefinesInit(Inductive.SafeCore(ref), cspec, aspec, st)
    {
      if cspec.init(st) {
        assert Abstract.HonestMatch(ref.interp.st(st)) by {
          reveal InterpretNodes();
          reveal Concrete.HonestMatch();
          reveal Abstract.HonestMatch();

          assert |ref.interp.st(st).0.nodes| == |ref.interp.st(st).1.nodes|;

          forall i: nat | i < |ref.interp.st(st).0.nodes|
            ensures ref.interp.st(st).0.nodes[i].Some? == ref.interp.st(st).1.nodes[i].Some?
          {
            assert st.0.nodes[i].Some? == st.1.nodes[i].Some?;
            assert st.0.nodes[i].Some? == ref.interp.st(st).0.nodes[i].Some?;
            assert st.1.nodes[i].Some? == ref.interp.st(st).1.nodes[i].Some?;
          }
        }
      }

      assert Inductive.RefinesInit(Inductive.SafeCore(rref), cspec, rspec, st);
    }

    forall st, trans
      ensures Inductive.RefinesLocal(Inductive.SafeCore(ref), cspec, aspec, st, trans)
    {
      if Concrete.TransInvar(trans) {
        assert Abstract.TransInvar(ref.interp.trans(trans));
      }
      assert Inductive.RefinesLocal(Inductive.SafeCore(rref), cspec, rspec, st, trans);
    }

    forall less, atask, st, st', trans, trans', mu, mu'
      ensures Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu')
    {
      if atask.I1? {
        assert Inductive.RefinesTask(rref, cspec, rspec, less, atask.1, st, st', trans, trans', mu, mu');
      } else {
        var task := Copair.I0(atask.0);
        var trigger := Inductive.MeasuresFor(cspec.fair, less, task, st, trans, mu(task), mu'(task));
        if trigger {
          assert trigger;
        }
      }
    }
  }
}
