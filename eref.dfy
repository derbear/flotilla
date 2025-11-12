include "std.dfy"
include "api.dfy"
include "net.dfy"
include "spec.dfy"
include "pbft.dfy"
include "label.dfy"
include "principle.dfy"
include "measure.dfy"

include "eref.h.dfy"

module EphemeralPollImplementation {
  import Fn = Function

  import BaseSpec = SimpleSpec
  import Decor = Decoration

  import Base = ConcreteEphemeralPollBase
  import Concrete = ConcreteEphemeralPoll
  import Abstract = EphemeralQuorum

  import Spec2 = EphemeralPollFlow
  import Refinement12 = EphemeralToFlow
  import Refinement23 = EphemeralFromFlow

  import Inductive = SimpleInductive

  import NetD = DecoratedNetwork

  import Shared = SharedCode

  import Package = EphemeralPollPackage
  import Encapsulate

  lemma Refines<Value(!new), Sig(!new,00), Carrier(!new)>(sign: Concrete.Signer, delay: nat, duration0: nat)
    ensures Package.Sound<Value, Sig, Carrier, (nat, Carrier)>(sign, delay, duration0)
  {
    var ref12 := Refinement12.New<Value, Sig, Carrier>(delay, duration0);
    var ref23 := Refinement23.New();

    var spec1 := Concrete.New(sign, delay, duration0);
    var spec2 := Spec2.New(delay, duration0);
    var spec3 := Abstract.New(delay, duration0);

    Refinement12.Soundness<Value, Sig, Carrier>(delay, duration0, sign);
    assert Inductive.Refines(ref12, spec1, spec2);

    Refinement23.Soundness<Value, Carrier>(delay, duration0);
    assert Inductive.Refines(ref23, spec2, spec3);

    var ref := Inductive.Compose(ref12, ref23);

    assert Package.Init(sign, delay, duration0, ref.interp.st) by {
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
    Inductive.Congruence(ref, ref', spec1, spec3);
    assert Inductive.Refines(ref', spec1, spec3);

    forall st, ast | Concrete.New(sign, delay, duration0).init(st) && ast == ref'.interp.st(st)
      ensures Package.MatchSome(st, ast)
    {
      reveal Refinement12.InterpretNodes();
      reveal Refinement23.InterpretNodes();
      reveal Shared.MatchSome();
    }
  }
}

module EphemeralPollFlow {
  import Option
  import Seq
  import Set
  import Fn = Function

  import Quorum
  import Partition

  import Spec = SimpleSpec

  import API

  import ConcreteEphemeralPoll

  import Impl = ByzantineEphemeralVotingRoundImplementation
  import Shared = SharedCode
    

  type Vote<Value> = Shared.Vote<Value, ()>
  datatype Node<T> = Node(code: Impl.Node<T,()>, sendt: nat)

  datatype State<T> = State(
    delay: nat,
    duration0: nat,
    view: nat,
    time: nat,
    stable: bool,
    nodes: seq<Option.T<Node>>)
  
  function RawNode<Value>(node: Node) : Impl.Node<Value, ()> {
    node.code
  }

  ghost predicate NodeInit(peers: nat, duration0: nat, node: Node, view: nat) {
    && Impl.NodeConfigAtView(peers, duration0, RawNode(node), view)
    && (node.sendt == 0)
  }

  ghost function Init(delay: nat, duration0: nat) : State -> bool {
    (st: State) => InitHelper(delay, duration0, st)
  }

  ghost predicate InitHelper(delay: nat, duration0: nat, st: State) {
    var honest := Shared.MapSome(st.nodes);
    && Quorum.Supermajority(|honest|, Partition.Count(honest))

    && !st.stable
    && st.time == 0

    && st.delay == delay
    && st.duration0 == duration0
    && (st.duration0 > 0)

    && (forall i:nat | Honest(st, i) :: NodeInit(|st.nodes|, duration0, st.nodes[i].v, st.view))
  }

  ghost function SendtOf(node: Node) : nat {
    node.sendt
  }

  ghost function {:opaque} InterpretSendtSeq(nodes: seq<Option.T<Node>>) : (sendt: seq<nat>)
    ensures |nodes| == |sendt|
  {
    seq(|nodes|, (i: nat) requires i < |nodes| => if nodes[i].None? then 0 else SendtOf(nodes[i].v))
  }

  ghost predicate TimelyVoted(st: State) {
    var sendt := InterpretSendtSeq(st.nodes);
    var imax := Seq.FindMax(sendt);
    var max := if imax < |sendt| then sendt[imax] else 0; // note: if 0 then irrelevant
    && st.stable
    && QuorumClaim(st.nodes).Some?
    && AllNodesSentVal(st.nodes, QuorumClaim(st.nodes).v)
    && st.time <= max + (st.delay + 1)
  }

  datatype Transition<T> =
    | Noop(reg: Option.T, timely: bool, deadline: Option.T<nat>)
    | Stabilize(reg: Option.T, waiting: bool, time: nat)
    | Tick(reg: Option.T)
    | Timeout(reg: Option.T, dest: nat, time: nat, hasq: bool, deadline: Option.T<nat>, deadlineq: Option.T<nat>, timely: bool)
    | Start(reg: Option.T, dest: nat, timely: bool, deadline: Option.T<nat>)
    | Claim(reg: Option.T, dest: nat, val: T, hasq: bool, allq: bool, deadline: Option.T<nat>, deadlineq: Option.T<nat>, timely: bool)
    | EarlyTimeout(reg: Option.T, dest: nat, hasq: bool, deadline: Option.T<nat>, deadlineq: Option.T<nat>, timely: bool)
    | Message(reg: Option.T, dest: nat, src: nat, val: T, newpf: bool, hasq: bool, allq: bool, timely: bool, deadline: Option.T<nat>)

  predicate Honest(st: State, id: nat) {
    && id < |st.nodes|
    && st.nodes[id].Some?
  }

  ghost function AsReceive(st:State, trans:Transition) : API.Receive<Impl.Message, Impl.Argument, ()>
    requires !trans.Noop?
    requires !trans.Stabilize?
    requires !trans.Tick?
    requires (trans.Message? && Honest(st, trans.src)) ==> st.nodes[trans.src].v.code.claim.Some?
  {
    if trans.Timeout? then
      API.Timeout(trans.time)
    else if trans.Start? then
      API.Call(Impl.Start)
    else if trans.Claim? then
      API.Call(Impl.Claim(trans.val))
    else if trans.EarlyTimeout? then
      API.Call(Impl.EarlyTimeout)
    else
      assert trans.Message?;
      API.Message(trans.src, Impl.Message(trans.val), ())
  }

  ghost function NodeNext(st: State, trans: Transition) : Option.T<Node>
    requires !trans.Noop?
    requires !trans.Stabilize?
    requires !trans.Tick?
  {
    if !Honest(st, trans.dest) then
      Option.None
    else if trans.Message? && Honest(st, trans.src) && st.nodes[trans.src].v.code.claim.None? then
      st.nodes[trans.dest]
    else
      var wrap := st.nodes[trans.dest].v;
      var node := wrap.code;
      var recv := AsReceive(st, trans);
      var info := Impl.NodeInfo(node, recv);
      var node' := Impl.Run(node, recv).0;
      var wrap' := if info.Some? && info.v.NewClaim? then wrap.(code := node', sendt := st.time) else wrap.(code := node');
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
    else if trans.Message? && Honest(st, trans.src) && st.nodes[trans.src].v.code.claim.None? then
      st
    else
      var wrap := st.nodes[trans.dest].v;
      var node := wrap.code;
      var recv := AsReceive(st, trans);
      var info := Impl.NodeInfo(node, recv);
      var node' := Impl.Run(node, recv).0;
      var wrap' := if info.Some? && info.v.NewClaim? then wrap.(code := node', sendt := st.time) else wrap.(code := node');
      st.(nodes := st.nodes[trans.dest := Option.Some(wrap')])
  }

  ghost predicate TimelyPending(delay: nat, st: State, src: nat, dest: nat) {
    && Honest(st, dest)
    && Honest(st, src)
    && st.nodes[src].v.code.claim.Some?
    && st.nodes[src].v.sendt + delay < st.time
    && src < |st.nodes[dest].v.code.votes|
  }

  ghost predicate AllTimelyPendingComplete(delay: nat, st: State) {
    forall src: nat, dest: nat {:trigger TimelyPending(delay, st, src, dest)} | TimelyPending(delay, st, src, dest) :: st.nodes[dest].v.code.votes[src].Some?
  }

  ghost function {:opaque} VoteMatches<Value, Sig>(votes: seq<Option.T<Shared.Vote>>, val: Value) : (res: seq<bool>)
    ensures |votes| == |res|
  {
    seq(|votes|, (i: nat) requires i < |votes| => votes[i].Some? && votes[i].v.cand == val)
  }

  ghost predicate DoneVal<Value>(node: Node, val: Value) {
    var matches := VoteMatches(node.code.votes, val);
    Quorum.Supermajority(|node.code.votes|, Partition.Count(matches))
  }

  ghost function {:opaque} MapDoneVal<Value>(nodes: seq<Option.T<Node>>, val: Value) : (res: seq<bool>)
    ensures |nodes| == |res|
  {
    seq(|nodes|, (i: nat) requires i < |nodes| => nodes[i].Some? && DoneVal(nodes[i].v, val))
  }

  ghost predicate MessageOk(st: State, trans: Transition) {
    var st' := Next(st, trans);
    var honest := Shared.MapSome(st'.nodes);
    var allq := trans.Message? && trans.newpf && (honest == MapDoneVal(st'.nodes, trans.val));
    var hasq := trans.Message? && trans.newpf && Quorum.Majority(Partition.Count(honest), Partition.Count(MapDoneVal(st'.nodes, trans.val)));

    && (trans.Message? ==> (trans.hasq == hasq))
    && (trans.Message? ==> (trans.allq == allq))
    && (
      if trans.Message? && Honest(st, trans.dest) then
        var node := st.nodes[trans.dest].v.code;
        var node' := st'.nodes[trans.dest].v.code;

        var proof := Shared.MakeProof(node.votes, trans.val);
        var proof' := Shared.MakeProof(node'.votes, trans.val);

        && (Honest(st, trans.src) ==> st.nodes[trans.src].v.code.claim.Some? && (trans.val == st.nodes[trans.src].v.code.claim.v))

        && (trans.newpf == (!Shared.CheckProof(proof) && Shared.CheckProof(proof')))
      else
        (trans.Message? ==> !trans.newpf))
  }

  ghost predicate NextPhase(duration: nat, st: State, trans: Transition) {
    if trans.Claim? || trans.Timeout? then
      var st' := Next(st, trans);
      // trans.nextphase == ComputePhase(st'.nodes) // TODO
      true
    else
      true
  }

  function SendTimeOf(node:Node) : nat {
    node.sendt
  }

  ghost function AsCodeSeq<T>(nodes: seq<Option.T<Node>>) : seq<Option.T<Impl.Node<T,()>>> {
    seq(|nodes|, (i: nat) requires i < |nodes| => if nodes[i].Some? then Option.Some(nodes[i].v.code) else Option.None)
  }

  ghost function {:opaque} MapEqVal<Value>(nodes: seq<Option.T<Node>>, val: Value) : (part: Partition.T)
    ensures |part| == |nodes|
  {
    seq(|nodes|, (i: nat) requires i < |nodes| => nodes[i].Some? && nodes[i].v.code.claim == Option.Some(val))
  }

  predicate {:opaque} AllNodesSent(nodes: seq<Option.T<Node>>) {
    forall i: nat | i < |nodes| && nodes[i].Some? :: nodes[i].v.code.claim.Some?
  }

  ghost predicate {:opaque} AllNodesSentVal<Value>(nodes: seq<Option.T<Node>>, val: Value) {
    forall i: nat | i < |nodes| && nodes[i].Some? :: nodes[i].v.code.claim == Option.Some(val)
  }

  predicate NoVote(nodes: seq<Option.T<Node>>, id: nat) {
    && id < |nodes|
    && nodes[id].Some?
    && nodes[id].v.code.phase.Late?
    && nodes[id].v.code.claim.None?
  }

  ghost function {:opaque} MapTimedOut(nodes: seq<Option.T<Node>>) : (part: Partition.T)
    ensures |part| == |nodes|
  {
    seq(|nodes|, (i: nat) requires i < |nodes| => NoVote(nodes, i))
  }

  ghost predicate TimeoutqOk(st: State, trans: Transition) {
    if trans.Timeout? || trans.EarlyTimeout? then
      var st' := Next(st, trans);
      
      var honest := Shared.MapSome(st'.nodes);
      var nvpart := MapTimedOut(st'.nodes);

      var hasq := Quorum.Majority(Partition.Count(honest), Partition.Count(nvpart));

      var newset := Honest(st, trans.dest) && (trans.Timeout? ==> st.nodes[trans.dest].v.code.claim.None?) && !st.nodes[trans.dest].v.code.phase.Late?;

      && trans.hasq == (newset && hasq)
    else
      true
  }

  ghost predicate ClaimqOk(st: State, trans: Transition) {
    if trans.Claim? then
      var st' := Next(st, trans);

      var honest := Shared.MapSome(st'.nodes);
      var eqpart := MapEqVal(st'.nodes, trans.val);

      var hasq := Quorum.Majority(Partition.Count(honest), Partition.Count(eqpart));
      var allq := AllNodesSentVal(st'.nodes, trans.val);

      var newset := Honest(st, trans.dest) && st.nodes[trans.dest].v.code.claim.None? && !st.nodes[trans.dest].v.code.phase.Late?;

      && (trans.hasq == (newset && hasq))
      && (trans.allq == (newset && hasq && allq))
    else
      true
  }

  ghost predicate QuorumMatcher(nodes: seq<Option.T<Node>>, id: nat) {
    var honest := Shared.MapSome(nodes);
    && id < |nodes|
    && nodes[id].Some?
    && nodes[id].v.code.claim.Some?
    && Quorum.Majority(Partition.Count(honest), Partition.Count(MapEqVal(nodes, nodes[id].v.code.claim.v)))
  }

  ghost function {:opaque} QuorumMatches(nodes: seq<Option.T<Node>>) : (res: seq<bool>)
    ensures |nodes| == |res|
  {
    seq(|nodes|, (i: nat) => QuorumMatcher(nodes, i))
  }

  ghost function QuorumClaim(nodes: seq<Option.T<Node>>) : Option.T {
    var matches := QuorumMatches(nodes);
    var id := Seq.Find(matches);
    if id < |nodes| && QuorumMatcher(nodes, id) then
      nodes[id].v.code.claim
    else
      Option.None
  }

  ghost predicate RegOk(st: State, trans: Transition) {
    trans.reg == QuorumClaim(st.nodes)
  }

  ghost function {:opaque} WaitingNodeIDs(nodes: seq<Option.T<Node>>) : set<nat> {
    set i: nat | i < |nodes| && nodes[i].Some? && !nodes[i].v.code.phase.Late?
  }

  ghost function {:opaque} NodeClocks(nodes: seq<Option.T<Node>>, ids: set<nat>) : set<nat> {
    set id | id in ids && id < |nodes| && nodes[id].Some? && !nodes[id].v.code.phase.Late? :: nodes[id].v.code.phase.clock
  }

  ghost function EarliestClock(nodes: seq<Option.T<Node>>) : nat {
    var clocks := NodeClocks(nodes, WaitingNodeIDs(nodes));
    if |clocks| == 0 then
      0
    else
      Set.PickMin(clocks)
  }

  ghost predicate {:opaque} Unblocked(nodes: seq<Option.T<Node>>) {
    && (forall i: nat | i < |nodes| && nodes[i].Some? :: !nodes[i].v.code.phase.Late?)
  }

  ghost predicate DeadlineOk(st: State, trans: Transition) {
    var st' := Next(st, trans);
    var deadline := if Unblocked(st'.nodes) then Option.Some(EarliestClock(st'.nodes)) else Option.None;
    var deadlineq := if Unblocked(st.nodes) then Option.Some(EarliestClock(st.nodes)) else Option.None;
    && ((trans.Noop? || trans.Start? || trans.Message? || trans.Timeout? || trans.EarlyTimeout? || trans.Claim?) ==> (trans.deadline == deadline))
    && ((trans.Timeout? || trans.EarlyTimeout? || trans.Claim?) ==> (trans.deadlineq == deadlineq))
  }

  ghost predicate TimeoutBound(st: State, trans: Transition) {
    && trans.Timeout?
    && Honest(st, trans.dest)
    && !st.nodes[trans.dest].v.code.phase.Late?
    ==> 
    trans.time <= st.time
  }

  ghost predicate TimelyVotedOk(st: State, trans: Transition) {
    || trans.Noop?
    || trans.Timeout?
    || trans.Start?
    || trans.Claim?
    || trans.EarlyTimeout?
    || trans.Message?
    ==>
    (trans.timely == TimelyVoted(st))
  }

  ghost predicate WaitingOk(st: State, trans: Transition) {
    true
    // var st' := Next(st, trans);
    // var sendt := InterpretSendtSeq(st.nodes);
    // var imax := Seq.FindMax(sendt);
    // var max := if imax < |sendt| then sendt[imax] else 0; // note: if 0 then irrelevant
    // // && (trans.Stabilize? && (QuorumClaim(st.nodes).None? || !AllNodesSentVal(st.nodes, QuorumClaim(st.nodes).v)) && Unblocked(st'.nodes) ==> trans.waiting && (trans.time == EarliestClock(st'.nodes) + st.duration))
    // var duration := Shared.NewViewDuration(peers := |st.nodes|, duration0 := st.duration0, view := st.view);
    // && (trans.Stabilize? && Unblocked(st'.nodes) ==> trans.waiting && (trans.time == EarliestClock(st'.nodes) + duration))
    // // && (trans.Stabilize? && QuorumClaim(st.nodes).Some? && AllNodesSentVal(st.nodes, QuorumClaim(st.nodes).v) && st.time < max + (st.delay + 1) ==> !trans.waiting && (trans.time == max + (st.delay + 1)))
    // && (trans.Stabilize? && !Unblocked(st'.nodes) && QuorumClaim(st.nodes).Some? && AllNodesSentVal(st.nodes, QuorumClaim(st.nodes).v) && st.time < max + (st.delay + 1) ==> !trans.waiting && (trans.time == max + (st.delay + 1)))
  }

  ghost predicate {:opaque} EarlyTimeoutOk(st: State, trans: Transition) {
    trans.EarlyTimeout? ==>
      exists i: nat | Honest(st, i) :: st.nodes[i].v.code.phase.Late?
  }

  ghost predicate InvarHelper(delay: nat, duration0: nat, st: State, trans: Transition) {
    && st.delay == delay
    && st.duration0 == duration0

    && ((st.stable && trans.Tick?) ==> AllTimelyPendingComplete(delay, st))
    && (trans.Timeout? ==> trans.time <= st.time)
    && EarlyTimeoutOk(st, trans)
    && TimeoutBound(st, trans)
    && DeadlineOk(st, trans)
    && RegOk(st, trans)
    && MessageOk(st, trans)
    && ClaimqOk(st, trans)
    && TimeoutqOk(st, trans)
    && TimelyVotedOk(st, trans)
    && WaitingOk(st, trans)
  }

  ghost function Invar(delay: nat, duration0: nat) : (State, Transition) -> bool {
    (st: State, trans: Transition) => InvarHelper(delay, duration0, st, trans)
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
    && st.nodes[task.src].v.code.claim.Some?
    && task.src < |st.nodes[task.dest].v.code.votes|
    && st.nodes[task.dest].v.code.votes[task.src].None?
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
    Spec.T(init := Init(delay, duration0), next := Next, invar := Invar(delay, duration0), fair := Fair)
  }
}

module EphemeralToFlow {
  import Fn = Function
  import Set
  import Seq
  import Option

  import Quorum
  import Partition

  import Inductive = SimpleInductive
  import Order
  import Abstraction = SimpleSpecAbstraction

  import API
  import Concrete = ConcreteEphemeralPoll
  import Abstract = EphemeralPollFlow
  import Net = Network
  import Impl = ByzantineEphemeralVotingRoundImplementation
  import Shared = SharedCode

  ghost function InterpretVote<T,Sig>(vote: Shared.Vote) : Shared.Vote<T,()> {
    Shared.Vote(cand := vote.cand, sig := ())
  }

  ghost function {:opaque} InterpretVotes<T,Sig>(votes: seq<Option.T<Shared.Vote>>) : (nvotes: seq<Option.T<Shared.Vote<T,()>>>)
    ensures |votes| == |nvotes|
  {
    seq(|votes|, (i: nat) requires i < |votes| => if votes[i].Some? then Option.Some(Shared.Vote(cand := votes[i].v.cand, sig := ())) else Option.None)
  }

  function MessageFrom(i: nat) : Net.MessageEvent -> bool {
    (evt: Net.MessageEvent) => evt.src == i
  }

  function MessageFromAnd(src: nat, pred: Net.MessageEvent -> bool) : Net.MessageEvent -> bool {
    (evt: Net.MessageEvent) => MessageFrom(src)(evt) && pred(evt)
  }

  ghost function {:opaque} MessagesBetweenCreatedSet(msgs: set<Net.MessageEvent>, src: nat, dest: nat) : set<nat> {
    set evt | evt in msgs && evt.src == src && evt.dest == dest :: evt.created
  }

  ghost function InterpretSendTimeFor(pendingm:set<Net.MessageEvent>, i:nat) : nat {
    var earliest := Concrete.EarliestMessageFrom(pendingm, i);
    if earliest.Some? then earliest.v else 0
  }

  ghost function InterpretNode<Value, Sig>(nodes: seq<Option.T<Concrete.Node>>, pendingm: set<Concrete.MessageEvent>, i: nat) : Option.T<Abstract.Node<Value>> {
    if i < |nodes| && nodes[i].Some? then
      var node := nodes[i].v;
      var code := Impl.Node(duration0 := node.duration0, view := node.view, phase := node.phase, claim := node.claim, votes := InterpretVotes(node.votes));
      var sendt := InterpretSendTimeFor(pendingm, i);
      Option.Some(Abstract.Node(code := code, sendt := sendt))
    else
      Option.None
  }

  ghost function {:opaque} InterpretNodes(st: Concrete.State) : (nodes: seq<Option.T<Abstract.Node>>)
    ensures |st.nodes| == |nodes|
  {
    seq(|st.nodes|, (i: nat) requires i < |st.nodes| => InterpretNode(st.nodes, st.sched.pendingm, i))
  }

  ghost function {:opaque} InterpretView(nodes: seq<Option.T<Concrete.Node>>) : nat {
    var honest := Shared.MapSome(nodes);
    var idx := Seq.Find(honest);
    if idx < |honest| then
      nodes[idx].v.view
    else
      0
  }

  ghost function InterpretState(duration0: nat) : Concrete.State -> Abstract.State {
    (st: Concrete.State) =>
      Abstract.State(
        delay := st.sched.delay, 
        duration0 := duration0,
        view := InterpretView(st.nodes),
        time := st.sched.time,
        stable := st.sched.stable,
        nodes := InterpretNodes(st))
  }
  
  ghost function InterpretTransition<Value, Sig>(trans: Concrete.Transition) : Abstract.Transition {
    if trans.Noop? then
      Abstract.Noop(trans.reg, trans.timely, trans.deadline)
    else if trans.Stabilize? then
      Abstract.Stabilize(trans.reg, trans.waiting, trans.time)
    else if trans.Tick? then
      Abstract.Tick(trans.reg)
    else if trans.Call? then
      if trans.arg.Start? then
        Abstract.Start(trans.reg, trans.dest, trans.timely, trans.deadline)
      else if trans.arg.Claim? then
        Abstract.Claim(trans.reg, trans.dest, trans.arg.val, trans.hasq, trans.allq, trans.deadline, trans.deadlineq, trans.timely)
      else 
        assert trans.arg.EarlyTimeout?;
        Abstract.EarlyTimeout(trans.reg, trans.dest, trans.hasq, trans.deadline, trans.deadlineq, trans.timely)
    else if trans.Message? then
      if trans.meta.Some? && trans.meta.v.Receive? then
        var proof := trans.meta.v.proof.Some?;
        Abstract.Message(trans.reg, trans.dest, trans.src, trans.msg.val, proof, trans.hasq, trans.allq, trans.timely, trans.deadline)
      else
        Abstract.Message(trans.reg, trans.dest, trans.src, trans.msg.val, false, trans.hasq, trans.allq, trans.timely, trans.deadline)
    else if trans.Timeout? then
      Abstract.Timeout(trans.reg, trans.dest, trans.time, trans.hasq, trans.deadline, trans.deadlineq, trans.timely)
    else
      assert trans.Fault?;
      Abstract.Noop(trans.reg, trans.timely, trans.deadline)
  }

  function MessageTo(i: nat) : Net.MessageEvent -> bool {
    (evt: Net.MessageEvent) => evt.dest == i
  }
  
  function MessageEventMatches<Message(==)>(dest: nat, src: nat) : Net.MessageEvent<Message> -> bool {
    MessageFromAnd(src, MessageTo(dest))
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
      if Net.Honest(st, task.src) && st.nodes[task.src].v.claim.Some? then
        var evts := MatchingMessageEvents(st.sched.pendingm, task.dest, task.src);
        if |evts| > 0 then
          mu(Net.MessageF(Set.Pick(evts)))
        else
          mu(Net.StabilizeF)
      else
        mu(Net.StabilizeF)
        // TODO might want an option type somewhere to return None values where irrelevant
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
  
  ghost predicate NodeInvar(st: Concrete.State, id: nat) {
    && Net.Honest(st, id)
    ==> 
    && |st.nodes[id].v.votes| == |st.nodes|
    && (st.nodes[id].v.claim.None? == (Concrete.MessagesFromCreatedSet(st.sched.pendingm, id) == {}))
  }

  ghost predicate {:opaque} NodesInvar<Value(!new), Sig(!new)>(st: Concrete.State) {
    forall i: nat | i < |st.nodes| :: NodeInvar(st, i)
  }

  predicate SentMessagesAreSiblings(st: Concrete.State, evt: Concrete.MessageEvent, dest: nat, sevt: Concrete.MessageEvent) {
    && (sevt in st.sched.pendingm)
    && (sevt.dest == dest)
    && (sevt.src == evt.src)
    && (sevt.created == evt.created)
  }

  ghost predicate SentMessageHasSiblingsAt<Value(!new), Sig(!new)>(st: Concrete.State, evt: Concrete.MessageEvent, dest: nat) {
    exists sevt :: SentMessagesAreSiblings(st, evt, dest, sevt)
  }

  ghost predicate {:opaque} SentMessageHasSiblings<Value(!new), Sig(!new)>(st: Concrete.State, evt: Concrete.MessageEvent) {
    (forall dest: nat | dest < |st.nodes| :: SentMessageHasSiblingsAt(st, evt, dest))
  }

  ghost predicate PendingMessageInvar<Value(!new), Sig(!new)>(st: Concrete.State, evt: Concrete.MessageEvent) {
    && evt in st.sched.pendingm
    && Net.Honest(st, evt.src)
    ==>
    && evt.dest < |st.nodes|
    && st.nodes[evt.src].v.claim.Some?
    && st.nodes[evt.src].v.claim.v == evt.msg.val
    && SentMessageHasSiblings(st, evt)
  }

  ghost predicate {:opaque} PendingMessagesInvar<Value(!new), Sig(!new)>(st: Concrete.State) {
    forall evt | evt in st.sched.pendingm :: PendingMessageInvar(st, evt)
  }

  ghost predicate DoneMessageInvar<Value, Sig>(st: Concrete.State, evt: Concrete.MessageEvent) {
    Net.Honest(st, evt.dest)
    ==>
    && evt.src < |st.nodes[evt.dest].v.votes|
    && st.nodes[evt.dest].v.votes[evt.src].Some?
  }
  
  ghost predicate {:opaque} DoneMessagesInvar<Value(!new), Sig(!new)>(st: Concrete.State) {
    forall evt | evt in st.sched.donem :: DoneMessageInvar(st, evt)
  }

  ghost predicate {:opaque} InternalInvar<Value(!new), Sig(!new)>(st: Concrete.State) {
    && (forall evt | evt in st.sched.donem :: evt in st.sched.pendingm)
    && (forall evt | evt in st.sched.pendingm :: evt.src < |st.nodes|)
  }
    
  ghost predicate {:opaque} PendingTimeoutsInvar<Value(!new), Sig(!new)>(st: Concrete.State) {
    forall evt | evt in st.sched.pendingt :: evt.created <= st.sched.time
  }

  ghost function Invar<Value(!new), Sig(!new)>(delay: nat) : Concrete.State -> bool {
    (st:Concrete.State) =>
      && st.sched.delay == delay
      && NodesInvar(st)
      && PendingMessagesInvar(st)
      && PendingTimeoutsInvar(st)
      && DoneMessagesInvar(st)
      && InternalInvar(st)
  }

  ghost function New<Value(!new), Sig(!new), Carrier(!new)>(delay: nat, duration0: nat) : Refinement {
    Inductive.Refinement(
      lessf := Fn.Identity,
      interp := Abstraction.T(InterpretState(duration0), InterpretTransition),
      measure := Measure,
      invar := Invar(delay))
  }

  lemma SoundnessInit<Value(!new), Sig(!new,00), Carrier(!new)>(delay: nat, duration0: nat, sign: Concrete.Signer, st: Concrete.State<Value, Sig>)
    requires Concrete.New(sign, delay, duration0).init(st)
    ensures Invar(delay)(st)
    ensures Abstract.Init(delay, duration0)(InterpretState(duration0)(st))
  {
    reveal InternalInvar();
    reveal PendingMessagesInvar();
    reveal PendingTimeoutsInvar();
    reveal DoneMessagesInvar();

    reveal NodesInvar();
    reveal Concrete.MessagesFromCreatedSet();

    reveal InterpretNodes();
    reveal InterpretVotes();

    var ast := InterpretState(duration0)(st);
    assert Shared.MapSome(ast.nodes) == Shared.MapSome(st.nodes);

    var honest := Shared.MapSome(st.nodes);
    assert Quorum.Supermajority(|honest|, Partition.Count(honest));
    Partition.Count1(honest);
    var i: nat :| i < |honest| && honest[i];
    Seq.FindFirstTrueAt(honest, i);
    reveal InterpretView();

    assert ast.duration0 > 0;

    reveal Impl.NodeConfig();
    reveal Impl.NodeConfigAt();

    assert Invar(delay)(st);
      
    assert Abstract.InitHelper(delay, duration0, ast);
  }

  predicate NewMessageUpdate(st: Concrete.State, trans: Concrete.Transition) {
    && trans.Call?
    && trans.arg.Claim?
    && Net.Honest(st, trans.dest)
    && !st.nodes[trans.dest].v.phase.Late?
    && st.nodes[trans.dest].v.claim.None?
  }

  lemma SoundnessClaim<Value(!new), Sig(!new,00)>(
    delay: nat,
    duration0: nat,
    sign: Concrete.Signer,
    st: Concrete.State<Value, Sig>,
    trans: Concrete.Transition<Value, Sig>)

    requires NewMessageUpdate(st, trans)
    requires NodeInvar(st, trans.dest)
    requires Concrete.New(sign, delay, duration0).invar(st, trans)
    ensures Concrete.MessagesFromCreatedSet(Concrete.New(sign, delay, duration0).next(st, trans).sched.pendingm, trans.dest) == {st.sched.time}
  {
    var cspec := Concrete.New(sign, delay, duration0);

    var st' := cspec.next(st, trans);

    var xsendts := Concrete.MessagesFromCreatedSet(st.sched.pendingm, trans.dest);
    var xsendts' := Concrete.MessagesFromCreatedSet(st'.sched.pendingm, trans.dest);

    var recv := Net.AsReceive(sign, Net.Call(trans.arg));
    var res := Impl.Run(st.nodes[trans.dest].v, recv);

    var msgs := Net.TransmitsAsMessages(res.1, sign, API.EmptyAuth, st.sched.pendingm, st.sched.time, trans.dest);
    assert st'.sched.pendingm == st.sched.pendingm + msgs;

    var msg := Net.TransmitToMessage(res.1, 0, st.sched.time, trans.dest);
    assert msg in msgs;

    reveal Concrete.MessagesFromCreatedSet();
  }

  lemma SoundnessInvar<Value(!new), Sig(!new,00), Carrier(!new)>(delay: nat, duration0: nat, sign: Concrete.Signer, st: Concrete.State, trans: Concrete.Transition)
    requires New<Value, Sig, Carrier>(delay, duration0).invar(st)
    requires Concrete.New(sign, delay, duration0).invar(st, trans)
    ensures New<Value, Sig, Carrier>(delay, duration0).invar(Concrete.New(sign, delay, duration0).next(st, trans))
  {
    var ref := New<Value, Sig, Carrier>(delay, duration0);
    var cspec := Concrete.New(sign, delay, duration0);
    var st' := cspec.next(st, trans);

    assert NodesInvar(st') by {
      forall id: nat | id < |st.nodes|
        ensures NodeInvar(st', id)
      {
        assert NodeInvar(st, id) by {
          reveal NodesInvar();
        }
        if Net.Honest(st, id) {
          if st.nodes[id].v.claim.Some? || st'.nodes[id].v.claim.None? {
            NoNewMessagesFrom(delay, duration0, sign, st, trans, id);
          } else {
            SoundnessClaim(delay, duration0, sign, st, trans);
          }
        }
      }
      reveal NodesInvar();
    }

    assert PendingMessagesInvar(st') by {
      forall evt | evt in st'.sched.pendingm
        ensures PendingMessageInvar(st', evt)
      {
        if evt in st'.sched.pendingm && Net.Honest(st, evt.src) {
          if evt in st.sched.pendingm {
            assert PendingMessageInvar(st, evt) by  {
              reveal PendingMessagesInvar();
            }

            assert SentMessageHasSiblings(st, evt);
            assert SentMessageHasSiblings(st', evt) by {
              reveal SentMessageHasSiblings();
              assert Net.Honest(st', evt.src);
              forall dest: nat | dest < |st.nodes|
                ensures SentMessageHasSiblingsAt(st', evt, dest)
              {
                assert SentMessageHasSiblingsAt(st, evt, dest);
                var sevt :| SentMessagesAreSiblings(st, evt, dest, sevt);
                assert SentMessagesAreSiblings(st', evt, dest, sevt);
              }
            }
            assert PendingMessageInvar(st', evt);
          } else {
            assert trans.Call?;

            var recv := Net.AsReceive(sign, Concrete.InvertT(trans).l);
            var res := Impl.Run(st.nodes[trans.dest].v, recv);
            var msgs := Net.TransmitsAsMessages(res.1, sign, API.EmptyAuth, st.sched.pendingm, st.sched.time, trans.dest);
            assert evt in msgs;

            var k: nat :| k < |res.1| && Net.TransmitToMessage(res.1, k, st.sched.time, trans.dest) == evt;
            assert NodeInvar(st, trans.dest) by {
              reveal NodesInvar();
            }
            var msg := Impl.Message(recv.arg.val);

            assert PendingMessageInvar(st', evt) by {

              reveal SentMessageHasSiblings();

              forall id: nat | id < |st.nodes|
                ensures SentMessageHasSiblingsAt(st', evt, id)
              {
                assert SentMessagesAreSiblings(st', evt, id, Net.TransmitToMessage(res.1, id, st.sched.time, trans.dest));
              }

              assert SentMessageHasSiblings(st', evt);
            }
          }
        }
      }
      reveal PendingMessagesInvar();
    }

    assert DoneMessagesInvar(st') by {
      forall evt | evt in st'.sched.donem
        ensures DoneMessageInvar(st', evt)
      {
        if evt in st'.sched.donem && Net.Honest(st, evt.dest) {
          if evt in st.sched.donem {
            assert DoneMessageInvar(st, evt) by {
              reveal DoneMessagesInvar();
            }
            assert DoneMessageInvar(st', evt);
          } else {
            assert NodeInvar(st', evt.dest) by {
              reveal NodesInvar();
            }
            assert evt.src < |st'.nodes[evt.dest].v.votes| by {
              reveal InternalInvar();
              assert evt in st.sched.pendingm;
            }
            assert DoneMessageInvar(st', evt);
          }
        }
      }
      reveal DoneMessagesInvar();
    }

    assert PendingTimeoutsInvar(st') by {
      reveal PendingTimeoutsInvar();
    }

    assert InternalInvar(st') by {
      reveal InternalInvar();
    }

    assert ref.invar(st');
  }

  lemma SoundnessNext<Value(!new), Sig(!new,00), Carrier(!new)>(delay: nat, duration0: nat, sign: Concrete.Signer, st: Concrete.State, trans: Concrete.Transition)
    requires New<Value, Sig, Carrier>(delay, duration0).invar(st)
    requires Concrete.New(sign, delay, duration0).invar(st, trans)
    ensures InterpretState(duration0)(Concrete.New(sign, delay, duration0).next(st, trans)) == Abstract.New(delay, duration0).next(InterpretState(duration0)(st), InterpretTransition(trans))
  {
    var ref := New<Value, Sig, Carrier>(delay, duration0);
    var cspec := Concrete.New(sign, delay, duration0);
    var aspec := Abstract.New(delay, duration0);

    var st' := cspec.next(st, trans);
    var ast' := InterpretState(duration0)(st');
    var ast := InterpretState(duration0)(st);
    var atrans := InterpretTransition(trans);

    var honest := Shared.MapSome(st.nodes);
    var honest' := Shared.MapSome(st'.nodes);
    assert honest == honest';

    assert ast'.view == ast.view by {
      reveal InterpretNodes();
      reveal InterpretView();
    }

    if atrans.Noop? {
      assert trans.Noop? || trans.Fault?;
      assert (ast' == aspec.next(ast, atrans)) by {
        reveal InterpretNodes();
        reveal Concrete.MessagesFromCreatedSet();

        forall i: nat | i < |ast.nodes|
          ensures ast'.nodes[i] == aspec.next(ast, atrans).nodes[i]
        {
          if ast.nodes[i].Some? {
            var xsendts := Concrete.MessagesFromCreatedSet(st.sched.pendingm, i);
            var xsendts' := Concrete.MessagesFromCreatedSet(st'.sched.pendingm, i);
            assert xsendts == xsendts';
          }
        }
      }
    } else if atrans.Stabilize? {
      assert (ast' == aspec.next(ast, atrans)) by {
        reveal InterpretNodes();
      }
    } else if atrans.Tick? {
      assert (ast' == aspec.next(ast, atrans)) by {
        reveal InterpretNodes();
      }
    } else {

      assert ast.nodes[atrans.dest] == InterpretNode(st.nodes, st.sched.pendingm, atrans.dest) by {
        reveal InterpretNodes();
      }
      assert ast'.nodes[atrans.dest] == InterpretNode(st'.nodes, st'.sched.pendingm, atrans.dest) by {
        reveal InterpretNodes();
      }

      var xsendts := Concrete.MessagesFromCreatedSet(st.sched.pendingm, atrans.dest);
      var xsendts' := Concrete.MessagesFromCreatedSet(st'.sched.pendingm, atrans.dest);

      if !atrans.Claim? {
        assert xsendts' == xsendts by {
          reveal Concrete.MessagesFromCreatedSet();
        }
      }

      if atrans.Claim? {
        if Abstract.Honest(ast, atrans.dest) {
          var wrap := ast.nodes[atrans.dest].v;
          var anode := wrap.code;
          var recv := Abstract.AsReceive(ast, atrans);
          var info := Impl.NodeInfo(anode, recv);

          if info.Some? && info.v.NewClaim? {
            assert NodeInvar(st, trans.dest) by {
              reveal NodesInvar();
            }
            SoundnessClaim(delay, duration0, sign, st, trans);
          } else {
            assert xsendts' == xsendts by {
              reveal Concrete.MessagesFromCreatedSet();
            }
          }
          assert Abstract.NodeNext(ast, atrans).v.sendt == InterpretNode(st'.nodes, st'.sched.pendingm, atrans.dest).v.sendt by {
            reveal Set.Min();
          }
        }
      }

      if atrans.Message? {
        assert atrans.src < |ast.nodes| ==> ast.nodes[atrans.src] == InterpretNode(st.nodes, st.sched.pendingm, atrans.src) by {
          reveal InterpretNodes();
        }
        assert atrans.src < |ast'.nodes| ==> ast'.nodes[atrans.src] == InterpretNode(st'.nodes, st'.sched.pendingm, atrans.src) by {
          reveal InterpretNodes();
        }
        if Abstract.Honest(ast, atrans.src) {
          assert Net.Honest(st, trans.src);
          var evt := Net.AsMessageEvent(Concrete.InvertT(trans));
          assert evt in st.sched.pendingm;
          assert PendingMessageInvar(st, evt) by {
            reveal PendingMessagesInvar();
          }
          assert st.nodes[trans.src].v.claim.Some?;
          assert ast.nodes[trans.src].v.code.claim.Some?;
        }
      }

      assert (ast'.nodes[atrans.dest] == aspec.next(ast, atrans).nodes[atrans.dest]) by {
        reveal Seq.Map();

        if Abstract.Honest(ast, atrans.dest) {
          reveal InterpretVotes();
          assert Abstract.NodeNext(ast, atrans).v.code == InterpretNode(st'.nodes, st'.sched.pendingm, atrans.dest).v.code;
        }
      }

      forall k: nat | k < |st.nodes| && k != atrans.dest
        ensures st'.nodes[k] == st.nodes[k]
        ensures ast'.nodes[k] == ast.nodes[k]
        ensures aspec.next(ast, atrans).nodes[k] == ast.nodes[k]
      {
        reveal Seq.Map();
        reveal InterpretNodes();

        if st.nodes[k].Some? {
          var xsendts := Concrete.MessagesFromCreatedSet(st.sched.pendingm, k);
          var xsendts' := Concrete.MessagesFromCreatedSet(st'.sched.pendingm, k);
          reveal InterpretVotes();
          assert xsendts' == xsendts by {
            reveal Concrete.MessagesFromCreatedSet();
          }
          assert InterpretSendTimeFor(st.sched.pendingm, k) == InterpretSendTimeFor(st'.sched.pendingm, k);
        }
      }

      assert (ast' == aspec.next(ast, atrans));
    }
    assert (ast' == aspec.next(ast, atrans));
  }

  lemma SoundnessOk<Value(!new), Sig(!new,00), Carrier(!new)>(delay: nat, duration0: nat, sign: Concrete.Signer, st: Concrete.State, trans: Concrete.Transition)
    requires Invar(delay)(st)
    requires Concrete.New(sign, delay, duration0).invar(st, trans)
    requires Invar(delay)(Concrete.New(sign, delay, duration0).next(st, trans))
    requires InterpretState(duration0)(Concrete.New(sign, delay, duration0).next(st, trans)) == Abstract.Next(InterpretState(duration0)(st), InterpretTransition(trans))
    ensures Abstract.ClaimqOk(InterpretState(duration0)(st), InterpretTransition(trans))
    ensures Abstract.TimeoutqOk(InterpretState(duration0)(st), InterpretTransition(trans))
  {
    var ast := InterpretState(duration0)(st);
    var atrans := InterpretTransition(trans);

    var ast' := Abstract.Next(ast, atrans);
    var st' := Concrete.New(sign, delay, duration0).next(st, trans);

    reveal InterpretNodes();

    assert Shared.MapSome(st'.nodes) == Shared.MapSome(ast'.nodes);

    if trans.Call? && trans.arg.Claim? {
      reveal Concrete.MapEqVal();
      reveal Abstract.MapEqVal();

      assert Concrete.MapEqVal(st'.nodes, trans.arg.val) == Abstract.MapEqVal(ast'.nodes, atrans.val);

      reveal Concrete.AllNodesSentVal();
      reveal Abstract.AllNodesSentVal();

      forall i: nat | i < |st.nodes| && st.nodes[i].Some?
        ensures (st'.nodes[i].v.claim == Option.Some(trans.arg.val)) == (ast'.nodes[i].v.code.claim == Option.Some(atrans.val))
      {
        assert st'.nodes[i].v.claim == ast'.nodes[i].v.code.claim;
        assert trans.arg.val == atrans.val;
      }

      assert Concrete.AllNodesSentVal(st'.nodes, trans.arg.val) == Abstract.AllNodesSentVal(ast'.nodes, atrans.val);
    }

    if trans.Timeout? || (trans.Call? && trans.arg.EarlyTimeout?) {
      reveal Concrete.MapTimedOut();
      reveal Abstract.MapTimedOut();

      assert Concrete.MapTimedOut(st'.nodes) == Abstract.MapTimedOut(ast'.nodes);
    }
  }

  lemma SoundnessMessageOk<Value(!new), Sig(!new,00), Carrier(!new)>(delay: nat, duration0: nat, sign: Concrete.Signer, st: Concrete.State, trans: Concrete.Transition)
    requires Invar(delay)(st)
    requires Concrete.New(sign, delay, duration0).invar(st, trans)
    requires Invar(delay)(Concrete.New(sign, delay, duration0).next(st, trans))
    requires InterpretState(duration0)(Concrete.New(sign, delay, duration0).next(st, trans)) == Abstract.Next(InterpretState(duration0)(st), InterpretTransition(trans))
    ensures Abstract.MessageOk(InterpretState(duration0)(st), InterpretTransition(trans))
  {
    var ref := New<Value, Sig, Carrier>(delay, duration0);
    var cspec := Concrete.New(sign, delay, duration0);

    var st' := cspec.next(st, trans);
    var ast' := InterpretState(duration0)(st');
    var ast := InterpretState(duration0)(st);
    var atrans := InterpretTransition(trans);

      if atrans.Message? {
        assert ast.nodes[atrans.dest] == InterpretNode(st.nodes, st.sched.pendingm, atrans.dest) by {
          reveal InterpretNodes();
        }
        assert ast'.nodes[atrans.dest] == InterpretNode(st'.nodes, st'.sched.pendingm, atrans.dest) by {
          reveal InterpretNodes();
        }

        assert atrans.src < |ast.nodes| ==> ast.nodes[atrans.src] == InterpretNode(st.nodes, st.sched.pendingm, atrans.src) by {
          reveal InterpretNodes();
        }
        assert atrans.src < |ast'.nodes| ==> ast'.nodes[atrans.src] == InterpretNode(st'.nodes, st'.sched.pendingm, atrans.src) by {
          reveal InterpretNodes();
        }

        assert trans.reg == atrans.reg;

        if atrans.reg.Some? {
          assert Shared.MapSome(ast'.nodes) == Shared.MapSome(st'.nodes) by {
            reveal InterpretNodes();
          }
          assert Abstract.MapDoneVal(ast'.nodes, atrans.reg.v) == Concrete.MapDoneVal(st'.nodes, trans.reg.v) by {
            reveal InterpretNodes();
            reveal Abstract.MapDoneVal();
            reveal Concrete.MapDoneVal();
            
            forall i: nat | i < |st'.nodes|
              ensures Abstract.MapDoneVal(ast'.nodes, atrans.reg.v)[i] == Concrete.MapDoneVal(st'.nodes, trans.reg.v)[i]
            {
              if st.nodes[i].Some? {
                reveal InterpretVotes();
                reveal Concrete.VoteMatches();
                reveal Abstract.VoteMatches();
                assert Concrete.VoteMatches(st'.nodes[i].v.votes, trans.reg.v) == Abstract.VoteMatches(ast'.nodes[i].v.code.votes, trans.reg.v);
                assert Concrete.DoneVal(st'.nodes[i].v, trans.reg.v) == Abstract.DoneVal(ast'.nodes[i].v, trans.reg.v);
              }
            }
          }
        }

        assert Shared.MapSome(ast'.nodes) == Shared.MapSome(st'.nodes) by {
          reveal InterpretNodes();
        }
        assert Concrete.MapDoneVal(st'.nodes, trans.msg.val) == Abstract.MapDoneVal(ast'.nodes, atrans.val) by {
          reveal InterpretNodes();
          reveal Concrete.MapDoneVal();
          reveal Abstract.MapDoneVal();
          assert trans.msg.val == atrans.val;

          forall i: nat | i < |st.nodes|
            ensures Concrete.MapDoneVal(st'.nodes, trans.msg.val)[i] == Abstract.MapDoneVal(ast'.nodes, atrans.val)[i]
          {
            reveal Concrete.VoteMatches();
            reveal Abstract.VoteMatches();

            if st.nodes[i].Some? {
              var matches := Concrete.VoteMatches(st'.nodes[i].v.votes, trans.msg.val);
              var amatches := Concrete.VoteMatches(ast'.nodes[i].v.code.votes, atrans.val);

              reveal InterpretVotes();

              assert matches == amatches;
            }
          }
        }

        var honest := Shared.MapSome(ast'.nodes);
        var allq := atrans.Message? && atrans.newpf && (honest == Abstract.MapDoneVal(ast'.nodes, atrans.val));
        var hasq := atrans.Message? && atrans.newpf && Quorum.Majority(Partition.Count(honest), Partition.Count(Abstract.MapDoneVal(ast'.nodes, atrans.val)));

        assert atrans.allq == allq;
        assert atrans.hasq == hasq;
      }

      if atrans.Message? && Abstract.Honest(ast, atrans.dest) {
        var anode := ast.nodes[atrans.dest].v.code;
        var anode' := ast'.nodes[atrans.dest].v.code;

        var aproof := Shared.MakeProof(anode.votes, atrans.val);
        var aproof' := Shared.MakeProof(anode'.votes, atrans.val);

        if Abstract.Honest(ast, atrans.src) {
          assert Net.Honest(st, trans.src);
          assert trans.Message?;
          var evt := Net.AsMessageEvent(Concrete.InvertT(trans));
          assert evt in st.sched.pendingm;
          assert PendingMessageInvar(st, evt) by {
            reveal PendingMessagesInvar();
          }
          assert st.nodes[atrans.src].v.claim.Some?; // by Net.Honest(st, trans.src) && trans.Message?
          assert (trans.msg.val == st.nodes[atrans.src].v.claim.v); // by Net.Honest(st, trans.src) && trans.Message?
        }

        assert (Abstract.Honest(ast, atrans.src) ==> ast.nodes[atrans.src].v.code.claim.Some? && (atrans.val == ast.nodes[atrans.src].v.code.claim.v));

        if trans.meta.Some? && trans.meta.v.Receive? {
          var node := st.nodes[trans.dest].v;
          var node' := st'.nodes[trans.dest].v;

          var proof := Shared.MakeProof(node.votes, trans.msg.val);
          var proof' := Shared.MakeProof(node'.votes, trans.msg.val);

          var part := Shared.ProofPartition(proof);
          var part' := Shared.ProofPartition(proof');

          var apart := Shared.ProofPartition(aproof);
          var apart' := Shared.ProofPartition(aproof');

          assert part == apart by {
            reveal Shared.MakeProof();
            reveal Shared.ProofPartition();
            reveal InterpretVotes();
          }

          assert part' == apart' by {
            reveal Shared.MakeProof();
            reveal Shared.ProofPartition();
            reveal InterpretVotes();
          }

          assert Shared.CheckProof(aproof') == Shared.CheckProof(proof');
        }

        assert (atrans.newpf == (!Shared.CheckProof(aproof) && Shared.CheckProof(aproof')));

      }

      reveal InterpretNodes();
  }

  lemma RefineUnblocked<Value(!new), Sig(!new,00)>(st: Concrete.State)
    ensures Concrete.Unblocked(st.nodes) == Abstract.Unblocked(InterpretNodes(st))
  {
    var anodes := InterpretNodes(st);
    reveal Concrete.NoNodesLate();
    reveal Concrete.AllClaimedNodesConcur();
    reveal Abstract.Unblocked();
    reveal InterpretNodes();

    if Abstract.Unblocked(anodes) {
      forall i: nat | i < |st.nodes| && st.nodes[i].Some? // && st.nodes[i].v.phase.Late?
        ensures !st.nodes[i].v.phase.Late?
      {
        assert anodes[i].Some?;
        assert !anodes[i].v.code.phase.Late?;
      }
    }

    assert Concrete.Unblocked(st.nodes) ==> Abstract.Unblocked(anodes);
    assert Concrete.Unblocked(st.nodes) <== Abstract.Unblocked(anodes);
  }


  lemma SoundnessLocalEarliestClock<Value(!new), Sig(!new,00)>(duration0: nat, st: Concrete.State)
    ensures Concrete.EarliestClock(st.nodes) == Abstract.EarliestClock(InterpretState(duration0)(st).nodes)
  {
    var ast := InterpretState(duration0)(st);

    assert Concrete.EarliestClock(st.nodes) == Abstract.EarliestClock(ast.nodes) by {
      reveal Concrete.WaitingNodeClocks();
      reveal Abstract.WaitingNodeIDs();
      reveal Abstract.NodeClocks();
      reveal InterpretNodes();

      assert Abstract.NodeClocks(ast.nodes, Abstract.WaitingNodeIDs(ast.nodes)) <= Concrete.WaitingNodeClocks(st.nodes);

      forall time | time in Concrete.WaitingNodeClocks(st.nodes)
        ensures time in Abstract.NodeClocks(ast.nodes, Abstract.WaitingNodeIDs(ast.nodes))
      {
        var id: nat :| id < |st.nodes| && st.nodes[id].Some? && !st.nodes[id].v.phase.Late? && st.nodes[id].v.phase.clock == time;
        assert id < |ast.nodes|;
        assert ast.nodes[id].Some?;
        assert !ast.nodes[id].v.code.phase.Late?;
      }

      assert Abstract.NodeClocks(ast.nodes, Abstract.WaitingNodeIDs(ast.nodes)) >= Concrete.WaitingNodeClocks(st.nodes);

      assert Abstract.NodeClocks(ast.nodes, Abstract.WaitingNodeIDs(ast.nodes)) == Concrete.WaitingNodeClocks(st.nodes);
    }
  }

  lemma SoundnessLocal<Value(!new), Sig(!new,00), Carrier(!new)>(delay: nat, duration0: nat, sign: Concrete.Signer, st: Concrete.State, trans: Concrete.Transition)
    requires Invar(delay)(st)
    requires Concrete.New(sign, delay, duration0).invar(st, trans)
    ensures Abstract.Invar(delay, duration0)(InterpretState(duration0)(st), InterpretTransition(trans))
    ensures Invar(delay)(Concrete.New(sign, delay, duration0).next(st, trans))
    ensures InterpretState(duration0)(Concrete.New(sign, delay, duration0).next(st, trans)) == Abstract.Next(InterpretState(duration0)(st), InterpretTransition(trans))
  {
    var ref := New<Value, Sig, Carrier>(delay, duration0);
    var cspec := Concrete.New(sign, delay, duration0);

    var st' := cspec.next(st, trans);
    var ast' := InterpretState(duration0)(st');
    var ast := InterpretState(duration0)(st);
    var atrans := InterpretTransition(trans);

    forall id: nat | id < |st.nodes|
      ensures Concrete.QuorumMatcher(st.nodes, id) == Abstract.QuorumMatcher(ast.nodes, id)
    {
      reveal InterpretNodes();
      assert Shared.MapSome(st.nodes) == Shared.MapSome(ast.nodes);
      if st.nodes[id].Some? && st.nodes[id].v.claim.Some? {
        reveal Concrete.MapEqVal();
        reveal Abstract.MapEqVal();
        assert Concrete.MapEqVal(st.nodes, st.nodes[id].v.claim.v) == Abstract.MapEqVal(ast.nodes, ast.nodes[id].v.code.claim.v);
      }
    }

    assert Concrete.QuorumMatches(st.nodes) == Abstract.QuorumMatches(ast.nodes) by {
      reveal InterpretNodes();
      reveal Concrete.QuorumMatches();
      reveal Abstract.QuorumMatches();
    }
    assert Concrete.QuorumClaim(st.nodes) == Abstract.QuorumClaim(ast.nodes) by {
      reveal InterpretNodes();
    }

    assert Concrete.InterpretSendtSeq(st) == Abstract.InterpretSendtSeq(ast.nodes) by {
      reveal InterpretNodes();
      reveal Concrete.InterpretSendtSeq();
      reveal Abstract.InterpretSendtSeq();
      forall i: nat | i < |st.nodes| && st.nodes[i].Some?
        ensures ast.nodes[i].v.sendt == Concrete.SendtOf(st, i)
      {
      }
    }

    if Concrete.QuorumClaim(st.nodes).Some? {
      assert Concrete.AllNodesSentVal(st.nodes, Concrete.QuorumClaim(st.nodes).v) == Abstract.AllNodesSentVal(ast.nodes, Abstract.QuorumClaim(ast.nodes).v) by {
        reveal Concrete.AllNodesSentVal();
        reveal Abstract.AllNodesSentVal();
        reveal InterpretNodes();

        forall i: nat | i < |st.nodes| && st.nodes[i].Some?
          ensures ast.nodes[i].v.code.claim == st.nodes[i].v.claim
        {
        }
      }
    }

    assert Abstract.TimelyVotedOk(ast, atrans) by {
      var cond := atrans.Noop? || atrans.Timeout? || atrans.Start? || atrans.Claim? || atrans.Message?;
      if cond {
        assert trans.timely == Concrete.TimelyVoted(st);
        assert Concrete.QuorumClaim(st.nodes) == Abstract.QuorumClaim(ast.nodes);
        assert st.sched.delay == ast.delay;
        assert Concrete.TimelyVoted(st) == Abstract.TimelyVoted(ast);
        assert (atrans.timely == Abstract.TimelyVoted(ast));
      }
    }

    RefineUnblocked(st);
    RefineUnblocked(st');

    if atrans.Stabilize? {
      var ast' := Abstract.Next(ast, atrans);
      var sendt := Abstract.InterpretSendtSeq(ast.nodes);
      var imax := Seq.FindMax(sendt);
      var max := if imax < |sendt| then sendt[imax] else 0; // note: if 0 then irrelevant
      if Abstract.Unblocked(ast'.nodes) {
        assert Concrete.Unblocked(st'.nodes);
        assert atrans.waiting;
        assert Concrete.WaitingNodeClocks(st'.nodes) == Abstract.NodeClocks(ast'.nodes, Abstract.WaitingNodeIDs(ast'.nodes)) by {
          reveal Concrete.WaitingNodeClocks();
          reveal Abstract.NodeClocks();
          reveal Abstract.WaitingNodeIDs();
          reveal InterpretNodes();

          var lhs := Concrete.WaitingNodeClocks(st'.nodes);
          var rhs := Abstract.NodeClocks(ast'.nodes, Abstract.WaitingNodeIDs(ast'.nodes));

          forall val: nat | val in lhs
            ensures val in rhs
          {
            var id: nat :| id < |st'.nodes| && st'.nodes[id].Some? && !st'.nodes[id].v.phase.Late? && st'.nodes[id].v.phase.clock == val;

            assert id in Abstract.WaitingNodeIDs(ast'.nodes);
          }

          assert lhs <= rhs;
          assert lhs >= rhs;
          assert lhs == rhs;
        }
        assert Concrete.EarliestClock(st'.nodes) == Abstract.EarliestClock(ast'.nodes);
      } else if Abstract.QuorumClaim(ast.nodes).Some? && Abstract.AllNodesSentVal(ast.nodes, Abstract.QuorumClaim(ast.nodes).v) && ast.time < max + (ast.delay + 1) {
        assert Concrete.QuorumClaim(st.nodes).Some? && Concrete.AllNodesSentVal(st.nodes, Concrete.QuorumClaim(st.nodes).v) && st.sched.time < max + (st.sched.delay + 1);
        assert !atrans.waiting;
        assert (atrans.time == max + (ast.delay + 1));
      }
    }
    assert Abstract.WaitingOk(ast, atrans);

    SoundnessInvar<Value, Sig, Carrier>(delay, duration0, sign, st, trans);
    SoundnessNext<Value, Sig, Carrier>(delay, duration0, sign, st, trans);

    SoundnessLocalEarliestClock<Value, Sig>(duration0, st);
    SoundnessLocalEarliestClock<Value, Sig>(duration0, st');

    assert Abstract.DeadlineOk(ast, atrans);

    reveal PendingTimeoutsInvar();
    assert Abstract.TimeoutBound(ast, atrans);

    if ast.stable && atrans.Tick? {
      assert Net.MessageDeliveriesComplete(st.sched, |st.nodes|);

      forall src: nat, dest: nat | Abstract.TimelyPending(delay, ast, src, dest)
        ensures ast.nodes[dest].v.code.votes[src].Some?
      {
        assert ast.nodes[dest] == InterpretNode(st.nodes, st.sched.pendingm, dest) by {
          reveal InterpretNodes();
        }
        assert ast'.nodes[dest] == InterpretNode(st'.nodes, st'.sched.pendingm, dest) by {
          reveal InterpretNodes();
        }

        assert src < |ast.nodes| ==> ast.nodes[src] == InterpretNode(st.nodes, st.sched.pendingm, src) by {
          reveal InterpretNodes();
        }
        assert src < |ast'.nodes| ==> ast'.nodes[src] == InterpretNode(st'.nodes, st'.sched.pendingm, src) by {
          reveal InterpretNodes();
        }

        assert ast.nodes[src].v.code.claim.Some?;
        assert st.nodes[src].v.claim == ast.nodes[src].v.code.claim;
        assert InterpretSendTimeFor(st.sched.pendingm, src) + delay < st.sched.time;

        assert st.nodes[src].v.claim.Some?;

        assert NodeInvar(st, src) by {
          reveal NodesInvar();
        }

        var sendts := Concrete.MessagesFromCreatedSet(st.sched.pendingm, src);
        assert sendts != {} by {
          reveal Concrete.MessagesFromCreatedSet();
        }
        assert InterpretSendTimeFor(st.sched.pendingm, src) == Set.PickMin(sendts);

        var ts := Set.PickMin(sendts);
        assert ts in sendts by { reveal Set.Min(); }
        reveal Concrete.MessagesFromCreatedSet();
        var evt :| evt in st.sched.pendingm && evt.src == src && evt.created == ts;

        assert PendingMessageInvar(st, evt) by {
          reveal PendingMessagesInvar();
        }
        assert evt in st.sched.pendingm;
        assert Net.Honest(st, evt.src);
        reveal SentMessageHasSiblings();
        assert SentMessageHasSiblingsAt(st, evt, dest);
        var evt' :| SentMessagesAreSiblings(st, evt, dest, evt');

        assert st.sched.delay == delay;

        assert Net.MessageDeliveryComplete(st.sched, |st.nodes|, evt');
        assert Net.MessageDeliveryScheduled(st.sched, |st.nodes|, evt');
        assert evt' in st.sched.donem;

        assert DoneMessageInvar(st, evt') by {
          reveal DoneMessagesInvar();
        }
        assert st.nodes[dest].v.votes[src].Some?; // by evt' in st.sched.donem

        assert ast.nodes[dest].v.code.votes[src].Some? by {
          reveal InterpretVotes();
        }
      }

      assert Abstract.AllTimelyPendingComplete(delay, ast);
    }

    SoundnessOk<Value, Sig, Carrier>(delay, duration0, sign, st, trans);
    SoundnessMessageOk<Value, Sig, Carrier>(delay, duration0, sign, st, trans);
    assert Abstract.MessageOk(ast, atrans);
    assert Abstract.ClaimqOk(ast, atrans);
    assert Abstract.TimeoutqOk(ast, atrans);
    assert Abstract.RegOk(ast, atrans);
    assert ((ast.stable && atrans.Tick?) ==> Abstract.AllTimelyPendingComplete(delay, ast));

    assert Abstract.EarlyTimeoutOk(ast, atrans) by {
      reveal Concrete.SomeNodeLate();
      reveal Abstract.EarlyTimeoutOk();
      reveal InterpretNodes();
      if atrans.EarlyTimeout? {
        var i: nat :| Net.Honest(st, i) && st.nodes[i].v.phase.Late?;
        assert Abstract.Honest(ast, i) && ast.nodes[i].v.code.phase.Late?;
      }
    }

    assert Abstract.InvarHelper(delay, duration0, ast, atrans);
  }

  lemma NoNewMessagesFrom<Value(!new), Sig(!new,00)>(
    delay: nat,
    duration0: nat,
    sign: Concrete.Signer,
    st: Concrete.State<Value, Sig>,
    trans: Concrete.Transition<Value, Sig>,
    src: nat)

    requires Net.Honest(st, src)
    requires (NewMessageUpdate(st, trans) ==> trans.dest != src)
    requires Concrete.New(sign, delay, duration0).invar(st, trans)
    ensures Concrete.MessagesFromCreatedSet(st.sched.pendingm, src) == Concrete.MessagesFromCreatedSet(Concrete.New(sign, delay, duration0).next(st, trans).sched.pendingm, src)
  {
    var cspec := Concrete.New(sign, delay, duration0);
    var st' := cspec.next(st, trans);

    var msgs := Concrete.MessagesFromCreatedSet(st.sched.pendingm, src);
    var msgs' := Concrete.MessagesFromCreatedSet(st'.sched.pendingm, src);

    if st.sched.pendingm != st'.sched.pendingm {
      if trans.Fault? {
        reveal Concrete.MessagesFromCreatedSet();
        assert msgs == msgs';
      } else {
        var recv := Net.AsReceive(sign, Concrete.InvertT(trans).l);
        var res := Impl.Run(st.nodes[trans.dest].v, recv);
        var msgsx := Net.TransmitsAsMessages(res.1, sign, API.EmptyAuth, st.sched.pendingm, st.sched.time, trans.dest);
        assert st'.sched.pendingm == st.sched.pendingm + msgsx;
        if NewMessageUpdate(st, trans) {
          assert trans.dest != src;
          assert st.sched.pendingm <= st'.sched.pendingm;
          reveal Concrete.MessagesFromCreatedSet();
          assert msgs <= msgs';
          forall msg | msg in msgs'
            ensures msg in msgs
          {
          }
          assert msgs' <= msgs;
          assert msgs == msgs';
        }
      }
    }
  }

  lemma NoNewMessagesBetween<Value(!new), Sig(!new,00)>(
    delay: nat,
    duration0: nat,
    sign: Concrete.Signer,
    st: Concrete.State<Value, Sig>,
    trans: Concrete.Transition<Value, Sig>,
    src: nat,
    dest: nat)

    requires Net.Honest(st, src)
    requires (NewMessageUpdate(st, trans) ==> trans.dest != src)
    requires Concrete.New(sign, delay, duration0).invar(st, trans)
    ensures MessagesBetweenCreatedSet(st.sched.pendingm, src, dest) == MessagesBetweenCreatedSet(Concrete.New(sign, delay, duration0).next(st, trans).sched.pendingm, src, dest)
  {
    var cspec := Concrete.New(sign, delay, duration0);
    var st' := cspec.next(st, trans);

    var msgs := MessagesBetweenCreatedSet(st.sched.pendingm, src, dest);
    var msgs' := MessagesBetweenCreatedSet(st'.sched.pendingm, src, dest);

    if st.sched.pendingm != st'.sched.pendingm {
      if trans.Fault? {
        reveal MessagesBetweenCreatedSet();
        assert msgs == msgs';
      } else {
        var recv := Net.AsReceive(sign, Concrete.InvertT(trans).l);
        var res := Impl.Run(st.nodes[trans.dest].v, recv);
        var msgsx := Net.TransmitsAsMessages(res.1, sign, API.EmptyAuth, st.sched.pendingm, st.sched.time, trans.dest);
        assert st'.sched.pendingm == st.sched.pendingm + msgsx;
        if NewMessageUpdate(st, trans) {
          assert trans.dest != src;
          assert st.sched.pendingm <= st'.sched.pendingm;
          reveal MessagesBetweenCreatedSet();
          assert msgs <= msgs';
          forall msg | msg in msgs'
            ensures msg in msgs
          {
          }
          assert msgs' <= msgs;
          assert msgs == msgs';
        }
      }
    }
  }

  lemma SoundnessTask<Value(!new), Sig(!new,00), Carrier(!new)>(delay: nat, duration0: nat, sign: Concrete.Signer, less: Order.T<Carrier>, atask: Abstract.Task, st: Concrete.State, st': Concrete.State, trans: Concrete.Transition, trans': Concrete.Transition, mu: Concrete.Task -> Carrier, mu': Concrete.Task -> Carrier)
    ensures Inductive.RefinesTask(New<Value, Sig, Carrier>(delay, duration0), Concrete.New(sign, delay, duration0), Abstract.New(delay, duration0), less, atask, st, st', trans, trans', mu, mu')
  {
    var ref := New<Value, Sig, Carrier>(delay, duration0);
    var cspec := Concrete.New(sign, delay, duration0);
    var aspec := Abstract.New(delay, duration0);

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

        assert NodeInvar(st, atask.src) by {
          reveal NodesInvar();
        }
        assert NodeInvar(st', atask.src) by {
          reveal NodesInvar();
        }
        assert NodeInvar(st, atask.dest) by {
          reveal NodesInvar();
        }
        assert NodeInvar(st', atask.dest) by {
          reveal NodesInvar();
        }

        if Abstract.Honest(ast, atask.src) && ast.nodes[atask.src].v.code.claim.Some? {
          var evts := MatchingMessageEvents(st.sched.pendingm, atask.dest, atask.src);
          var evts' := MatchingMessageEvents(st'.sched.pendingm, atask.dest, atask.src);

          if |evts| > 0 {
            if NewMessageUpdate(st, trans) ==> trans.dest != atask.src {
              NoNewMessagesBetween(delay, duration0, sign, st, trans, atask.src, atask.dest);
            }

            assert evts == evts' by {
              reveal MatchingMessageEvents();
            }
            var evt := Set.Pick(evts);
            var task := Net.MessageF(evt);
            assert Inductive.MeasuresFor(cspec.fair, less, task, st, trans, mu(task), mu'(task));
            if cspec.fair(task, st, trans) {
              if Abstract.FairMessage(atask, ast, atrans) {
                if evt in st.sched.donem {
                  reveal Seq.Map();
                  assert DoneMessageInvar(st, evt) by {
                    reveal DoneMessagesInvar();
                  }
                  assert Net.Honest(st, atask.dest);
                  reveal MatchingMessageEvents();
                  reveal InterpretVotes();
                  assert ast.nodes[atask.dest].v.code.votes[atask.src].Some?;
                  assert false;
                }
                assert evt !in st.sched.donem;
              }
              reveal MatchingMessageEvents();
              assert aspec.fair(atask, ast, atrans);
            }
            assert aspec.fair(atask, ast, atrans) || ref.lessf(less)(amu', amu);
          } else {
            if atask.dest < |st.nodes| && Concrete.MessagesFromCreatedSet(st.sched.pendingm, atask.src) != {} {
              var ts :| ts in Concrete.MessagesFromCreatedSet(st.sched.pendingm, atask.src);
              reveal Concrete.MessagesFromCreatedSet();
              var evt' :| evt' in st.sched.pendingm && evt'.src == atask.src && evt'.created == ts;
              assert PendingMessageInvar(st, evt') by {
                reveal PendingMessagesInvar();
              }

              reveal SentMessageHasSiblings();
              assert SentMessageHasSiblingsAt(st, evt', atask.dest);
              var sevt' :| SentMessagesAreSiblings(st, evt', atask.dest, sevt');

              assert sevt' in evts by {
                reveal MatchingMessageEvents();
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

  lemma Soundness<Value(!new), Sig(!new,00), Carrier(!new)>(delay: nat, duration0: nat, sign: Concrete.Signer)
    ensures Inductive.Refines(New<Value, Sig, Carrier>(delay, duration0), Concrete.New(sign, delay, duration0), Abstract.New(delay, duration0))
  {
    reveal Inductive.Refines();

    var ref := New<Value, Sig, Carrier>(delay, duration0);
    var cspec := Concrete.New(sign, delay, duration0);
    var aspec := Abstract.New(delay, duration0);

    assert (forall less :: Order.WellFounded(less) ==> Order.WellFounded(ref.lessf(less)));

    forall st
      ensures Inductive.RefinesInit(Inductive.SafeCore(ref), cspec, aspec, st)
    {
      if cspec.init(st) {
        SoundnessInit<Value, Sig, Carrier>(delay, duration0, sign, st);
      }
    }

    forall st, trans
      ensures Inductive.RefinesLocal(Inductive.SafeCore(ref), cspec, aspec, st, trans)
    {
      if Invar(delay)(st) && cspec.invar(st, trans) {
        SoundnessLocal<Value, Sig, Carrier>(delay, duration0, sign, st, trans);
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
        SoundnessTask<Value, Sig, Carrier>(delay, duration0, sign, less, atask, st, st', trans, trans', mu, mu');
      }
    }
  }
}

module EphemeralFromFlow {
  import Fn = Function
  import Seq
  import Set
  import Option
  import Quorum
  import Partition

  import Inductive = SimpleInductive
  import Order
  import Orders
  import Abstraction = SimpleSpecAbstraction

  import Concrete = EphemeralPollFlow
  import Abstract = EphemeralQuorum
  import Impl = ByzantineEphemeralVotingRoundImplementation
  import Shared = SharedCode

  ghost predicate QuorumTimeout(nodes: seq<Option.T<Concrete.Node>>) {
    var honest := Shared.MapSome(nodes);
    var nvpart := Concrete.MapTimedOut(nodes);

    Quorum.Majority(Partition.Count(honest), Partition.Count(nvpart))
  }

  ghost function InterpretSendt(nodes: seq<Option.T<Concrete.Node>>) : Option.T<nat> {
    var claim := Concrete.QuorumClaim(nodes);

    if claim.Some? && Concrete.AllNodesSentVal(nodes, claim.v) then
      var sendt := Concrete.InterpretSendtSeq(nodes);
      var max := Seq.FindMax(sendt);
      if max < |sendt| then
        Option.Some(sendt[max])
      else
        Option.None
    else
      Option.None
  }

  ghost function {:opaque} VotesFor<Value>(votes: seq<Option.T<Concrete.Vote>>, val: Value) : Partition.T {
    seq(|votes|, (i: nat) requires i < |votes| => votes[i].Some? && votes[i].v.cand == val)
  }

  ghost function InterpretNode(claim: Option.T, node: Concrete.Node) : Abstract.Node {
    if claim.Some? then
      var proof := Shared.MakeProof(node.code.votes, claim.v);
      Abstract.Node(done := Shared.CheckProof(proof))
    else
      Abstract.Node(done := false)
  }

  ghost function {:opaque} InterpretNodes(delay: nat, nodes: seq<Option.T<Concrete.Node>>) : seq<Option.T<Abstract.Node>> {
    seq(|nodes|, (i: nat) requires i < |nodes| => if nodes[i].None? then Option.None else Option.Some(InterpretNode(Concrete.QuorumClaim(nodes), nodes[i].v)))
  }

  ghost function InterpretDecision(delay: nat, nodes: seq<Option.T<Concrete.Node>>) : Abstract.Decision {
    var claim := Concrete.QuorumClaim(nodes);
    if claim.Some? then
      var sendt := InterpretSendt(nodes);
      if sendt.Some? then
        Abstract.Unanimous(v := claim.v, sendt := sendt.v)
      else
        Abstract.Provisional(v := claim.v)
    else
      if QuorumTimeout(nodes) then
        Abstract.Failed
      else
        Abstract.Undecided
  }

  ghost function InterpretDeadline(st: Concrete.State) : Option.T<nat> {
    var decision := InterpretDecision(st.delay, st.nodes);
    var duration := Shared.NewViewDuration(peers := |st.nodes|, duration0 := st.duration0, view := st.view);
    if Concrete.Unblocked(st.nodes) then
      Option.Some(Concrete.EarliestClock(st.nodes) + duration)
    else
      Option.None
  }

  ghost function InterpretState(st: Concrete.State) : Abstract.State {
    var decision := InterpretDecision(st.delay, st.nodes);
    Abstract.State(
      delay := st.delay,
      duration0 := st.duration0,
      view := st.view,
      stable := st.stable,
      time := st.time,
      deadline := InterpretDeadline(st),
      decision := decision,
      nodes := InterpretNodes(st.delay, st.nodes))
  }

  ghost function InterpretTransition(trans: Concrete.Transition) : Abstract.Transition {
    if trans.Noop? then
      Abstract.Noop(trans.reg, trans.timely, trans.deadline.None?)
    else if trans.Stabilize? then
      var clock := if trans.waiting then Abstract.Waiting(trans.time) else Abstract.Timely(trans.time);
      Abstract.Stabilize(clock)
    else if trans.Tick? then
      Abstract.Tick
    else if trans.Timeout? then
      if trans.hasq then
        Abstract.Decide(true, Abstract.Failed, true, trans.timely, trans.deadlineq)
      else
        Abstract.Timeout(true, trans.reg, trans.deadline, trans.timely, trans.deadlineq)
    else if trans.Start? then
      Abstract.Noop(trans.reg, trans.timely, trans.deadline.None?)
    else if trans.Claim? then
      if trans.hasq then
        if trans.allq then
          Abstract.Decide(false, Abstract.Unanimous(trans.val, 0), trans.deadline.None?, trans.timely, trans.deadline)
        else
          Abstract.Decide(false, Abstract.Provisional(trans.val), trans.deadline.None?, trans.timely, trans.deadline)
      else
        Abstract.Noop(trans.reg, trans.timely, trans.deadline.None?)
    else if trans.EarlyTimeout? then
      // TODO will probably need to modify decision
      if trans.hasq then
        Abstract.Decide(false, Abstract.Failed, true, trans.timely, Option.None)
      else
        Abstract.Timeout(false, trans.reg, Option.None, trans.timely, Option.None)
    else
      assert trans.Message?;
      if trans.newpf then
        Abstract.Done(trans.dest, trans.val, trans.hasq, trans.allq, trans.timely)
      else
        Abstract.Noop(trans.reg, trans.timely, trans.deadline.None?)
  }

  ghost function {:opaque} MapNodesPending(nodes: seq<Option.T<Concrete.Node>>, id: nat) : (part: Partition.T)
    ensures (id < |nodes| && nodes[id].Some?) ==> (|nodes[id].v.code.votes| == |part|)
  {
    if id < |nodes| && nodes[id].Some? then
      var node := nodes[id].v;
      seq(|node.code.votes|, (src: nat) requires src < |node.code.votes| => src < |nodes| && nodes[src].Some? && nodes[src].v.code.claim.Some? && node.code.votes[src].None?)
    else
      []
  }

  ghost function Measure<Value, Carrier>(less: Order.T<Carrier>, task: Abstract.Task, st: Concrete.State<Value>, trans: Concrete.Transition<Value>, mu: Concrete.Task -> Carrier) : (nat, Carrier)
  {
    if task.StabilizeF? then
      (0, mu(Concrete.StabilizeF))
    else if task.TickF? then
      (0, mu(Concrete.TickF))
    else
      assert task.DoneF?;
      var pending := MapNodesPending(st.nodes, task.id);
      (Partition.Count(pending), mu(Concrete.MessageF(task.id, Seq.Find(pending))))
  }

  type Refinement<!Value(!new), !Carrier(!new)> = Inductive.Refinement<
    Concrete.State<Value>,
    Concrete.Transition<Value>,
    Concrete.Task,
    Carrier,
    Abstract.State<Value>,
    Abstract.Transition<Value>,
    Abstract.Task,
    (nat, Carrier)>

  ghost predicate {:opaque} NodeClockBoundInvar(st: Concrete.State) {
    forall i: nat | Concrete.Honest(st, i) && !st.nodes[i].v.code.phase.Late? :: st.nodes[i].v.code.phase.clock <= st.time
  }

  ghost predicate {:opaque} NodesInvar(st: Concrete.State) {
    forall i: nat | Concrete.Honest(st, i) ::
      && (st.nodes[i].v.code.duration0 == st.duration0)
      && (st.nodes[i].v.code.view == st.view)
      && (|st.nodes[i].v.code.votes| == |st.nodes|)
  }

  ghost predicate Invar<Value>(st: Concrete.State) {
    && Quorum.Supermajority(|st.nodes|, Partition.Count(Shared.MapSome(st.nodes)))
    && AllNodesMaxTime(st)
    && AllHonestVotesMatch(st)
    && NodeVotesSizeMatches(st)
    && NodeClockBoundInvar(st)
    && NodesInvar(st)
  }

  ghost function New<Value(!new), Carrier(!new)>() : Refinement {
    Inductive.Refinement(
      lessf := Orders.NatThen,
      interp := Abstraction.T(InterpretState, InterpretTransition),
      measure := Measure,
      invar := Invar)
  }

  lemma SoundnessInit(delay: nat, st: Concrete.State)
    requires Concrete.Init(delay, st.duration0)(st)
    ensures Invar(st)
    ensures Abstract.Init(delay, st.duration0)(InterpretState(st))
  {
    reveal AllNodesMaxTime();
    reveal AllHonestVotesMatch();
    reveal NodeVotesSizeMatches();
    reveal NodeClockBoundInvar();
    reveal NodesInvar();

    assert Quorum.Supermajority(|st.nodes|, Partition.Count(Shared.MapSome(st.nodes)));
    assert AllNodesMaxTime(st);
    assert AllHonestVotesMatch(st);
    assert NodeVotesSizeMatches(st);
    assert Invar(st);

    var ast := InterpretState(st);
    assert Concrete.QuorumClaim(st.nodes).None?;
    if QuorumTimeout(st.nodes) {
      var honest := Shared.MapSome(st.nodes);
      var nvpart := Concrete.MapTimedOut(st.nodes);
      Partition.SubRefl(honest);
      Partition.Negate(honest, honest);
      assert nvpart == Partition.NoneN(|nvpart|) by {
        forall i: nat | i < |nvpart|
          ensures nvpart[i] == Partition.NoneN(|nvpart|)[i]
        {
          reveal Concrete.MapTimedOut();
          reveal Partition.NoneN();
          if Concrete.Honest(st, i) {
            assert Concrete.NodeInit(|st.nodes|, st.duration0, st.nodes[i].v, st.view);
            assert !nvpart[i];
          }
        }
        reveal Partition.Compl();
      }
      Partition.ComplSelf(honest);
      assert false;
    }
    assert !QuorumTimeout(st.nodes);
    assert ast.decision.Undecided?;
    reveal Concrete.WaitingNodeIDs();
    reveal Concrete.NodeClocks();
    reveal Concrete.Unblocked();
    forall i: nat | i < |ast.nodes| && ast.nodes[i].Some?
      ensures !ast.nodes[i].v.done
    {
      reveal InterpretNodes();
      assert ast.nodes[i].v == InterpretNode(Concrete.QuorumClaim(st.nodes), st.nodes[i].v);
    }

    reveal InterpretNodes();
  }

  lemma QuorumClaimStable(st: Concrete.State, trans: Concrete.Transition)
    requires Concrete.ClaimqOk(st, trans)
    requires !trans.Claim? || Concrete.QuorumClaim(st.nodes).Some? || (Concrete.Honest(st, trans.dest) && !trans.hasq)
    ensures Concrete.QuorumClaim(st.nodes) == Concrete.QuorumClaim(Concrete.Next(st, trans).nodes)
  {
    var st' := Concrete.Next(st, trans);
    reveal Concrete.QuorumMatches();

    var noset := !trans.Claim? || !(Concrete.Honest(st, trans.dest) && st.nodes[trans.dest].v.code.claim.None? && !st.nodes[trans.dest].v.code.phase.Late?);

    if noset {
      forall id: nat | id < |st.nodes|
        ensures Concrete.QuorumMatcher(st.nodes, id) == Concrete.QuorumMatcher(st'.nodes, id)
      {
        assert Shared.MapSome(st.nodes) == Shared.MapSome(st'.nodes);

        if Concrete.Honest(st, id) && st.nodes[id].v.code.claim.Some? {
          reveal Concrete.MapEqVal();
          var eqv := Concrete.MapEqVal(st.nodes, st.nodes[id].v.code.claim.v);
          var eqv' := Concrete.MapEqVal(st'.nodes, st'.nodes[id].v.code.claim.v);

          assert eqv == eqv';
        }
      }
      assert Concrete.QuorumMatches(st.nodes) == Concrete.QuorumMatches(st'.nodes);
    } else if Concrete.QuorumClaim(st.nodes).Some? {
      var honest := Shared.MapSome(st.nodes);
      var honest' := Shared.MapSome(st'.nodes);
      assert honest == honest';

      var matches := Concrete.QuorumMatches(st.nodes);
      var id := Seq.Find(matches);

      var eqv := Concrete.MapEqVal(st.nodes, st.nodes[id].v.code.claim.v);
      var eqv' := Concrete.MapEqVal(st'.nodes, st'.nodes[id].v.code.claim.v);

      assert Partition.Sub(eqv, eqv') by {
        reveal Partition.SubOver();
        reveal Concrete.MapEqVal();
      }
      Partition.LessEq(eqv, eqv');

      var matches' := Concrete.QuorumMatches(st'.nodes);
      var id' := Seq.Find(matches');
      Seq.FindFirstTrueAt(matches', id);

      if Concrete.QuorumClaim(st.nodes).v != Concrete.QuorumClaim(st'.nodes).v {
        var eqv1' := eqv';
        var eqv2' := Concrete.MapEqVal(st'.nodes, st'.nodes[id'].v.code.claim.v);

        assert Partition.Sub(eqv1', honest') by {
          reveal Partition.SubOver();
          reveal Concrete.MapEqVal();
        }
        assert Partition.Sub(eqv2', honest') by {
          reveal Partition.SubOver();
          reveal Concrete.MapEqVal();
        }

        Partition.Negate(eqv1', honest');

        assert Partition.Sub(eqv2', Partition.Compl(eqv1', honest')) by {
          reveal Partition.SubOver();
          reveal Concrete.MapEqVal();
          reveal Partition.Compl();
        }
        Partition.LessEq(eqv2', Partition.Compl(eqv1', honest'));
        
        assert false;
      }
      assert Concrete.QuorumClaim(st.nodes) == Concrete.QuorumClaim(st'.nodes);
    } else {
      assert Concrete.Honest(st, trans.dest) && !trans.hasq;

      var honest := Shared.MapSome(st.nodes);
      var honest' := Shared.MapSome(st'.nodes);
      assert honest == honest';
      
      var eqpart := Concrete.MapEqVal(st'.nodes, trans.val);
      var hasq := Quorum.Majority(Partition.Count(honest), Partition.Count(eqpart));

      if Concrete.QuorumClaim(st'.nodes).Some? {
        var matches' := Concrete.QuorumMatches(st'.nodes);
        var id' := Seq.Find(matches');

        var matches := Concrete.QuorumMatches(st.nodes);
        var id := Seq.Find(matches);
        assert Concrete.QuorumMatcher(st.nodes, id') by {
          reveal Concrete.QuorumMatches();

          var eqv := Concrete.MapEqVal(st.nodes, st.nodes[id'].v.code.claim.v);
          var eqv' := Concrete.MapEqVal(st'.nodes, st'.nodes[id'].v.code.claim.v);

          reveal Concrete.MapEqVal();
          assert eqv == eqv';
        }
        Seq.FindFirstTrueAt(matches, id');

        assert false;
      }

      assert Concrete.QuorumClaim(st.nodes) == Concrete.QuorumClaim(st'.nodes);
    }
  }

  lemma QuorumClaimTrans(st: Concrete.State, trans: Concrete.Transition)
    requires Concrete.ClaimqOk(st, trans)
    requires trans.Claim? && Concrete.Honest(st, trans.dest) && trans.hasq
    ensures Concrete.QuorumClaim(Concrete.Next(st, trans).nodes) == Option.Some(trans.val)
  {
    var st' := Concrete.Next(st, trans);

    var honest := Shared.MapSome(st.nodes);
    var honest' := Shared.MapSome(st'.nodes);

    assert honest == honest';

    var eqv1' := Concrete.MapEqVal(st'.nodes, trans.val);
    var hasq := Quorum.Majority(Partition.Count(honest'), Partition.Count(eqv1'));
    assert hasq;

    reveal Concrete.QuorumMatches();
    var matches' := Concrete.QuorumMatches(st'.nodes);
    var id' := Seq.Find(matches');
    Seq.FindFirstTrueAt(matches', trans.dest);
    assert id' <= trans.dest;

    var eqv2' := Concrete.MapEqVal(st'.nodes, Concrete.QuorumClaim(st'.nodes).v);
    assert Quorum.Majority(Partition.Count(honest'), Partition.Count(eqv2'));

    if Concrete.QuorumClaim(st'.nodes).v != trans.val {
      assert Partition.Sub(eqv1', honest') by {
        reveal Partition.SubOver();
        reveal Concrete.MapEqVal();
      }
      assert Partition.Sub(eqv2', honest') by {
        reveal Partition.SubOver();
        reveal Concrete.MapEqVal();
      }

      Partition.Negate(eqv1', honest');

      assert Partition.Sub(eqv2', Partition.Compl(eqv1', honest')) by {
        reveal Partition.SubOver();
        reveal Concrete.MapEqVal();
        reveal Partition.Compl();
      }
      Partition.LessEq(eqv2', Partition.Compl(eqv1', honest'));
      
      assert false;
    }
  }

  lemma AllNodesSentStable(st: Concrete.State, trans: Concrete.Transition)
    requires Concrete.ClaimqOk(st, trans)
    requires Concrete.QuorumClaim(st.nodes).Some?
    requires Concrete.QuorumClaim(Concrete.Next(st, trans).nodes) == Concrete.QuorumClaim(st.nodes)
    requires !trans.Claim? || (Concrete.Honest(st, trans.dest) && !trans.allq)
    ensures Concrete.AllNodesSentVal(st.nodes, Concrete.QuorumClaim(st.nodes).v) == Concrete.AllNodesSentVal(Concrete.Next(st, trans).nodes, Concrete.QuorumClaim(st.nodes).v)
  {
    var st' := Concrete.Next(st, trans);

    var noset := !trans.Claim? || !(Concrete.Honest(st, trans.dest) && st.nodes[trans.dest].v.code.claim.None? && !st.nodes[trans.dest].v.code.phase.Late?);

    reveal Concrete.AllNodesSentVal();
    if noset {
      forall id: nat | Concrete.Honest(st, id)
        ensures st.nodes[id].v.code.claim == st'.nodes[id].v.code.claim
      {
      }
    } else {
      assert Concrete.Honest(st, trans.dest);
      assert !trans.allq;

      var honest := Shared.MapSome(st'.nodes);
      var eqpart := Concrete.MapEqVal(st'.nodes, trans.val);

      var hasq := Quorum.Majority(Partition.Count(honest), Partition.Count(eqpart));
      var allq := Concrete.AllNodesSentVal(st'.nodes, Concrete.QuorumClaim(st'.nodes).v);

      assert honest[trans.dest];
      Partition.Count1(honest);

      if !hasq {
        assert Partition.Sub(eqpart, honest) by {
          reveal Partition.SubOver();
          reveal Concrete.MapEqVal();
        }
        Partition.Negate(eqpart, honest);
        Partition.Count1(Partition.Compl(eqpart, honest));
        var id: nat :| id < |honest| && Partition.Compl(eqpart, honest)[id];
        reveal Partition.Compl();
        assert !allq;
      }
      assert !allq;
      var id: nat :| Concrete.Honest(st, id) && st'.nodes[id].v.code.claim != Option.Some(Concrete.QuorumClaim(st'.nodes).v);
    }
  }

  lemma QuorumTimedOutTrans(st: Concrete.State, trans: Concrete.Transition)
    requires Concrete.TimeoutqOk(st, trans)
    requires QuorumTimeout(st.nodes) || (trans.Timeout? && Concrete.Honest(st, trans.dest) && trans.hasq)
    ensures QuorumTimeout(Concrete.Next(st, trans).nodes)
  {
    var st' := Concrete.Next(st, trans);

    var honest := Shared.MapSome(st.nodes);
    var honest' := Shared.MapSome(st'.nodes);
    var nvpart := Concrete.MapTimedOut(st.nodes);
    var nvpart' := Concrete.MapTimedOut(st'.nodes);

    assert honest == honest';

    if QuorumTimeout(st.nodes) {
      reveal Partition.SubOver();
      reveal Concrete.MapTimedOut();
      Partition.LessEq(nvpart, nvpart');
    } else {
      assert QuorumTimeout(st'.nodes);
    }
  }

  lemma QuorumTimedOutStable(st: Concrete.State, trans: Concrete.Transition)
    requires Concrete.TimeoutqOk(st, trans)
    requires (trans.EarlyTimeout? || trans.Timeout?) ==> (Concrete.Honest(st, trans.dest) && !trans.hasq)
    ensures QuorumTimeout(st.nodes) == QuorumTimeout(Concrete.Next(st, trans).nodes)
  {
    var st' := Concrete.Next(st, trans);

    var honest := Shared.MapSome(st.nodes);
    var honest' := Shared.MapSome(st'.nodes);
    var nvpart := Concrete.MapTimedOut(st.nodes);
    var nvpart' := Concrete.MapTimedOut(st'.nodes);

    assert honest == honest';

    var noset := (!trans.Timeout? && !trans.EarlyTimeout?) || !(Concrete.Honest(st, trans.dest) && st.nodes[trans.dest].v.code.claim.None? && !st.nodes[trans.dest].v.code.phase.Late?);
    if noset {
      reveal Concrete.MapTimedOut();
      forall i: nat | i < |st.nodes|
        ensures Concrete.NoVote(st.nodes, i) == Concrete.NoVote(st'.nodes, i)
      {
      }
      assert nvpart == nvpart';
      assert QuorumTimeout(st.nodes) == QuorumTimeout(Concrete.Next(st, trans).nodes);
    } else {
      assert !trans.hasq;

      assert !Quorum.Majority(Partition.Count(honest'), Partition.Count(nvpart'));

      assert Partition.Sub(nvpart, nvpart') by {
        reveal Partition.SubOver();
        reveal Concrete.MapTimedOut();
      }
      Partition.LessEq(nvpart, nvpart');

      assert QuorumTimeout(st.nodes) == QuorumTimeout(Concrete.Next(st, trans).nodes);
    }
  }

  lemma QuorumClaimNotTimedOut(st: Concrete.State)
    requires Concrete.QuorumClaim(st.nodes).Some?
    ensures !QuorumTimeout(st.nodes)
  {
    var honest := Shared.MapSome(st.nodes);
    var nvpart := Concrete.MapTimedOut(st.nodes);

    var matches := Concrete.QuorumMatches(st.nodes);
    var id := Seq.Find(matches);
    var eqpart := Concrete.MapEqVal(st.nodes, st.nodes[id].v.code.claim.v);

    if QuorumTimeout(st.nodes) {
      assert Quorum.Majority(Partition.Count(honest), Partition.Count(nvpart));
      assert Quorum.Majority(Partition.Count(honest), Partition.Count(eqpart));

      assert Partition.Sub(nvpart, honest) by {
        reveal Partition.SubOver();
        reveal Concrete.MapTimedOut();
      }
      Partition.Negate(nvpart, honest);

      assert Partition.Sub(eqpart, Partition.Compl(nvpart, honest)) by {
        reveal Partition.SubOver();
        reveal Partition.Compl();
        reveal Concrete.MapTimedOut();
        reveal Concrete.MapEqVal();
      }
      Partition.LessEq(eqpart, Partition.Compl(nvpart, honest));
      
      assert false;
    }
  }

  lemma AllNodesSentValStable(st: Concrete.State, trans: Concrete.Transition)
    requires Concrete.QuorumClaim(st.nodes).Some?
    requires Concrete.QuorumClaim(st.nodes) == Concrete.QuorumClaim(Concrete.Next(st, trans).nodes)
    requires Concrete.AllNodesSentVal(st.nodes, Concrete.QuorumClaim(st.nodes).v)
    ensures Concrete.AllNodesSentVal(Concrete.Next(st, trans).nodes, Concrete.QuorumClaim(st.nodes).v)
    ensures InterpretSendt(st.nodes) == InterpretSendt(Concrete.Next(st, trans).nodes)
  {
    reveal Concrete.AllNodesSentVal();
    reveal Concrete.InterpretSendtSeq();
    assert Concrete.InterpretSendtSeq(st.nodes) == Concrete.InterpretSendtSeq(Concrete.Next(st, trans).nodes);
  }

  ghost predicate {:opaque} AllNodesMaxTime(st: Concrete.State) {
    forall id: nat | Concrete.Honest(st, id) :: st.nodes[id].v.sendt <= st.time
  }

  lemma AllNodesSendtValTrans(st: Concrete.State, trans: Concrete.Transition)
    requires Concrete.ClaimqOk(st, trans)
    requires trans.Claim?
    requires Concrete.QuorumClaim(Concrete.Next(st, trans).nodes) == Option.Some(trans.val)
    requires Concrete.AllNodesSentVal(Concrete.Next(st, trans).nodes, trans.val)
    requires trans.hasq
    requires trans.allq
    requires AllNodesMaxTime(Concrete.Next(st, trans))
    ensures InterpretSendt(Concrete.Next(st, trans).nodes) == Option.Some(st.time)
  {
    reveal Concrete.InterpretSendtSeq();
    var st' := Concrete.Next(st, trans);
    var sendt' := Concrete.InterpretSendtSeq(st'.nodes);
    assert sendt'[trans.dest] == st.time;

    var max' := Seq.FindMax(sendt');
    assert max' < |sendt'|;
    Seq.FindMaxAt(sendt', trans.dest);
    assert sendt'[max'] >= st.time;
    reveal AllNodesMaxTime();
    assert sendt'[max'] == st.time;

    assert Concrete.QuorumClaim(st'.nodes).Some?;
    assert Seq.FindMax(sendt') < |sendt'|;

    assert InterpretSendt(st'.nodes).Some?;
    assert InterpretSendt(st'.nodes).v == st.time;
  }

  ghost predicate HonestVoteMatches(st: Concrete.State, src: nat, dest: nat) {
    && Concrete.Honest(st, src)
    && Concrete.Honest(st, dest)
    && src < |st.nodes[dest].v.code.votes|
    && st.nodes[dest].v.code.votes[src].Some?
    ==>
    (Option.Some(st.nodes[dest].v.code.votes[src].v.cand) == st.nodes[src].v.code.claim)
  }

  ghost predicate {:opaque} AllHonestVotesMatch(st: Concrete.State) {
    forall src: nat, dest: nat :: HonestVoteMatches(st, src, dest)
  }

  ghost predicate NodeVotesSize(st: Concrete.State, dest: nat) {
    Concrete.Honest(st, dest) ==> (|st.nodes[dest].v.code.votes| == |st.nodes|)
  }

  ghost predicate {:opaque} NodeVotesSizeMatches(st: Concrete.State) {
    forall dest: nat :: NodeVotesSize(st, dest)
  }

  lemma MessageTrans<Value>(st: Concrete.State, st': Concrete.State, trans: Concrete.Transition)
    requires st' == Concrete.Next(st, trans)
    requires Quorum.Supermajority(|st.nodes|, Partition.Count(Shared.MapSome(st.nodes)))
    requires AllHonestVotesMatch(st')
    requires trans.Message?
    requires Concrete.Honest(st, trans.dest)
    requires NodeVotesSizeMatches(st')
    requires Concrete.QuorumClaim(st'.nodes).Some?
    requires Shared.CheckProof(Shared.MakeProof(st'.nodes[trans.dest].v.code.votes, trans.val))
    ensures Shared.CheckProof(Shared.MakeProof(st'.nodes[trans.dest].v.code.votes, Concrete.QuorumClaim(st'.nodes).v))
  {
    var proof1 := Shared.MakeProof(st'.nodes[trans.dest].v.code.votes, trans.val);
    var part1 := Shared.ProofPartition(proof1);

    var honest := Shared.MapSome(st.nodes);
    var honest' := Shared.MapSome(st'.nodes);

    assert honest == honest';

    assert NodeVotesSize(st', trans.dest) by {
      reveal NodeVotesSizeMatches();
    }

    var part1v := Partition.And(part1, honest);
    assert Partition.Sub(part1v, part1) by {
      reveal Partition.And();
      reveal Partition.SubOver();
    }
    Partition.Negate(part1v, part1);

    assert Partition.Sub(part1v, honest) by {
      reveal Partition.And();
      reveal Partition.SubOver();
    }
    Partition.Negate(part1v, honest);

    var partn := Partition.AllN(|honest|);
    Partition.CountAll(partn);

    Partition.SubAllN(part1);
    Partition.SubAllN(honest);
    Partition.Multiply(part1, honest, partn);

    assert Quorum.Majority(Partition.Count(honest), Partition.Count(part1v));

    var part1x := Concrete.MapEqVal(st'.nodes, trans.val);
    assert Partition.Sub(part1v, part1x) by {
      reveal Shared.MakeProof();
      reveal Shared.ProofPartition();
      reveal Partition.And();
      reveal Partition.SubOver();
      reveal Concrete.MapEqVal();

      forall i: nat | i < |part1v| && part1v[i]
        ensures part1x[i]
      {
        assert HonestVoteMatches(st', i, trans.dest) by {
          reveal AllHonestVotesMatch();
        }
      }
    }
    Partition.LessEq(part1v, part1x);

    if trans.val != Concrete.QuorumClaim(st'.nodes).v {
      var part2x := Concrete.MapEqVal(st'.nodes, Concrete.QuorumClaim(st'.nodes).v);
      assert Quorum.Majority(Partition.Count(honest), Partition.Count(part2x)) by {
        reveal Concrete.QuorumMatches();
      }

      assert Partition.Sub(part1x, honest) by {
        reveal Partition.SubOver();
        reveal Concrete.MapEqVal();
      }
      assert Partition.Sub(part2x, honest) by {
        reveal Partition.SubOver();
        reveal Concrete.MapEqVal();
      }
      Partition.Negate(part1x, honest);

      assert Partition.Sub(part2x, Partition.Compl(part1x, honest)) by {
        reveal Partition.SubOver();
        reveal Partition.Compl();
        reveal Concrete.MapEqVal();
      }
      Partition.LessEq(part2x, Partition.Compl(part1x, honest));

      assert false;
    }

    assert trans.val == Concrete.QuorumClaim(st'.nodes).v;
  }

  lemma MessageStable<Value>(st: Concrete.State, st': Concrete.State, trans: Concrete.Transition)
    requires st' == Concrete.Next(st, trans)
    requires trans.Message?
    requires Concrete.Honest(st, trans.dest)
    requires Concrete.QuorumClaim(st.nodes).Some?
    requires Concrete.QuorumClaim(st.nodes) == Concrete.QuorumClaim(st'.nodes)
    requires Shared.CheckProof(Shared.MakeProof(st.nodes[trans.dest].v.code.votes, trans.val)) || !Shared.CheckProof(Shared.MakeProof(st'.nodes[trans.dest].v.code.votes, trans.val))
    ensures Shared.CheckProof(Shared.MakeProof(st'.nodes[trans.dest].v.code.votes, Concrete.QuorumClaim(st'.nodes).v)) == Shared.CheckProof(Shared.MakeProof(st.nodes[trans.dest].v.code.votes, Concrete.QuorumClaim(st.nodes).v))
  {
    var proof := Shared.MakeProof(st.nodes[trans.dest].v.code.votes, Concrete.QuorumClaim(st.nodes).v);
    var proof' := Shared.MakeProof(st'.nodes[trans.dest].v.code.votes, Concrete.QuorumClaim(st'.nodes).v);

    var part := Shared.ProofPartition(proof);
    var part' := Shared.ProofPartition(proof');

    assert Partition.Sub(part, part') by {
      reveal Shared.MakeProof();
      reveal Shared.ProofPartition();
      reveal Partition.SubOver();
    }
    Partition.LessEq(part, part');

    var proofx := Shared.MakeProof(st.nodes[trans.dest].v.code.votes, trans.val);
    var proofx' := Shared.MakeProof(st'.nodes[trans.dest].v.code.votes, trans.val);

    var partx := Shared.ProofPartition(proofx);
    var partx' := Shared.ProofPartition(proofx');

    assert Partition.Sub(partx, partx') by {
      reveal Shared.MakeProof();
      reveal Shared.ProofPartition();
      reveal Partition.SubOver();
    }
    Partition.LessEq(partx, partx');

    if !Shared.CheckProof(proof') {
      assert !Shared.CheckProof(proof);
    } else if Shared.CheckProof(proofx) {
      if trans.val != Concrete.QuorumClaim(st.nodes).v {
        assert Shared.CheckProof(proof');
        assert Shared.CheckProof(proofx');

        Partition.SubAllN(part');
        Partition.SubAllN(partx');

        Partition.Negate(part', Partition.AllN(|part'|));

        assert Partition.Sub(partx', Partition.Compl(part', Partition.AllN(|part'|))) by {
          reveal Shared.MakeProof();
          reveal Shared.ProofPartition();
          reveal Partition.SubOver();
          reveal Partition.Compl();
        }
        Partition.LessEq(partx', Partition.Compl(part', Partition.AllN(|part'|)));

        assert false;
      }

    } else {
      assert trans.val != Concrete.QuorumClaim(st'.nodes).v;
      reveal Shared.MakeProof();
      assert proof == proof';
    }
  }

  lemma MessageNoClaim(st: Concrete.State, st': Concrete.State, trans: Concrete.Transition, id: nat)
    requires st' == Concrete.Next(st, trans)
    requires trans.Claim?
    requires Quorum.Supermajority(|st.nodes|, Partition.Count(Shared.MapSome(st.nodes)))
    requires AllHonestVotesMatch(st)
    requires Concrete.Honest(st, id)
    requires NodeVotesSizeMatches(st)
    requires Concrete.QuorumClaim(st.nodes).None?
    requires Concrete.QuorumClaim(st'.nodes).Some?
    ensures !Shared.CheckProof(Shared.MakeProof(st'.nodes[id].v.code.votes, Concrete.QuorumClaim(st'.nodes).v))
  {
    var proof := Shared.MakeProof(st.nodes[id].v.code.votes, Concrete.QuorumClaim(st'.nodes).v);
    var proof' := Shared.MakeProof(st'.nodes[id].v.code.votes, Concrete.QuorumClaim(st'.nodes).v);
    if Shared.CheckProof(proof') {
      assert Shared.CheckProof(proof);

      var honest := Shared.MapSome(st.nodes);
      var part := Shared.ProofPartition(proof);
      var partv := Partition.And(part, honest);
      var partn := Partition.AllN(|part|);

      assert NodeVotesSize(st, id) by {
        reveal NodeVotesSizeMatches();
      }

      Partition.SubAllN(part);
      Partition.SubAllN(honest);
      Partition.Multiply(part, honest, partn);

      assert Partition.Sub(partv, part) by {
        reveal Partition.And();
        reveal Partition.SubOver();
      }
      Partition.Negate(partv, part);

      assert Partition.Sub(partv, honest) by {
        reveal Partition.And();
        reveal Partition.SubOver();
      }
      Partition.Negate(partv, honest);

      assert Quorum.Majority(Partition.Count(honest), Partition.Count(partv));

      Partition.Count1(partv);
      var src: nat :| src < |partv| && partv[src];

      assert HonestVoteMatches(st, src, id) by {
        reveal AllHonestVotesMatch();
      }

      reveal Partition.And();
      assert st.nodes[src].v.code.claim.Some? by {
        reveal Shared.MakeProof();
        reveal Shared.ProofPartition();
        assert proof[src].Some?;
      }

      assert st.nodes[src].v.code.claim.v == Concrete.QuorumClaim(st'.nodes).v by {
        reveal Shared.MakeProof();
        reveal Shared.ProofPartition();
      }

      var partx := Concrete.MapEqVal(st.nodes, st.nodes[src].v.code.claim.v);
      assert Partition.Sub(partv, partx) by {
        reveal Shared.MakeProof();
        reveal Shared.ProofPartition();
        reveal Partition.And();
        reveal Partition.SubOver();
        reveal Concrete.MapEqVal();

        forall i: nat | i < |partv| && partv[i]
          ensures partx[i]
        {
          assert HonestVoteMatches(st, i, id) by {
            reveal AllHonestVotesMatch();
          }
        }
      }
      Partition.LessEq(partv, partx);

      reveal Concrete.QuorumMatches();

      var matches := Concrete.QuorumMatches(st.nodes);
      assert matches[src];
      Seq.FindFirstTrueAt(matches, src);

      assert false;
    }
  }

  lemma TimelyPendingProof(delay: nat, st: Concrete.State, sendt: seq<nat>, id: nat)
    requires sendt == Concrete.InterpretSendtSeq(st.nodes)
    requires Quorum.Supermajority(|st.nodes|, Partition.Count(Shared.MapSome(st.nodes)))
    requires NodeVotesSizeMatches(st)
    requires AllHonestVotesMatch(st)
    requires Concrete.AllTimelyPendingComplete(delay, st)
    requires st.stable
    requires Concrete.QuorumClaim(st.nodes).Some?
    requires Concrete.AllNodesSentVal(st.nodes, Concrete.QuorumClaim(st.nodes).v)
    requires Seq.FindMax(sendt) < |sendt|
    requires sendt[Seq.FindMax(sendt)] + delay < st.time
    requires Concrete.Honest(st, id)
    ensures Shared.CheckProof(Shared.MakeProof(st.nodes[id].v.code.votes, Concrete.QuorumClaim(st.nodes).v))
  {
    var proof := Shared.MakeProof(st.nodes[id].v.code.votes, Concrete.QuorumClaim(st.nodes).v);
    var part := Shared.ProofPartition(proof);

    var honest := Shared.MapSome(st.nodes);

    assert Partition.Sub(honest, part) by {
      reveal Shared.MakeProof();
      reveal Shared.ProofPartition();
      reveal Partition.SubOver();

      assert NodeVotesSize(st, id) by {
        reveal NodeVotesSizeMatches();
      }

      forall i: nat | i < |honest| && honest[i]
        ensures part[i]
      {
        assert st.nodes[i].v.code.claim == Concrete.QuorumClaim(st.nodes) by {
          reveal Concrete.AllNodesSentVal();
        }

        assert st.nodes[i].v.sendt == sendt[i] by {
          reveal Concrete.InterpretSendtSeq();
        }
        Seq.FindMaxAt(sendt, i);
        assert Concrete.TimelyPending(delay, st, i, id);
        assert HonestVoteMatches(st, i, id) by {
          reveal AllHonestVotesMatch();
        }
      }
    }
    Partition.LessEq(honest, part);

    assert Quorum.Supermajority(|part|, Partition.Count(part));
  }

  lemma SoundnessInvar(delay: nat, st: Concrete.State, trans: Concrete.Transition)
    requires Invar(st)
    requires Concrete.Invar(delay, st.duration0)(st, trans)
    ensures Invar(Concrete.Next(st, trans))
  {
    reveal AllNodesMaxTime();
    reveal AllHonestVotesMatch();
    reveal NodeVotesSizeMatches();
    reveal NodeClockBoundInvar();
    reveal NodesInvar();

    var st' := Concrete.Next(st, trans);

    assert Quorum.Supermajority(|st.nodes|, Partition.Count(Shared.MapSome(st.nodes)));
    assert AllNodesMaxTime(st);
    assert AllHonestVotesMatch(st);
    assert NodeVotesSizeMatches(st);
    assert NodeClockBoundInvar(st);

    assert Shared.MapSome(st.nodes) == Shared.MapSome(st'.nodes);

    forall dest: nat
      ensures NodeVotesSize(st', dest)
    {
      assert NodeVotesSize(st, dest);
    }

    forall src: nat, dest: nat
      ensures HonestVoteMatches(st', src, dest)
    {
      assert HonestVoteMatches(st, src, dest);
    }

    forall i: nat | Concrete.Honest(st', i) && !st'.nodes[i].v.code.phase.Late?
      ensures st'.nodes[i].v.code.phase.clock <= st'.time
    {
      assert !st.nodes[i].v.code.phase.Late?;
      assert st.nodes[i].v.code.phase.clock <= st.time;
      assert st'.nodes[i].v.code.phase.clock <= st'.time;
    }

    assert Quorum.Supermajority(|st'.nodes|, Partition.Count(Shared.MapSome(st'.nodes)));
    assert AllNodesMaxTime(st');
    assert AllHonestVotesMatch(st');
    assert NodeVotesSizeMatches(st');
    assert NodeClockBoundInvar(st');
  }

  lemma SoundnessLocalDoneMatch(delay: nat, st: Concrete.State, trans: Concrete.Transition)
    requires Invar(st)
    requires Concrete.Invar(delay, st.duration0)(st, trans)
    requires trans.Message?
    requires trans.newpf
    requires Concrete.Honest(st, trans.dest)
    requires Concrete.QuorumClaim(st.nodes) == Concrete.QuorumClaim(Concrete.Next(st, trans).nodes)
    ensures Concrete.QuorumClaim(st.nodes).Some?
    ensures Concrete.QuorumClaim(Concrete.Next(st, trans).nodes).Some?
    ensures trans.val == Concrete.QuorumClaim(Concrete.Next(st, trans).nodes).v
  {
    var st' := Concrete.Next(st, trans);
    var honest := Shared.MapSome(st.nodes);

    var node := st.nodes[trans.dest].v.code;
    var node' := st'.nodes[trans.dest].v.code;

    var proof := Shared.MakeProof(node.votes, trans.val);
    var proof' := Shared.MakeProof(node'.votes, trans.val);

    var part' := Shared.ProofPartition(proof');
    var hp' := Partition.And(honest, part');

    assert !Shared.CheckProof(proof) && Shared.CheckProof(proof');

    assert NodeVotesSize(st, trans.dest) by {
      reveal NodeVotesSizeMatches();
    }

    var alln := Partition.AllN(|honest|);
    Partition.CountAll(alln);
    Partition.SubAllN(honest);
    Partition.SubAllN(part');
    Partition.Multiply(honest, part', alln);
    Partition.AndSub(honest, part');
    Partition.Negate(hp', honest);
    Partition.Negate(hp', part');

    Partition.Count1(hp');
    var src: nat :| src < |hp'| && hp'[src];
    assert |honest| == |part'|;
    assert |hp'| == |part'|;
    assert honest[src] by { reveal Partition.And(); }
    assert part'[src] by { reveal Partition.And(); }

    assert HonestVoteMatches(st, src, trans.dest) by {
      reveal AllHonestVotesMatch();
    }
    assert node'.votes[src].Some? && node'.votes[src].v.cand == trans.val by {
      reveal Shared.MakeProof();
      reveal Shared.ProofPartition();
    }
    assert st.nodes[src].v.code.claim.Some?;

    assert Partition.Sub(hp', Concrete.MapEqVal(st.nodes, st.nodes[src].v.code.claim.v)) by {
      forall i: nat | i < |hp'| && hp'[i]
        ensures Concrete.MapEqVal(st.nodes, st.nodes[src].v.code.claim.v)[i]
      {
        assert HonestVoteMatches(st, i, trans.dest) by {
          reveal AllHonestVotesMatch();
        }
        assert honest[i] by { reveal Partition.And(); }
        assert part'[i] by { reveal Partition.And(); }
        reveal Shared.MakeProof();
        reveal Shared.ProofPartition();
        reveal Concrete.MapEqVal();
      }
      reveal Partition.SubOver();
    }
    Partition.LessEq(hp', Concrete.MapEqVal(st.nodes, st.nodes[src].v.code.claim.v));

    var matches := Concrete.QuorumMatches(st.nodes);
    var id := Seq.Find(matches);
    assert Concrete.QuorumMatcher(st.nodes, src);
    assert matches[src] by { reveal Concrete.QuorumMatches(); }
    Seq.FindFirstTrueAt(matches, src);
    assert matches[id];
    assert Concrete.QuorumMatcher(st.nodes, id) by { reveal Concrete.QuorumMatches(); }

    assert st.nodes[src].v.code.claim == st.nodes[id].v.code.claim by {
      var honest := Shared.MapSome(st.nodes);
      if st.nodes[src].v.code.claim != st.nodes[id].v.code.claim {
        var eqv1' := Concrete.MapEqVal(st.nodes, st.nodes[src].v.code.claim.v);
        var eqv2' := Concrete.MapEqVal(st.nodes, st.nodes[id].v.code.claim.v);

        assert Partition.Sub(eqv1', honest) by {
          reveal Partition.SubOver();
          reveal Concrete.MapEqVal();
        }
        assert Partition.Sub(eqv2', honest) by {
          reveal Partition.SubOver();
          reveal Concrete.MapEqVal();
        }

        Partition.Negate(eqv1', honest);

        assert Partition.Sub(eqv2', Partition.Compl(eqv1', honest)) by {
          reveal Partition.SubOver();
          reveal Concrete.MapEqVal();
          reveal Partition.Compl();
        }
        Partition.LessEq(eqv2', Partition.Compl(eqv1', honest));

        assert false;
      }
    }

    assert Concrete.QuorumClaim(st.nodes).Some?;
    assert trans.val == Concrete.QuorumClaim(st'.nodes).v;
  }

  lemma DecisionEqUnanimous(delay: nat, duration: nat, st: Concrete.State, id: nat)
    requires Concrete.Honest(st, id)
    requires st.nodes[id].v.code.claim.Some?
    requires Concrete.MapEqVal(st.nodes, st.nodes[id].v.code.claim.v) == Shared.MapSome(st.nodes)
    ensures InterpretState(st).decision.Unanimous?
  {
    var honest := Shared.MapSome(st.nodes);
    var eqpart := Concrete.MapEqVal(st.nodes, st.nodes[id].v.code.claim.v);
    assert Concrete.QuorumClaim(st.nodes) == st.nodes[id].v.code.claim by {
      assert eqpart[id] by { reveal Concrete.MapEqVal(); }
      Partition.Count1(eqpart);
      assert Quorum.Majority(Partition.Count(honest), Partition.Count(eqpart));
      assert Concrete.QuorumMatcher(st.nodes, id);

      var matches := Concrete.QuorumMatches(st.nodes);
      assert matches[id] by { reveal Concrete.QuorumMatches(); }
      Seq.FindFirstTrueAt(matches, id);
      var id' := Seq.Find(matches);
      assert matches[id'];
      assert Concrete.QuorumMatcher(st.nodes, id') by { reveal Concrete.QuorumMatches(); }
      assert honest[id'];
      assert eqpart[id'];

      reveal Concrete.MapEqVal();
      assert st.nodes[id'].v.code.claim == st.nodes[id].v.code.claim;
    }
    assert Concrete.AllNodesSentVal(st.nodes, st.nodes[id].v.code.claim.v) by {
      reveal Concrete.AllNodesSentVal();
      reveal Concrete.MapEqVal();
      forall i: nat | i < |st.nodes| && st.nodes[i].Some?
        ensures st.nodes[i].v.code.claim == st.nodes[id].v.code.claim
      {
        assert honest[i];
        assert eqpart[i];
        assert st.nodes[i].v.code.claim == Option.Some(st.nodes[id].v.code.claim.v);
      }
    }
  }

  lemma UnblockedMonotonic(delay: nat, duration: nat, st: Concrete.State, st': Concrete.State, trans: Concrete.Transition)
    requires st' == Concrete.Next(st, trans)
    requires Concrete.Unblocked(st'.nodes)
    ensures Concrete.Unblocked(st.nodes)
  {
    forall i: nat | i < |st.nodes| && st.nodes[i].Some?
      ensures !st.nodes[i].v.code.phase.Late?
    {
      assert i < |st'.nodes|;
      assert st'.nodes[i].Some?;
      assert !st'.nodes[i].v.code.phase.Late? by {
        reveal Concrete.Unblocked();
      }
    }

    assert Concrete.Unblocked(st.nodes) by {
      reveal Concrete.Unblocked();
    }
  }

  lemma SoundnessLocalDeadline(delay: nat, st: Concrete.State, st': Concrete.State, trans: Concrete.Transition, ast: Abstract.State, ast': Abstract.State, atrans: Abstract.Transition)
    requires st' == Concrete.Next(st, trans)
    requires ast == InterpretState(st)
    requires ast' == InterpretState(st')
    requires atrans == InterpretTransition(trans)
    requires Invar(st)
    requires Concrete.Invar(delay, st.duration0)(st, trans)
    requires ast'.decision == Abstract.Next(ast, atrans).decision
    requires atrans.Decide? && (atrans.decision.Provisional? || atrans.decision.Unanimous?) ==> !ast.decision.Failed?
    ensures InterpretState(Concrete.Next(st, trans)).deadline == Abstract.Next(InterpretState(st), InterpretTransition(trans)).deadline
  {
    SoundnessInvar(delay, st, trans);

    assert |st.nodes| == |ast.nodes| by {
      reveal InterpretNodes();
    }

    var duration := Shared.NewViewDuration(peers := |st.nodes|, duration0 := st.duration0, view := st.view);

    var lhs := ast'.deadline;
    var rhs := Abstract.Next(ast, atrans).deadline;

    assert ast'.decision == Abstract.Next(ast, atrans).decision;

    if (trans.Start? || trans.Message?) && ast'.decision == Abstract.Next(ast, atrans).decision {
      forall i: nat | i < |st.nodes| && i != trans.dest
        ensures st.nodes[i] == st'.nodes[i]
      {
      }

      assert Concrete.WaitingNodeIDs(st.nodes) <= Concrete.WaitingNodeIDs(st'.nodes) by {
        reveal Concrete.WaitingNodeIDs();
        if trans.dest in Concrete.WaitingNodeIDs(st.nodes) {
          assert trans.dest in Concrete.WaitingNodeIDs(st'.nodes);
        }
      }

      assert Concrete.WaitingNodeIDs(st'.nodes) == Concrete.WaitingNodeIDs(st.nodes) by {
        reveal Concrete.WaitingNodeIDs();
      }
        reveal Concrete.WaitingNodeIDs();
        if trans.dest in Concrete.WaitingNodeIDs(st.nodes) {
          assert trans.dest in Concrete.WaitingNodeIDs(st'.nodes);
          assert st.nodes[trans.dest].v.code.phase.clock == st'.nodes[trans.dest].v.code.phase.clock;
        }
        reveal Concrete.NodeClocks();
        assert Concrete.NodeClocks(st'.nodes, Concrete.WaitingNodeIDs(st'.nodes)) == Concrete.NodeClocks(st.nodes, Concrete.WaitingNodeIDs(st.nodes));
        assert ast'.decision == ast.decision;
        assert Concrete.Unblocked(st'.nodes) == Concrete.Unblocked(st.nodes) by {
          reveal Concrete.Unblocked();
        }

        assert ast'.deadline == ast.deadline;
    }

    if (trans.Timeout? || trans.EarlyTimeout?) && ast'.decision == Abstract.Next(ast, atrans).decision {
      if trans.hasq {
        assert atrans.decision.Failed?;
        if ast'.decision.Provisional? || ast'.decision.Unanimous? {
          QuorumClaimNotTimedOut(st');
          assert false;
        }
        assert ast'.decision.Failed?;
        assert !Concrete.Unblocked(st'.nodes) by {
          assert QuorumTimeout(st'.nodes);
          var nvpart' := Concrete.MapTimedOut(st'.nodes);
          Partition.Count1(nvpart');
          var id: nat :| id < |nvpart'| && nvpart'[id];
          reveal Concrete.Unblocked();
          if Concrete.Unblocked(st'.nodes) {
            reveal Concrete.MapTimedOut();
            assert false;
          }
        }
        assert lhs == Option.None;

        if atrans.Decide? {
          assert ast.decision.Undecided? || ast.decision.Failed?;
          if ast.decision.Undecided? {
            assert rhs == Option.None;
          } else {
            assert QuorumTimeout(st.nodes);
            var nvpart := Concrete.MapTimedOut(st.nodes);
            Partition.Count1(nvpart);
            var id: nat :| id < |nvpart| && nvpart[id];
            reveal Concrete.Unblocked();
            if Concrete.Unblocked(st.nodes) {
              reveal Concrete.MapTimedOut();
              assert false;
            }

            assert ast.deadline.None?;
            assert rhs == Option.None;
          }
        }
        assert rhs == Option.None;

        assert lhs == rhs;
      } else {
        reveal Concrete.NodeClocks();
        reveal Concrete.WaitingNodeIDs();

        if ast.deadline.None? {
          assert !Concrete.Unblocked(st.nodes) || (ast.decision.Unanimous? || ast.decision.Failed?);
          if !Concrete.Unblocked(st.nodes) {
            if Concrete.Unblocked(st'.nodes) {
              UnblockedMonotonic(delay, duration, st, st', trans);
              assert false;
            }
            assert !Concrete.Unblocked(st'.nodes);
            assert lhs == rhs;
          } else {
            assert ast.decision.Unanimous? || ast.decision.Failed?;
            assert lhs == rhs;
          }
        } else {
          if ast'.deadline.None? {
            assert lhs == rhs;
          } else {
            assert Concrete.WaitingNodeIDs(st'.nodes) <= Concrete.WaitingNodeIDs(st.nodes);
            if |Concrete.WaitingNodeIDs(st'.nodes)| == 0 {
              var clocks := Concrete.NodeClocks(st.nodes, Concrete.WaitingNodeIDs(st.nodes));
              var clocks' := Concrete.NodeClocks(st'.nodes, Concrete.WaitingNodeIDs(st'.nodes));

              assert Concrete.EarliestClock(st'.nodes) == 0;

              assert ast.deadline.v == Concrete.EarliestClock(st.nodes) + duration;

              assert Concrete.Unblocked(st.nodes);
              assert Concrete.Unblocked(st'.nodes);

              assert |clocks'| == 0;
              if |clocks| == 0 {
                assert Concrete.EarliestClock(st'.nodes) >= Concrete.EarliestClock(st.nodes);
              } else {
                assert |clocks| != 0;

                var time :| time in clocks;
                reveal Concrete.NodeClocks();
                reveal Concrete.WaitingNodeIDs();
                var id: nat :| id in Concrete.WaitingNodeIDs(st.nodes) && st.nodes[id].v.code.phase.clock == time;

                assert !st.nodes[id].v.code.phase.Late?;

                if !st'.nodes[id].v.code.phase.Late? {
                  assert id in Concrete.WaitingNodeIDs(st'.nodes);
                  assert false;
                }
                assert st'.nodes[id].v.code.phase.Late?;

                reveal Concrete.Unblocked();

                assert false;
              }
            } else {
              reveal Set.Min();

              var clocks := Concrete.NodeClocks(st.nodes, Concrete.WaitingNodeIDs(st.nodes));
              var clocks' := Concrete.NodeClocks(st'.nodes, Concrete.WaitingNodeIDs(st'.nodes));

              var early := Concrete.EarliestClock(st.nodes);
              var early' := Concrete.EarliestClock(st'.nodes);

              var idx :| idx in Concrete.WaitingNodeIDs(st.nodes);
              assert st.nodes[idx].v.code.phase.clock in clocks;
              var idx' :| idx' in Concrete.WaitingNodeIDs(st'.nodes);
              assert st'.nodes[idx'].v.code.phase.clock in clocks';

              assert |clocks'| > 0;
              assert early' == Set.PickMin(clocks');

              assert Set.Min(clocks', early');
              assert early' in clocks';

              var id :| id in Concrete.WaitingNodeIDs(st'.nodes) && st'.nodes[id].v.code.phase.clock == early';
              assert st.nodes[id].v.code.phase.clock <= early';
              assert st.nodes[id].v.code.phase.clock in clocks;
              assert early <= st.nodes[id].v.code.phase.clock;

              assert Concrete.EarliestClock(st'.nodes) >= Concrete.EarliestClock(st.nodes);
            }
            if trans.EarlyTimeout? {
              assert !Concrete.Unblocked(st'.nodes) by {
                if Concrete.Unblocked(st'.nodes) {
                  reveal Concrete.EarlyTimeoutOk();
                  reveal Concrete.Unblocked();
                  var i: nat :| Concrete.Honest(st, i) && st.nodes[i].v.code.phase.Late?;
                  assert false;
                }
              }
            }
            assert lhs == rhs;
          }
        }
      }
    }

    if trans.Claim? {
      assert (atrans.Decide? && (atrans.decision.Provisional? || atrans.decision.Unanimous?) ==> !ast.decision.Failed?);

      assert Concrete.EarliestClock(st.nodes) == Concrete.EarliestClock(st'.nodes) by {
        assert Concrete.WaitingNodeIDs(st.nodes) == Concrete.WaitingNodeIDs(st'.nodes) by {
          reveal Concrete.WaitingNodeIDs();
        }
        assert Concrete.NodeClocks(st.nodes, Concrete.WaitingNodeIDs(st.nodes)) == Concrete.NodeClocks(st'.nodes, Concrete.WaitingNodeIDs(st'.nodes)) by {
          reveal Concrete.NodeClocks();
        }
      }

      if trans.hasq && trans.allq {
        assert atrans.decision.Unanimous?;
        assert Abstract.Next(ast, atrans).decision.Unanimous?;

        assert Concrete.AllNodesSentVal(st'.nodes, trans.val);
        assert Concrete.Unblocked(st.nodes) == Concrete.Unblocked(st'.nodes) by {
          reveal Concrete.Unblocked();

          if Concrete.Unblocked(st.nodes) {
            assert (forall i: nat | i < |st'.nodes| && st'.nodes[i].Some? :: !st'.nodes[i].v.code.phase.Late?);
          }

          if Concrete.Unblocked(st'.nodes) {
            forall i: nat | i < |st.nodes| && st.nodes[i].Some?
              ensures !st.nodes[i].v.code.phase.Late?
            {
              assert !st'.nodes[i].v.code.phase.Late?;
            }
          }

          assert Concrete.Unblocked(st.nodes) ==> Concrete.Unblocked(st'.nodes);
          assert Concrete.Unblocked(st.nodes) <== Concrete.Unblocked(st'.nodes);
        }

        assert lhs == ast.deadline;
        assert rhs == ast.deadline;

        assert lhs == rhs;
      } else {
        if ast'.deadline.None? {
          assert !Concrete.Unblocked(st'.nodes) || (ast'.decision.Unanimous? || ast'.decision.Failed?);
          if !Concrete.Unblocked(st'.nodes) {
            assert trans.deadline.None?;

            assert !Concrete.Unblocked(st.nodes) by {
              reveal Concrete.Unblocked();
            }

            assert lhs.None?;
            if atrans.Decide? {
              if atrans.decision.Provisional? {
                assert trans.hasq;
                assert ast.deadline.None?;
                assert rhs.None?;
              } else if atrans.decision.Failed? {
                assert rhs.None?;
              } else {
                assert rhs.None?;
              }
            } else {
              assert rhs.None?;
            }

            assert lhs.Some? == rhs.Some?;
            if lhs.Some? {
              assert lhs.v == rhs.v;
            }
          } else {
            reveal Concrete.Unblocked();

            if ast'.decision.Failed? {
              var nvpart' := Concrete.MapTimedOut(st'.nodes);
              assert QuorumTimeout(st'.nodes);
              Partition.Count1(nvpart');
              var i: nat :| i < |nvpart'| && nvpart'[i];
              assert Concrete.NoVote(st'.nodes, i) by {
                reveal Concrete.MapTimedOut();
              }
              assert false;
            }

            assert !ast'.decision.Failed?;
            assert ast.decision.Unanimous?;

            assert lhs.Some? == rhs.Some?;
            if lhs.Some? {
              assert lhs.v == rhs.v;
            }
          }

          assert lhs.Some? == rhs.Some?;
          if lhs.Some? {
            assert lhs.v == rhs.v;
          }

          assert lhs == rhs;
        } else {
          assert ast'.deadline.Some?;

          assert Concrete.Unblocked(st'.nodes);

          if ast.deadline.None? {
            assert !Concrete.Unblocked(st.nodes);
            UnblockedMonotonic(delay, duration, st, st', trans);
            assert false;
          }

          if (ast'.decision.Unanimous? || ast'.decision.Failed?) {
            assert lhs.Some?;
            if ast.deadline.None? {
              if atrans.Decide? {
                assert rhs.Some?;
              } else {
                assert atrans.Timeout?;
                assert rhs.Some?;
              }
            } else {
              assert rhs.Some?;
            }              
                
            assert lhs.Some? == rhs.Some?;
            if lhs.Some? {
              assert lhs.v == rhs.v;
            }
            assert lhs == rhs;
          } else {

            assert ast.deadline.Some?;

            assert trans.deadline.Some?;

            assert lhs.Some?;
            assert rhs.Some?;

            var clocks := Concrete.NodeClocks(st.nodes, Concrete.WaitingNodeIDs(st.nodes));
            var clocks' := Concrete.NodeClocks(st'.nodes, Concrete.WaitingNodeIDs(st'.nodes));

            if |clocks'| == 0 {
              assert Concrete.EarliestClock(st'.nodes) == 0;

              assert Concrete.Unblocked(st.nodes);
              assert Concrete.Unblocked(st'.nodes);

              if |clocks| != 0 {
                var ids := Concrete.WaitingNodeIDs(st.nodes);
                var ids' := Concrete.WaitingNodeIDs(st'.nodes);

                assert ids == ids' by {
                  reveal Concrete.WaitingNodeIDs();
                }

                if |ids'| != 0 {
                  var id :| id in ids';
                  reveal Concrete.NodeClocks();
                  reveal Concrete.WaitingNodeIDs();
                  assert st'.nodes[id].v.code.phase.clock in clocks';
                  assert false;
                }
                assert |ids'| == 0;
                assert |ids| == 0;
                assert |clocks| == 0 by {
                  reveal Concrete.NodeClocks();
                }
                assert false;

                assert false;
              }
              assert |clocks| == 0;

              assert ast.deadline.v == duration;
            } else {
              var early := Concrete.EarliestClock(st.nodes);
              var early' := Concrete.EarliestClock(st'.nodes);

              reveal Concrete.WaitingNodeIDs();
              reveal Concrete.NodeClocks();

              var idx :| idx in Concrete.WaitingNodeIDs(st.nodes);
              assert st.nodes[idx].v.code.phase.clock in clocks;
              var idx' :| idx' in Concrete.WaitingNodeIDs(st'.nodes);
              assert st'.nodes[idx'].v.code.phase.clock in clocks';

              assert |clocks'| > 0;
              assert early' == Set.PickMin(clocks');

              assert early' in clocks';

              var id :| id in Concrete.WaitingNodeIDs(st'.nodes) && st'.nodes[id].v.code.phase.clock == early';
              assert st.nodes[id].v.code.phase.clock <= early';
              assert st.nodes[id].v.code.phase.clock in clocks;

              assert early == Set.PickMin(clocks);
              reveal Set.Min();
              assert early <= st.nodes[id].v.code.phase.clock;

              assert Concrete.EarliestClock(st'.nodes) >= Concrete.EarliestClock(st.nodes);
            }
            assert lhs.v == rhs.v;

            assert lhs == rhs;
          }

          assert lhs == rhs;
        }
        assert lhs == rhs;
      }
    }

    if trans.Tick? {
      assert Concrete.NodeClocks(st'.nodes, Concrete.WaitingNodeIDs(st'.nodes)) == Concrete.NodeClocks(st.nodes, Concrete.WaitingNodeIDs(st.nodes)) by {
        reveal Concrete.NodeClocks();
        reveal Concrete.WaitingNodeIDs();
      }

      assert st.delay == delay;

      assert Concrete.MapTimedOut(st.nodes) == Concrete.MapTimedOut(st'.nodes) by {
        reveal Concrete.MapTimedOut();
      }

      reveal Concrete.NodeClocks();
      reveal Concrete.WaitingNodeIDs();
      assert lhs == rhs;
    }

    if trans.Noop? {
      assert lhs == rhs;
    } else if trans.Stabilize? {
      assert lhs == rhs;
    } else if trans.Tick? {
      assert lhs == rhs;
    } else if trans.Timeout? {
      assert lhs == rhs;
    } else if trans.Start? {
      assert lhs == rhs;
    } else if trans.Claim? {
      assert lhs == rhs;
    } else if trans.Message? {
      assert lhs == rhs;
    }
  }

  lemma SoundnessLocalDeadlineInvar(delay: nat, st: Concrete.State, trans: Concrete.Transition)
    requires NodeClockBoundInvar(Concrete.Next(st, trans))
    requires Concrete.Invar(delay, st.duration0)(st, trans)
    ensures var atrans := InterpretTransition(trans); (atrans.Timeout? && atrans.deadline.Some? ==> atrans.deadline.v <= st.time + 1)
  {
    var st' := Concrete.Next(st, trans);
    var atrans := InterpretTransition(trans);
    if atrans.Timeout? && atrans.deadline.Some? {
      assert atrans.deadline.v == Concrete.EarliestClock(st'.nodes);

      var clocks' := Concrete.NodeClocks(st'.nodes, Concrete.WaitingNodeIDs(st'.nodes));
      if |clocks'| == 0 {
        assert Concrete.EarliestClock(st'.nodes) <= st.time + 1;
      } else {
        assert Concrete.EarliestClock(st'.nodes) == Set.PickMin(clocks');
        assert Concrete.EarliestClock(st'.nodes) in clocks';
        reveal Concrete.NodeClocks();
        reveal Concrete.WaitingNodeIDs();
        var id :| id in Concrete.WaitingNodeIDs(st'.nodes) && st'.nodes[id].v.code.phase.clock == Concrete.EarliestClock(st'.nodes);
        reveal NodeClockBoundInvar();
        assert Concrete.EarliestClock(st'.nodes) <= st.time + 1;
      }
      assert atrans.deadline.v <= st.time + 1;
    }
  }

  lemma SoundnessLocalFailedBound(delay: nat, st: Concrete.State, trans: Concrete.Transition)
    requires Invar(st)
    requires Concrete.Invar(delay, st.duration0)(st, trans)
    requires InterpretTransition(trans).Decide?
    requires InterpretState(st).deadline.Some?
    requires InterpretState(st).time < InterpretState(st).deadline.v
    ensures !InterpretTransition(trans).decision.Failed?
  {
    SoundnessInvar(delay, st, trans);

    var duration := Shared.NewViewDuration(peers := |st.nodes|, duration0 := st.duration0, view := st.view);

    var ast := InterpretState(st);
    var atrans := InterpretTransition(trans);

    assert |st.nodes| == |ast.nodes| by {
      reveal InterpretNodes();
    }

    if atrans.decision.Failed? {
      assert trans.Timeout? || trans.EarlyTimeout?;
      assert trans.hasq;

      var st' := Concrete.Next(st, trans);

      var honest := Shared.MapSome(st'.nodes);
      var nvpart := Concrete.MapTimedOut(st'.nodes);

      var hasq := Quorum.Majority(Partition.Count(honest), Partition.Count(nvpart));

      assert Quorum.Majority(Partition.Count(honest), Partition.Count(nvpart));
      Partition.Count1(nvpart);
      var k: nat :| k < |nvpart| && nvpart[k];
      assert Concrete.NoVote(st'.nodes, k) by { reveal Concrete.MapTimedOut(); }

      assert st.time < InterpretState(st).deadline.v;
      assert st.time < Concrete.EarliestClock(st.nodes) + duration;
      assert st'.nodes[k].v.code.phase.Late?;

      assert Concrete.Unblocked(st.nodes);
      if st.nodes[k].v.code.phase.Late? {
        assert Concrete.NoVote(st.nodes, k);
        reveal Concrete.Unblocked();
        assert false;
      }
      assert !st.nodes[k].v.code.phase.Late?;

      var clocks := Concrete.NodeClocks(st.nodes, Concrete.WaitingNodeIDs(st.nodes));
      assert k in Concrete.WaitingNodeIDs(st.nodes) by { reveal Concrete.WaitingNodeIDs(); }
      assert st.nodes[k].v.code.phase.clock in clocks by { reveal Concrete.NodeClocks(); }
      reveal Set.Min();
      assert Concrete.EarliestClock(st.nodes) <= st.nodes[k].v.code.phase.clock;

      assert st.time < st.nodes[k].v.code.phase.clock + duration;

      assert trans.dest == k;

      assert st.nodes[k].v.code.duration0 == st.duration0 by { reveal NodesInvar(); }
      assert st.nodes[k].v.code.view == st.view by { reveal NodesInvar(); }
      assert |st.nodes[k].v.code.votes| == |st.nodes| by { reveal NodesInvar(); }

      if trans.Timeout? {
        assert false;
      } else {
        assert exists i: nat | Concrete.Honest(st, i) :: st.nodes[i].v.code.phase.Late? by {
          reveal Concrete.EarlyTimeoutOk();
        }
        var i: nat :| Concrete.Honest(st, i) && st.nodes[i].v.code.phase.Late?;

        assert !Concrete.Unblocked(st.nodes) by {
          reveal Concrete.Unblocked();
        }
        assert InterpretState(st).deadline.None?;
        assert false;
      }
    }
  }

  lemma SoundnessCompatible(delay: nat, st: Concrete.State, trans: Concrete.Transition)
    requires Invar(st)
    requires Concrete.Invar(delay, st.duration0)(st, trans)
    ensures InterpretState(Concrete.Next(st, trans)) == Abstract.Next(InterpretState(st), InterpretTransition(trans))
  {
    SoundnessInvar(delay, st, trans);

    var st' := Concrete.Next(st, trans);

    var ast := InterpretState(st);
    var ast' := InterpretState(st');

    var atrans := InterpretTransition(trans);

    var deadline := if ast.decision.Unanimous? then ast.decision.sendt + (ast.delay + 1) else 0;

    var conddec := ast'.decision == Abstract.Next(ast, atrans).decision;
    var condexcl := (atrans.Decide? && (atrans.decision.Provisional? || atrans.decision.Unanimous?) ==> !ast.decision.Failed?);
    if conddec && condexcl {
      SoundnessLocalDeadline(delay, st, st', trans, ast, ast', atrans);
    }

    assert AllNodesMaxTime(st');
    assert Quorum.Supermajority(|st.nodes|, Partition.Count(Shared.MapSome(st.nodes)));
    assert AllHonestVotesMatch(st);
    assert AllHonestVotesMatch(st');
    assert NodeVotesSizeMatches(st);
    assert NodeVotesSizeMatches(st');

    if Concrete.QuorumClaim(st.nodes).Some? || !trans.Claim? || (Concrete.Honest(st, trans.dest) && !trans.hasq) {
      QuorumClaimStable(st, trans);
    }

    if (!trans.Claim? || (Concrete.Honest(st, trans.dest) && !trans.allq)) && Concrete.QuorumClaim(st.nodes).Some? {
      AllNodesSentStable(st, trans);
    }

    if QuorumTimeout(st.nodes) || (trans.Timeout? && Concrete.Honest(st, trans.dest) && trans.hasq) {
      QuorumTimedOutTrans(st, trans);
    }

    if (trans.Timeout? || trans.EarlyTimeout?) ==> (Concrete.Honest(st, trans.dest) && !trans.hasq) {
      QuorumTimedOutStable(st, trans);
    }

    if Concrete.QuorumClaim(st'.nodes).Some? {
      QuorumClaimNotTimedOut(st');
    }

    if QuorumTimeout(st.nodes) {
      assert QuorumTimeout(st'.nodes);
    }

    if !trans.Timeout? && !trans.EarlyTimeout? {
      assert QuorumTimeout(st.nodes) == QuorumTimeout(st'.nodes);
    }

    if !trans.Claim? {
      assert Concrete.QuorumClaim(st.nodes) == Concrete.QuorumClaim(st'.nodes);
      if Concrete.QuorumClaim(st.nodes).Some? {
        assert Concrete.AllNodesSentVal(st.nodes, Concrete.QuorumClaim(st.nodes).v) == Concrete.AllNodesSentVal(st'.nodes, Concrete.QuorumClaim(st.nodes).v);
      }
    }

    if Concrete.QuorumClaim(st.nodes).Some? && Concrete.AllNodesSentVal(st.nodes, Concrete.QuorumClaim(st.nodes).v) {
      AllNodesSentValStable(st, trans);
    }

    var lhs := ast'.decision;
    var rhs := Abstract.Next(ast, atrans).decision;


    if trans.Claim? && Concrete.Honest(st, trans.dest) {
      var newset := st.nodes[trans.dest].v.code.claim.None? && !st.nodes[trans.dest].v.code.phase.Late?;

      if trans.hasq {
        QuorumClaimTrans(st, trans);

        if !trans.allq {
          if Concrete.QuorumClaim(st.nodes).Some? {
            assert Concrete.AllNodesSentVal(st.nodes, Concrete.QuorumClaim(st.nodes).v) == Concrete.AllNodesSentVal(st'.nodes, Concrete.QuorumClaim(st.nodes).v);
          }
        }

        if trans.allq {
          assert st' == Concrete.Next(st, trans);
          assert Concrete.AllNodesSentVal(st'.nodes, Concrete.QuorumClaim(st'.nodes).v);

          AllNodesSendtValTrans(st, trans);

          assert InterpretSendt(st'.nodes) == Option.Some(st.time);

          assert ast'.decision.Unanimous?;
        }

        assert lhs == rhs;
      } else {
        assert Concrete.QuorumClaim(st.nodes) == Concrete.QuorumClaim(st'.nodes);
        assert !trans.allq;

        if !trans.allq {
          assert ast'.decision == ast.decision;
        }

        assert lhs == rhs;
      }
    }

    if trans.Timeout? && Concrete.Honest(st, trans.dest) {
      if trans.hasq {
        assert QuorumTimeout(st'.nodes);
      } else {
        assert QuorumTimeout(st.nodes) == QuorumTimeout(st'.nodes);
      }
    }

    if trans.Noop? {
      assert lhs == rhs;
    } else if trans.Stabilize? {
      assert lhs == rhs;
    } else if trans.Tick? {
      assert lhs == rhs;
    } else if trans.Timeout? {
      assert lhs == rhs;
    } else if trans.Start? {
      assert lhs == rhs;
    } else if trans.Claim? {
      assert lhs == rhs;
    } else if trans.Message? {
      assert lhs == rhs;
    }

    if trans.Message? && Concrete.Honest(st, trans.dest) {
      var claim' := Concrete.QuorumClaim(st'.nodes);
      var node' := st'.nodes[trans.dest].v;
      if claim'.Some? {
        var proof := Shared.MakeProof(node'.code.votes, claim'.v);
        if Shared.CheckProof(proof) {
          assert InterpretNode(claim', node').done;
        } else {
          assert !InterpretNode(claim', node').done;
        }
      } else {
        assert !InterpretNode(claim', node').done;
      }
    }

    assert |ast'.nodes| == |st.nodes| by {
      reveal InterpretNodes();
    }
    assert |Abstract.Next(ast, atrans).nodes| == |st.nodes| by {
      reveal InterpretNodes();
    }

    if trans.Noop? || trans.Stabilize? || trans.Tick? {
      assert ast'.nodes == Abstract.Next(ast, atrans).nodes;
    } else {
      if Concrete.Honest(st, trans.dest) {
        var lhs := ast'.nodes[trans.dest];
        var rhs := Abstract.Next(ast, atrans).nodes[trans.dest];

        assert lhs.Some? == rhs.Some? by {
          reveal InterpretNodes();
        }
        assert lhs.Some? == Concrete.Honest(st, trans.dest) by {
          reveal InterpretNodes();
        }

        if trans.Message? {
          assert lhs.Some?;
          assert ast'.nodes[trans.dest].v == InterpretNode(Concrete.QuorumClaim(st'.nodes), st'.nodes[trans.dest].v) by {
            reveal InterpretNodes();
          }
          assert ast.nodes[trans.dest].v == InterpretNode(Concrete.QuorumClaim(st.nodes), st.nodes[trans.dest].v) by {
            reveal InterpretNodes();
          }

          assert NodeVotesSize(st, trans.dest) by {
            reveal NodeVotesSizeMatches();
          }

          var node := st.nodes[trans.dest].v.code;
          var node' := st'.nodes[trans.dest].v.code;

          var proof := Shared.MakeProof(node.votes, trans.val);
          var proof' := Shared.MakeProof(node'.votes, trans.val);

          if !Shared.CheckProof(proof) && Shared.CheckProof(proof') {
            SoundnessLocalDoneMatch(delay, st, trans);
          }

          if Concrete.QuorumClaim(st'.nodes).Some? {
            var proofx := Shared.MakeProof(node.votes, Concrete.QuorumClaim(st.nodes).v);
            var proofx' := Shared.MakeProof(node'.votes, Concrete.QuorumClaim(st'.nodes).v);

            if Shared.CheckProof(proof') {
              MessageTrans(st, st', trans);
              assert Shared.CheckProof(proofx');
              assert lhs.v.done;
            } else {
              MessageStable(st, st', trans);
              assert Shared.CheckProof(proofx') == Shared.CheckProof(proofx);
              assert lhs.v.done == Shared.CheckProof(proofx);
            }
          } else {
            assert !lhs.v.done;
          }

          if Concrete.QuorumClaim(st.nodes).Some? {
            assert Concrete.QuorumClaim(st.nodes).Some?;
            if !Shared.CheckProof(proof) && Shared.CheckProof(proof') {
              assert lhs.v.done;
              assert atrans.Done?;
              assert rhs.v.done;
            } else {
              var proofx := Shared.MakeProof(node.votes, Concrete.QuorumClaim(st.nodes).v);
              var proofx' := Shared.MakeProof(node'.votes, Concrete.QuorumClaim(st'.nodes).v);

              MessageStable(st, st', trans);
              assert Shared.CheckProof(proofx) == Shared.CheckProof(proofx');
              assert ast'.nodes[trans.dest].v.done == ast.nodes[trans.dest].v.done;
            }
          } else {
            assert ast'.nodes[trans.dest].v.done == ast.nodes[trans.dest].v.done;
          }
          assert lhs.v.done == rhs.v.done;
          assert lhs == rhs;
        }

        if trans.Claim? {
          assert ast'.nodes == Abstract.Next(ast, atrans).nodes by {
            reveal Abstract.AllHonestComplete();
            reveal InterpretNodes();
            forall i: nat | i < |st.nodes| && st.nodes[i].Some?
              ensures ast'.nodes[i].v.done == ast.nodes[i].v.done
            {
              var node := st.nodes[trans.dest].v.code;
              var node' := st'.nodes[trans.dest].v.code;

              if Concrete.QuorumClaim(st.nodes).Some? {
                var proofx := Shared.MakeProof(node.votes, Concrete.QuorumClaim(st.nodes).v);
                var proofx' := Shared.MakeProof(node'.votes, Concrete.QuorumClaim(st'.nodes).v);
                assert Shared.CheckProof(proofx) == Shared.CheckProof(proofx');
                assert ast'.nodes[i].v.done == ast.nodes[i].v.done;
              } else {
                if Concrete.QuorumClaim(st'.nodes).Some? {
                  MessageNoClaim(st, st', trans, i);

                  var proofx' := Shared.MakeProof(st'.nodes[i].v.code.votes, Concrete.QuorumClaim(st'.nodes).v);

                  assert ast'.nodes[i].v == InterpretNode(Concrete.QuorumClaim(st'.nodes), st'.nodes[i].v);
                  
                  assert Shared.CheckProof(proofx') == ast'.nodes[i].v.done;
                  assert !Shared.CheckProof(proofx');
                  assert !ast'.nodes[i].v.done;
                } else {
                  assert !ast'.nodes[i].v.done;
                }
                assert ast'.nodes[i].v.done == ast.nodes[i].v.done;
              }
            }
          }              
        }

        assert ast'.nodes == Abstract.Next(ast, atrans).nodes by {
          reveal InterpretNodes();
        }
      }
      assert ast'.nodes == Abstract.Next(ast, atrans).nodes;
    }
  }

  lemma SoundnessLocal(delay: nat, st: Concrete.State, trans: Concrete.Transition)
    requires Invar(st)
    requires Concrete.Invar(delay, st.duration0)(st, trans)
    ensures Abstract.Invar(delay, st.duration0)(InterpretState(st), InterpretTransition(trans))
    ensures Invar(Concrete.Next(st, trans))
    ensures InterpretState(Concrete.Next(st, trans)) == Abstract.Next(InterpretState(st), InterpretTransition(trans))
  {
    SoundnessInvar(delay, st, trans);
    SoundnessCompatible(delay, st, trans);

    var st' := Concrete.Next(st, trans);

    var ast := InterpretState(st);
    var ast' := InterpretState(st');

    var atrans := InterpretTransition(trans);

    var deadline := if ast.decision.Unanimous? then ast.decision.sendt + (ast.delay + 1) else 0;

    assert |st.nodes| == |ast.nodes| by {
      reveal InterpretNodes();
    }

    if !Abstract.DeadlinesMatch(atrans) {
      assert atrans.Timeout? || (atrans.Decide? && atrans.decision.Failed?);
      if atrans.Timeout? {
      } else {
        assert (atrans.Decide? && atrans.decision.Failed?);
        assert Abstract.ExtractDeadline(atrans).None?;

        var honest := Shared.MapSome(st'.nodes);
        var nvpart := Concrete.MapTimedOut(st'.nodes);
        assert Quorum.Majority(Partition.Count(honest), Partition.Count(nvpart));
        Partition.Count1(nvpart);
        var i: nat :| i < |nvpart| && nvpart[i];
        reveal Concrete.MapTimedOut();
        reveal Concrete.Unblocked();
        assert !Concrete.Unblocked(st'.nodes);
        assert ast'.deadline.None?;
        assert Abstract.ExtractDeadline(atrans) == ast'.deadline;
      }
    }

    if atrans.Timeout? || atrans.Decide? {
      assert trans.Timeout? || trans.EarlyTimeout? || trans.Claim?;
      if trans.Timeout? {
      } else if trans.EarlyTimeout? {
        assert atrans.deadlineq.None?;
        reveal Concrete.EarlyTimeoutOk();
        var i: nat :| Concrete.Honest(st, i) && st.nodes[i].v.code.phase.Late?;
        reveal Concrete.Unblocked();
        assert ast.deadline.None?;
        assert atrans.deadlineq == ast.deadline;
      } else {
        assert trans.Claim?;
      }
    }

    if (atrans.Done? || atrans.Timeout? || atrans.Decide? || atrans.Noop?) {
      assert Concrete.TimelyVoted(st) == Abstract.TimelyVoted(ast);

      assert trans.timely == Concrete.TimelyVoted(st);
      assert atrans.timely == Abstract.TimelyVoted(ast);
    }

    assert ((atrans.Done? || atrans.Timeout? || atrans.Decide? || atrans.Noop?) ==> atrans.timely == Abstract.TimelyVoted(ast));

    if ast' == Abstract.Next(ast, atrans) && atrans.Decide? && atrans.decision.Unanimous? {
      assert trans.Claim? && trans.hasq && trans.allq;
      QuorumClaimTrans(st, trans);
      AllNodesSendtValTrans(st, trans);
      assert ast'.decision.Unanimous?;

      assert !Concrete.AllNodesSentVal(st.nodes, Concrete.QuorumClaim(st'.nodes).v) by {
        assert Concrete.AllNodesSentVal(st'.nodes, Concrete.QuorumClaim(st'.nodes).v);
        reveal Concrete.AllNodesSentVal();
      }

      QuorumTimedOutStable(st, trans);
      if ast.decision.Failed? {
        assert ast'.decision.Failed?;
        assert false;
      }
      assert !ast.decision.Failed?;
      assert !ast.decision.Unanimous?;
      assert !InterpretDecision(st.delay, st.nodes).Failed?;
      assert !InterpretDecision(st.delay, st.nodes).Unanimous?;
      
      assert InterpretDecision(st.delay, st.nodes).Undecided? || InterpretDecision(st.delay, st.nodes).Provisional?;
      assert ast.deadline == InterpretDeadline(st);

      assert (ast.decision.Undecided? || ast.decision.Provisional?);
    }

    var conddec := ast'.decision == Abstract.Next(ast, atrans).decision;
    var condexcl := (atrans.Decide? && (atrans.decision.Provisional? || atrans.decision.Unanimous?) ==> !ast.decision.Failed?);
    if conddec && condexcl {
      SoundnessLocalDeadline(delay, st, st', trans, ast, ast', atrans);
    }

    assert AllNodesMaxTime(st');
    assert Quorum.Supermajority(|st.nodes|, Partition.Count(Shared.MapSome(st.nodes)));
    assert AllHonestVotesMatch(st);
    assert AllHonestVotesMatch(st');
    assert NodeVotesSizeMatches(st);
    assert NodeVotesSizeMatches(st');

    if Concrete.QuorumClaim(st.nodes).Some? || !trans.Claim? || (Concrete.Honest(st, trans.dest) && !trans.hasq) {
      QuorumClaimStable(st, trans);
    }

    if (!trans.Claim? || (Concrete.Honest(st, trans.dest) && !trans.allq)) && Concrete.QuorumClaim(st.nodes).Some? {
      AllNodesSentStable(st, trans);
    }

    if QuorumTimeout(st.nodes) || (trans.Timeout? && Concrete.Honest(st, trans.dest) && trans.hasq) {
      QuorumTimedOutTrans(st, trans);
    }

    if (trans.Timeout? || trans.EarlyTimeout?) ==> (Concrete.Honest(st, trans.dest) && !trans.hasq) {
      QuorumTimedOutStable(st, trans);
    }

    if Concrete.QuorumClaim(st'.nodes).Some? {
      QuorumClaimNotTimedOut(st');
    }

    if QuorumTimeout(st.nodes) {
      assert QuorumTimeout(st'.nodes);
    }

    if !trans.Timeout? && !trans.EarlyTimeout? {
      assert QuorumTimeout(st.nodes) == QuorumTimeout(st'.nodes);
    }

    if !trans.Claim? {
      assert Concrete.QuorumClaim(st.nodes) == Concrete.QuorumClaim(st'.nodes);
      if Concrete.QuorumClaim(st.nodes).Some? {
        assert Concrete.AllNodesSentVal(st.nodes, Concrete.QuorumClaim(st.nodes).v) == Concrete.AllNodesSentVal(st'.nodes, Concrete.QuorumClaim(st.nodes).v);
      }
    }

    if Concrete.QuorumClaim(st.nodes).Some? && Concrete.AllNodesSentVal(st.nodes, Concrete.QuorumClaim(st.nodes).v) {
      AllNodesSentValStable(st, trans);
    }

    if trans.Claim? && Concrete.Honest(st, trans.dest) {
      var newset := st.nodes[trans.dest].v.code.claim.None? && !st.nodes[trans.dest].v.code.phase.Late?;

      if trans.hasq {
        QuorumClaimTrans(st, trans);
      }
    }

    assert |ast'.nodes| == |st.nodes| by {
      reveal InterpretNodes();
    }
    assert |Abstract.Next(ast, atrans).nodes| == |st.nodes| by {
      reveal InterpretNodes();
    }

    if !trans.Noop? && !trans.Stabilize? && !trans.Tick? {
      if Concrete.Honest(st, trans.dest) {
        var lhs := ast'.nodes[trans.dest];
        var rhs := Abstract.Next(ast, atrans).nodes[trans.dest];

        assert lhs.Some? == rhs.Some? by {
          reveal InterpretNodes();
        }
        assert lhs.Some? == Concrete.Honest(st, trans.dest) by {
          reveal InterpretNodes();
        }

        if trans.Message? {
          assert ast'.nodes[trans.dest].v == InterpretNode(Concrete.QuorumClaim(st'.nodes), st'.nodes[trans.dest].v) by {
            reveal InterpretNodes();
          }
          assert ast.nodes[trans.dest].v == InterpretNode(Concrete.QuorumClaim(st.nodes), st.nodes[trans.dest].v) by {
            reveal InterpretNodes();
          }

          assert NodeVotesSize(st, trans.dest) by {
            reveal NodeVotesSizeMatches();
          }

          var node := st.nodes[trans.dest].v.code;
          var node' := st'.nodes[trans.dest].v.code;

          var proof := Shared.MakeProof(node.votes, trans.val);
          var proof' := Shared.MakeProof(node'.votes, trans.val);

          if !Shared.CheckProof(proof) && Shared.CheckProof(proof') {
            SoundnessLocalDoneMatch(delay, st, trans);
          }
        }
      }
    }

    if Abstract.TimelyPending(ast) && atrans.Tick? {
      forall i: nat | i < |st.nodes| && st.nodes[i].Some?
        ensures Shared.CheckProof(Shared.MakeProof(st.nodes[i].v.code.votes, Concrete.QuorumClaim(st.nodes).v))
      {
        TimelyPendingProof(delay, st, Concrete.InterpretSendtSeq(st.nodes), i);
      }

      assert Abstract.AllHonestComplete(ast) by {
        reveal Abstract.AllHonestComplete();
        reveal InterpretNodes();
      }
    }

    if atrans.Done? {
      var ast' := Abstract.Next(ast, atrans);
      var honest := Shared.MapSome(ast'.nodes);
      var done' := Abstract.MapDone(ast'.nodes);
      var allq := honest == done';
      var hasq := Quorum.Majority(Partition.Count(honest), Partition.Count(done'));

      assert Abstract.Honest(ast', trans.dest) == Concrete.Honest(st', trans.dest) by {
        reveal InterpretNodes();
      }
      assert Abstract.Honest(ast', trans.src) == Concrete.Honest(st', trans.src) by {
        reveal InterpretNodes();
      }

      assert Shared.MapSome(ast'.nodes) == Shared.MapSome(st'.nodes) by {
        reveal InterpretNodes();
      }
      if trans.reg.Some? {
        assert Abstract.MapDone(ast'.nodes) == Concrete.MapDoneVal(st'.nodes, trans.reg.v) by {
          reveal Abstract.MapDone();
          reveal Concrete.MapDoneVal();
          reveal InterpretNodes();

          forall i: nat | i < |st'.nodes|
            ensures Concrete.MapDoneVal(st'.nodes, trans.reg.v)[i] == Abstract.MapDone(ast'.nodes)[i]
          {
            var lhs := Concrete.MapDoneVal(st'.nodes, trans.reg.v)[i];
            var rhs := Abstract.MapDone(ast'.nodes)[i];
            if st.nodes[i].Some? {
              QuorumClaimStable(st, trans);
              assert trans.reg == Concrete.QuorumClaim(st'.nodes);
              assert ast'.nodes[i].v.done == Shared.CheckProof(Shared.MakeProof(st'.nodes[i].v.code.votes, trans.reg.v));

              var matches := Concrete.VoteMatches(st'.nodes[i].v.code.votes, trans.reg.v);
              assert Concrete.DoneVal(st'.nodes[i].v, trans.reg.v) == Quorum.Supermajority(|st'.nodes[i].v.code.votes|, Partition.Count(matches));

              reveal Concrete.VoteMatches();
              reveal Shared.ProofPartition();
              reveal Shared.MakeProof();
              assert Shared.ProofPartition(Shared.MakeProof(st'.nodes[i].v.code.votes, trans.reg.v)) == matches;

              assert Concrete.DoneVal(st'.nodes[i].v, trans.reg.v) == ast'.nodes[i].v.done;
              assert lhs == rhs;
            }
          }
        }
      }
      assert (atrans.hasq == hasq);
      assert (atrans.allq == allq);
    }

    SoundnessLocalDeadlineInvar(delay, st, trans);
    if atrans.Decide? && ast.deadline.Some? && ast.time < ast.deadline.v {
      SoundnessLocalFailedBound(delay, st, trans);
    }

    if atrans.Timeout? && ast.deadline.Some? && ast.decision.Unanimous? && ast.time < ast.deadline.v {
      reveal Concrete.Unblocked();

      if trans.Timeout? {
        assert trans.time <= st.time;

        assert Concrete.Unblocked(st.nodes);

        assert Concrete.AllNodesSentVal(st.nodes, Concrete.QuorumClaim(st.nodes).v);
        reveal Concrete.AllNodesSentVal();

        forall i: nat | i < |st'.nodes| && st'.nodes[i].Some?
          ensures !st'.nodes[i].v.code.phase.Late?
        {
          assert !st.nodes[i].v.code.phase.Late?;
          assert st.nodes[i].v.code.phase.clock in Concrete.NodeClocks(st.nodes, Concrete.WaitingNodeIDs(st.nodes)) by {
            reveal Concrete.WaitingNodeIDs();
            reveal Concrete.NodeClocks();
          }
          reveal Set.Min();
          assert st.nodes[i].v.code.phase.clock >= Concrete.EarliestClock(st.nodes);
          
          assert st.nodes[i].v.code.duration0 == st.duration0 by { reveal NodesInvar(); }
          assert st.nodes[i].v.code.view == st.view by { reveal NodesInvar(); }
          assert |st.nodes[i].v.code.votes| == |st.nodes| by { reveal NodesInvar(); }
        }

        forall i: nat, j: nat |
          && i < |st'.nodes| && j < |st'.nodes| && st'.nodes[i].Some? && st'.nodes[j].Some?
          && st'.nodes[i].v.code.claim.Some? && st'.nodes[j].v.code.claim.Some?
          ensures st'.nodes[i].v.code.claim == st'.nodes[j].v.code.claim
        {
        }


        assert Concrete.Unblocked(st'.nodes);

        assert ast'.deadline.Some?;
      } else {
        assert trans.Claim? || trans.EarlyTimeout?;
        if trans.EarlyTimeout? {
          reveal Concrete.EarlyTimeoutOk();
          assert exists i: nat | Concrete.Honest(st, i) :: st.nodes[i].v.code.phase.Late?;
          reveal Concrete.Unblocked();
          assert !Concrete.Unblocked(st.nodes);
          assert ast.deadline.None?;
          assert false;
          assert ast'.deadline.Some?;
        } else {
          reveal Concrete.Unblocked();
          assert Concrete.Unblocked(st.nodes);

          assert Concrete.AllNodesSentVal(st.nodes, Concrete.QuorumClaim(st.nodes).v);
          reveal Concrete.AllNodesSentVal();

          assert Concrete.Unblocked(st'.nodes);
          assert ast'.deadline.Some?;
        }
      }
      assert atrans.deadline.Some?;
    }

    if atrans.Timeout? && ast.deadline.Some? && ast.time < ast.deadline.v {
      var duration := Shared.NewViewDuration(peers := |st.nodes|, duration0 := st.duration0, view := st.view);

      assert trans.Timeout? || trans.EarlyTimeout?;
      assert InterpretDeadline(st).Some?;
      assert st.time < InterpretDeadline(st).v;
      assert st.time < Concrete.EarliestClock(st.nodes) + duration;
      assert trans.Timeout?;
      assert Concrete.Unblocked(st.nodes);
      forall i: nat | i < |st'.nodes| && st'.nodes[i].Some?
        ensures !st'.nodes[i].v.code.phase.Late?
      {
        // assert NodeInvar(st, id) by {
        //   reveal NodesInvar();
        // }

        assert !st.nodes[i].v.code.phase.Late? by {
          reveal Concrete.Unblocked();
        }
        // assert st.nodes[i].v.code.phase.clock <= st.time;

        assert st.nodes[i].v.code.phase.clock in Concrete.NodeClocks(st.nodes, Concrete.WaitingNodeIDs(st.nodes)) by {
          reveal Concrete.WaitingNodeIDs();
          reveal Concrete.NodeClocks();
        }
        reveal Set.Min();
        assert Concrete.EarliestClock(st.nodes) <= st.nodes[i].v.code.phase.clock;

        assert trans.time <= st.time;
        assert trans.time < Concrete.EarliestClock(st.nodes) + duration;
        assert trans.time < st.nodes[i].v.code.phase.clock + duration;
        reveal NodesInvar();
      }
      assert Concrete.Unblocked(st'.nodes) by {
        reveal Concrete.Unblocked();
      }
      assert trans.deadline.Some?;
      assert atrans.deadline.Some?;
    }

    assert Abstract.InvarHelper(delay, st.duration0, InterpretState(st), InterpretTransition(trans));
    assert Abstract.Invar(delay, st.duration0)(InterpretState(st), InterpretTransition(trans));
  }

  lemma MapNodesPendingDecreases<Value>(st: Concrete.State, st': Concrete.State, trans: Concrete.Transition, id: nat, val: Value)
    requires Concrete.AllNodesSentVal(st.nodes, val)
    requires st' == Concrete.Next(st, trans)
    requires MapNodesPending(st.nodes, id) != MapNodesPending(st'.nodes, id)
    ensures Partition.Count(MapNodesPending(st.nodes, id)) > Partition.Count(MapNodesPending(st'.nodes, id))
  {
    reveal MapNodesPending();
    assert id < |st.nodes| && st.nodes[id].Some?;
    assert id < |st'.nodes| && st'.nodes[id].Some?;
    reveal Concrete.AllNodesSentVal();
    reveal Partition.SubOver();
    Partition.Less(MapNodesPending(st'.nodes, id), MapNodesPending(st.nodes, id));
  }

  lemma PendingProofComplete(st: Concrete.State, id: nat)
    requires Quorum.Supermajority(|st.nodes|, Partition.Count(Shared.MapSome(st.nodes)))
    requires NodeVotesSizeMatches(st)
    requires AllHonestVotesMatch(st)
    requires Partition.Count(MapNodesPending(st.nodes, id)) == 0
    requires Concrete.QuorumClaim(st.nodes).Some?
    requires Concrete.AllNodesSentVal(st.nodes, Concrete.QuorumClaim(st.nodes).v)
    requires Concrete.Honest(st, id)
    ensures Shared.CheckProof(Shared.MakeProof(st.nodes[id].v.code.votes, Concrete.QuorumClaim(st.nodes).v))
  {
    var proof := Shared.MakeProof(st.nodes[id].v.code.votes, Concrete.QuorumClaim(st.nodes).v);
    var part := Shared.ProofPartition(proof);

    var honest := Shared.MapSome(st.nodes);
    assert Quorum.Supermajority(|honest|, Partition.Count(honest));

    var eqv := Concrete.MapEqVal(st.nodes, Concrete.QuorumClaim(st.nodes).v);
    assert honest == eqv by {
      reveal Concrete.MapEqVal();
      reveal Concrete.AllNodesSentVal();
    }

    assert NodeVotesSize(st, id) by {
      reveal NodeVotesSizeMatches();
    }

    assert Partition.Sub(eqv, part) by {
      reveal Concrete.MapEqVal();
      reveal Partition.SubOver();
      reveal Shared.ProofPartition();
      reveal Shared.MakeProof();
      forall i: nat | i < |eqv| && eqv[i]
        ensures part[i]
      {
        var votes := st.nodes[id].v.code.votes[i];
        if votes.None? {
          reveal MapNodesPending();
          assert MapNodesPending(st.nodes, id)[i];
          Partition.Count1(MapNodesPending(st.nodes, id));
          assert false;
        }

        if votes.v.cand != Concrete.QuorumClaim(st.nodes).v {
          reveal Concrete.AllNodesSentVal();
          assert HonestVoteMatches(st, i, id) by {
            reveal AllHonestVotesMatch();
          }
          assert false;
        }
      }
    }
    Partition.LessEq(eqv, part);
  }

  lemma SoundnessTask<Value(!new), Carrier(!new)>(delay: nat, less: Order.T<Carrier>, atask: Abstract.Task, st: Concrete.State, st': Concrete.State, trans: Concrete.Transition, trans': Concrete.Transition, mu: Concrete.Task -> Carrier, mu': Concrete.Task -> Carrier)
    requires Inductive.LivenessAssumptions(New<Value, Carrier>(), Concrete.New(delay, st.duration0), less, st, st', trans, trans', mu, mu')
    ensures Inductive.MeasuresFor(Abstract.Fair, New<Value, Carrier>().lessf(less), atask, InterpretState(st), InterpretTransition(trans), Measure(less, atask, st, trans, mu), Measure(less, atask, st', trans', mu'))
  {
    assert Quorum.Supermajority(|st.nodes|, Partition.Count(Shared.MapSome(st.nodes)));
    assert AllHonestVotesMatch(st);
    assert NodeVotesSizeMatches(st);

    if atask.StabilizeF? {
    } else if atask.TickF? {
    } else if atask.DoneF? {

      var ast := InterpretState(st);
      var atrans := InterpretTransition(trans);

      var pending := MapNodesPending(st.nodes, atask.id);
      var pending' := MapNodesPending(st'.nodes, atask.id);
      if Abstract.Honest(ast, atask.id) && !ast.nodes[atask.id].v.done && ast.decision.Unanimous? {
        if atrans.Done? && (atrans.id == atask.id) {
        } else {
          var src := Seq.Find(pending);
          var task := Concrete.MessageF(atask.id, src);
          assert Inductive.MeasuresFor(Concrete.Fair, less, task, st, trans, mu(task), mu'(task));
          if pending != pending' {
            MapNodesPendingDecreases(st, st', trans, atask.id, Concrete.QuorumClaim(st.nodes).v);
            assert Partition.Count(pending) > Partition.Count(pending');
          }
          assert pending == pending' || Partition.Count(pending) > Partition.Count(pending');
          if Partition.Count(pending) == Partition.Count(pending') {
            assert Seq.Find(pending) == Seq.Find(pending');
            assert Concrete.MessageF(atask.id, Seq.Find(pending)) == Concrete.MessageF(atask.id, Seq.Find(pending'));

            if Partition.Count(pending) == 0 {
              reveal InterpretNodes();
              var node := st.nodes[atask.id].v;
              var proof := Shared.MakeProof(node.code.votes, Concrete.QuorumClaim(st.nodes).v);
              PendingProofComplete(st, atask.id);
              assert Shared.CheckProof(proof);

              assert ast.nodes[atask.id].v.done;
            } else {
              if src == |pending| {
                assert pending == Partition.NoneN(|pending|) by {
                  Seq.FindFirstTrueGlobal(pending);
                  reveal Partition.NoneN();
                }

                Partition.CountAll(Partition.AllN(|pending|));
                Partition.ComplSelf(Partition.AllN(|pending|));
                Partition.SubRefl(Partition.AllN(|pending|));
                Partition.Negate(Partition.AllN(|pending|), Partition.AllN(|pending|));

                assert Partition.Count(pending) == 0;
                assert false;
              }
              assert src < |pending|;

              reveal InterpretNodes();
              reveal MapNodesPending();
            }
          } else {
          }
        }
      } else {
      }
    }
  }

  lemma Soundness<Value(!new), Carrier(!new)>(delay: nat, duration0: nat)
    ensures Inductive.Refines(New<Value, Carrier>(), Concrete.New(delay, duration0), Abstract.New(delay, duration0))
  {
    reveal Inductive.Refines();

    var ref := New<Value, Carrier>();
    var cspec := Concrete.New(delay, duration0);
    var aspec := Abstract.New(delay, duration0);

    assert (forall less :: Order.WellFounded(less) ==> Order.WellFounded(ref.lessf(less)));

    forall st
      ensures Inductive.RefinesInit(Inductive.SafeCore(ref), cspec, aspec, st)
    {
      if cspec.init(st) {
        SoundnessInit(delay, st);
      }
    }

    forall st, trans
      ensures Inductive.RefinesLocal(Inductive.SafeCore(ref), cspec, aspec, st, trans)
    {
      if Invar(st) && Concrete.Invar(delay, duration0)(st, trans) {
        SoundnessLocal(delay, st, trans);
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
        SoundnessTask(delay, less, atask, st, st', trans, trans', mu, mu');
      }
    }
  }
}
