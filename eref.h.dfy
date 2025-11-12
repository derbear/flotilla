include "std.dfy"
include "api.dfy"
include "net.dfy"
include "spec.dfy"
include "pbft.dfy"
include "label.dfy"
include "principle.dfy"

module ConcreteEphemeralPollBase {
  import API
  import Net = Network
  import NetA = SimpleNetwork
  import Impl = ByzantineEphemeralVotingRoundImplementation
  import Spec = SimpleSpec

  type State<Value(==), Sig> = Net.State<Impl.Node<Value, Sig>, Impl.Message<Value>>
  type Transition<Value(==), Sig> = Net.Transition<Impl.Message<Value>, Impl.Argument<Value>, Sig>
  type Task<Value(==)> = Net.Task<Impl.Message<Value>>

  type T<!Value(==), !Sig> = NetA.T<Impl.Node<Value, Sig>, Impl.Message<Value>, Impl.Argument<Value>, Sig>

  ghost function New<Value(!new), Sig(!new,00)>(sign: Net.Signer<Impl.Message<Value>, Sig>, delay: nat, duration0: nat) : T {
    NetA.New(delay, sign, Impl.Program(duration0 := duration0))
  }

  lemma TypeCheck<Value(!new), Sig(!new,00)>(sign: Net.Signer<Impl.Message<Value>, Sig>, delay: nat, duration0: nat) {
    var spec := New(sign, delay, duration0);
    var check: Spec.T<State, Transition, Task> := spec;
  }
}

module ConcreteEphemeralPoll {
  import Fn = Function
  import Option
  import Quorum
  import Partition
  import Seq
  import Set

  import Inductive = SpecInductive
  import SimpleInductive

  import API
  import Shared = SharedCode
  import Net = Network
  import NetD = DecoratedNetwork
  import Spec = SimpleSpec
  import Decor = Decoration

  import Base = ConcreteEphemeralPollBase
  import Impl = ByzantineEphemeralVotingRoundImplementation

  type Node<Value(==), Sig> = Impl.Node<Value, Sig>
  type Message<Value(==)> = Impl.Message<Value>
  type Argument<Value(==)> = Impl.Argument<Value>
  type Interface<Sig> = Impl.Metadata<Sig>

  type State<Value(==), Sig> = Net.State<Node, Message<Value>>
  type Task<Value(==), Sig> = Net.Task<Message<Value>>

  type Signer<!Value(==), !Sig> = Net.Signer<Message<Value>, Sig>
  type MessageEvent<Value(==)> = Net.MessageEvent<Message<Value>>

  datatype Transition<Value, Sig> =
    | Tick(reg: Option.T<Value>)
    | Stabilize(reg: Option.T<Value>, waiting: bool, time: nat)
    | Noop(reg: Option.T<Value>, timely: bool, deadline: Option.T<nat>, dest: nat)
    | Fault(reg: Option.T<Value>, timely: bool, deadline: Option.T<nat>, dest: nat, tx: API.Transmit<Message<Value>>)
    | Call(reg: Option.T<Value>, timely: bool, dest: nat, arg: Argument<Value>, meta: Option.T<Interface<Sig>>, hasq: bool, allq: bool, deadline: Option.T<nat>, deadlineq: Option.T<nat>)
    | Timeout(reg: Option.T<Value>, timely: bool, dest: nat, time: nat, meta: Option.T<Interface<Sig>>, hasq: bool, deadline: Option.T<nat>, deadlineq: Option.T<nat>)
    | Message(reg: Option.T<Value>, timely: bool, deadline: Option.T<nat>, dest: nat, created: nat, src: nat, msg: Message<Value>, presig: Sig, meta: Option.T<Interface<Sig>>, hasq: bool, allq: bool)

  function Localize<Value, Sig>(trans: Transition) : Option.T<Interface<Sig>> {
    if trans.Call? || trans.Timeout? || trans.Message? then
      trans.meta
    else
      Option.None
  }

  ghost function InvertT<Value, Sig>(trans: Transition) : Net.Transition<Message<Value>, Argument<Value>, Sig> {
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

  ghost function {:opaque} MapEqVal<Value, Sig>(nodes: seq<Option.T<Node>>, val: Value) : (part: Partition.T)
    ensures |part| == |nodes|
  {
    seq(|nodes|, (i: nat) requires i < |nodes| => nodes[i].Some? && nodes[i].v.claim == Option.Some(val))
  }

  ghost predicate {:opaque} AllNodesSentVal<Value, Sig>(nodes: seq<Option.T<Node>>, val: Value) {
    forall i: nat | i < |nodes| && nodes[i].Some? :: nodes[i].v.claim == Option.Some(val)
  }

  predicate NoVote(nodes: seq<Option.T<Node>>, id: nat) {
    && id < |nodes|
    && nodes[id].Some?
    && nodes[id].v.phase.Late?
    && nodes[id].v.claim.None?
  }

  ghost function {:opaque} MapTimedOut(nodes: seq<Option.T<Node>>) : (part: Partition.T)
    ensures |part| == |nodes|
  {
    seq(|nodes|, (i: nat) requires i < |nodes| => NoVote(nodes, i))
  }

  ghost predicate QuorumMatcher(nodes: seq<Option.T<Node>>, id: nat) {
    var honest := Shared.MapSome(nodes);
    && id < |nodes|
    && nodes[id].Some?
    && nodes[id].v.claim.Some?
    && Quorum.Majority(Partition.Count(honest), Partition.Count(MapEqVal(nodes, nodes[id].v.claim.v)))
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
      nodes[id].v.claim
    else
      Option.None
  }  

  ghost function {:opaque} VoteMatches<Value, Sig>(votes: seq<Option.T<Shared.Vote>>, val: Value) : (res: seq<bool>)
    ensures |votes| == |res|
  {
    seq(|votes|, (i: nat) requires i < |votes| => votes[i].Some? && votes[i].v.cand == val)
  }

  ghost predicate DoneVal<Value, Sig>(node: Node, val: Value) {
    var matches := VoteMatches(node.votes, val);
    Quorum.Supermajority(|node.votes|, Partition.Count(matches))
  }

  lemma DoneValBefore<Value, Sig>(node: Impl.Node, recv: API.Receive<Impl.Message, Impl.Argument, Sig>, meta: Option.T<Impl.Metadata<Sig>>, val: Value)
    requires meta == Impl.NodeInfo(node, recv)
    requires meta.Some? && meta.v.Receive? && meta.v.proof.Some?
    ensures !DoneVal(node, val)
  {
    var node' := Impl.Run(node, recv).0;
    if DoneVal(node, val) {
      var matches := VoteMatches(node.votes, val);
      var matches' := VoteMatches(node'.votes, val);

      assert Partition.Sub(matches, matches') by {
        reveal Partition.SubOver();
        reveal VoteMatches();
      }
      Partition.LessEq(matches, matches');

      var proof' := Shared.MakeProof(node'.votes, recv.msg.val);
      assert Shared.CheckProof(proof');
      var part' := Shared.ProofPartition(proof');
      assert |part'| == |node'.votes|;
      
      if recv.msg.val != val {
        Partition.CountAll(Partition.AllN(|part'|));
        Partition.SubAllN(part');
        Partition.Negate(part', Partition.AllN(|part'|));
        var npart' := Partition.Compl(part', Partition.AllN(|part'|));
        assert Partition.Sub(part', Partition.AllN(|part'|));

        assert Partition.Sub(matches', npart') by {
          reveal Partition.SubOver();
          reveal VoteMatches();
          reveal Shared.MakeProof();
          reveal Shared.ProofPartition();
          reveal Partition.Compl();
          reveal Partition.AllN();

          forall i: nat | i < |matches'| && matches'[i]
            ensures npart'[i]
          {
            assert node'.votes[i].Some?;
            assert node'.votes[i].v.cand == val;
            assert node'.votes[i].v.cand != recv.msg.val;
            assert !part'[i];
          }

        }
        Partition.LessEq(matches', npart');

        assert Quorum.Supermajority(|part'|, Partition.Count(part'));
        assert Quorum.Supermajority(|node'.votes|, Partition.Count(npart'));
        assert false;
      }
      assert recv.msg.val == val;

      var proof := Shared.MakeProof(node.votes, recv.msg.val);
      var part := Shared.ProofPartition(proof);
      assert Quorum.Supermajority(|part|, Partition.Count(matches));
      assert matches == part by {
        reveal VoteMatches();
        reveal Shared.MakeProof();
        reveal Shared.ProofPartition();
      }
      assert Quorum.Supermajority(|part|, Partition.Count(part));
      assert Shared.CheckProof(proof);
      assert false;
    }
  }

  ghost function {:opaque} MapDoneVal<Value, Sig>(nodes: seq<Option.T<Node>>, val: Value) : (res: seq<bool>)
    ensures |nodes| == |res|
  {
    seq(|nodes|, (i: nat) requires i < |nodes| => nodes[i].Some? && DoneVal(nodes[i].v, val))
  }

  ghost function {:opaque} WaitingNodeClocks(nodes: seq<Option.T<Node>>) : set<nat> {
    set i: nat | i < |nodes| && nodes[i].Some? && !nodes[i].v.phase.Late? :: nodes[i].v.phase.clock
  }

  ghost predicate {:opaque} AllLateNodesClaimed(nodes: seq<Option.T<Node>>) {
    (forall i: nat | i < |nodes| && nodes[i].Some? && nodes[i].v.phase.Late? :: nodes[i].v.claim.Some?)
  }

  ghost predicate {:opaque} NoNodesLate(nodes: seq<Option.T<Node>>) {
    (forall i: nat | i < |nodes| && nodes[i].Some? :: !nodes[i].v.phase.Late?)
  }

  ghost predicate {:opaque} AllClaimedNodesConcur(nodes: seq<Option.T<Node>>) {
    forall i: nat, j: nat |
      && i < |nodes| && j < |nodes| && nodes[i].Some? && nodes[j].Some?
      && nodes[i].v.claim.Some? && nodes[j].v.claim.Some? ::

      && nodes[i].v.claim == nodes[j].v.claim
  }

  ghost predicate Unblocked(nodes: seq<Option.T<Node>>) {
    && NoNodesLate(nodes)
  }

  ghost function EarliestClock(nodes: seq<Option.T<Node>>) : nat {
    var clocks := WaitingNodeClocks(nodes);
    if |clocks| == 0 then
      0
    else
      Set.PickMin(clocks)
  }

  predicate {:opaque} AllNodesSent(nodes: seq<Option.T<Node>>) {
    forall i: nat | i < |nodes| && nodes[i].Some? :: nodes[i].v.claim.Some?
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

  ghost function SendtOf(st: State, i: nat) : nat {
    var earliest := EarliestMessageFrom(st.sched.pendingm, i);
    if earliest.Some? && Net.Honest(st, i) then earliest.v else 0
  }

  ghost function {:opaque} InterpretSendtSeq(st: State) : (sendt: seq<nat>)
    ensures |st.nodes| == |sendt|
  {
    seq(|st.nodes|, (i: nat) requires i < |st.nodes| => SendtOf(st, i))
  }

  ghost predicate TimelyVoted(st: State) {
    var sendt := InterpretSendtSeq(st);
    var imax := Seq.FindMax(sendt);
    var max := if imax < |sendt| then sendt[imax] else 0; // note: if 0 then irrelevant
    && st.sched.stable
    && QuorumClaim(st.nodes).Some?
    && AllNodesSentVal(st.nodes, QuorumClaim(st.nodes).v)
    && st.sched.time <= max + (st.sched.delay + 1)
  }

  ghost function Clock<Value(!new), Sig(!new,00)>(delay: nat, duration: nat, st: Base.State, st': Base.State) : (bool, nat) {
    var sendt := InterpretSendtSeq(st);
    var imax := Seq.FindMax(sendt);
    var max := if imax < |sendt| then sendt[imax] else 0; // note: if 0 then irrelevant
    if Unblocked(st'.nodes) then
      (true, EarliestClock(st'.nodes) + duration)
    else if QuorumClaim(st.nodes).Some? && AllNodesSentVal(st.nodes, QuorumClaim(st.nodes).v) && st.sched.time < max + (st.sched.delay + 1) then
      (false, max + (st.sched.delay + 1))
    else
      (true, 0)
  }

  ghost function UnblockedDeadline(st: Base.State) : Option.T<nat> {
    if Unblocked(st.nodes) then
      Option.Some(EarliestClock(st.nodes))
    else
      Option.None
  }

  ghost function Interpret<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, duration0: nat) : (Base.State, Base.Transition) -> Transition {
    (st: Base.State, trans: Base.Transition) =>
      var st' := Base.New(sign, delay, duration0).next(st, trans);
      InterpretAt(sign, delay, st, st', trans)
  }

  ghost function InterpretAt<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, st: Base.State, st': Base.State, trans: Base.Transition) : Transition {
      var deadline' := UnblockedDeadline(st');
      var reg := QuorumClaim(st.nodes);
      var timely := TimelyVoted(st);
      var TODOduration := 0;
      if trans.Global? then
        if trans.g.Stabilize? then
          var clock := Clock(delay, TODOduration, st, st');
          Stabilize(reg, clock.0, clock.1)
        else
          assert trans.g.Tick?;
          Tick(reg)
      else
        assert trans.Local?;
        if trans.l.Noop? then
          Noop(reg, timely, deadline', trans.dest)
        else if trans.l.Fault? then
          Fault(reg, timely, deadline', trans.dest, trans.l.tx)
        else
          assert Net.Receivable(trans.l);
          var meta := if Net.Honest(st, trans.dest) then Impl.NodeInfo(st.nodes[trans.dest].v, Net.AsReceive(sign, trans.l)) else Option.None;

          var honest := Shared.MapSome(st'.nodes);
          var nvpart := MapTimedOut(st'.nodes);

          var newset := Net.Honest(st, trans.dest) && st.nodes[trans.dest].v.claim.None? && !st.nodes[trans.dest].v.phase.Late?;

          if trans.l.Call? then
            var deadline := UnblockedDeadline(st);
            var deadlinem := deadline == deadline';
            if trans.l.arg.Claim? then
              var eqpart := MapEqVal(st'.nodes, trans.l.arg.val);
              var hasq := Quorum.Majority(Partition.Count(honest), Partition.Count(eqpart));
              var allq := AllNodesSentVal(st'.nodes, trans.l.arg.val);
              Call(reg, timely, trans.dest, trans.l.arg, meta, newset && hasq, newset && hasq && allq, deadline', deadline)

            else if trans.l.arg.EarlyTimeout? then
              // ignore voting status here
              var newset := Net.Honest(st, trans.dest) && !st.nodes[trans.dest].v.phase.Late?;
              var hasq := Quorum.Majority(Partition.Count(honest), Partition.Count(nvpart));
              Call(reg, timely, trans.dest, trans.l.arg, meta, newset && hasq, false, deadline', deadline)

            else
              Call(reg, timely, trans.dest, trans.l.arg, meta, false, false, deadline', deadline)
          else if trans.l.Timeout? then
            var deadline := UnblockedDeadline(st);
            var deadline' := UnblockedDeadline(st');
            var deadlinem := deadline == deadline';
            var hasq := Quorum.Majority(Partition.Count(honest), Partition.Count(nvpart));
            Timeout(reg, timely, trans.dest, trans.l.time, meta, newset && hasq, deadline', deadline)
          else
            assert trans.l.Message?;
            var newset := meta.Some? && meta.v.Receive? && meta.v.proof.Some?;
            var hasq := newset && Quorum.Majority(Partition.Count(honest), Partition.Count(MapDoneVal(st'.nodes, trans.l.msg.val)));
            var allq := newset && (honest == MapDoneVal(st'.nodes, trans.l.msg.val));
            Message(reg, timely, deadline', trans.dest, trans.l.created, trans.l.src, trans.l.msg, trans.l.presig, meta, hasq, allq)
  }

  type T<!Value(==), !Sig> = Spec.T<State, Transition, Task>

  ghost function Decoration<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, duration0: nat) : Decor.Refinement<Base.State, Base.Transition, Transition> {
    Decor.Refinement(relabel := Interpret(sign, delay, duration0), base := InvertT)
  }

  type LabelerT<!Value, !Sig, !P> = NetD.Labeler<Node<Value, Sig>, Message<Value>, Argument<Value>, Sig, P, Interface<Sig>>

  ghost function Labeler<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, duration0: nat) : LabelerT<Value, Sig, Transition> {
    NetD.Labeler(
      decor := Decoration(sign, delay, duration0),
      interface := Impl.NodeInfo,
      localize := Localize)
  }

  ghost function NewBase<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, duration0: nat) : T {
    NetD.Spec(sign, Base.New(sign, delay, duration0), Labeler(sign, delay, duration0))
  }

  ghost predicate {:opaque} SomeNodeLate(st: State) {
    exists i: nat | Net.Honest(st, i) :: st.nodes[i].v.phase.Late?
  }

  ghost function Invar(base: (State, Transition) -> bool) : (State, Transition) -> bool {
    (st: State, trans: Transition) =>
      && base(st, trans)
      && (trans.Call? && trans.arg.EarlyTimeout? ==> SomeNodeLate(st))
  }

  ghost function New<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, duration0: nat) : T {
    var base := NewBase(sign, delay, duration0);
    base.(invar := Invar(base.invar))
  }

  ghost function Decorated<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, duration0: nat) : T {
    Decor.Spec(Labeler(sign, delay, duration0).decor, Base.New(sign, delay, duration0))
  }

  lemma NetDecorates<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, duration0: nat)
    ensures NetD.Refines(sign, Base.New(sign, delay, duration0), Labeler(sign, delay, duration0))
  {
    reveal NetD.Refines();

    var lblr := Labeler(sign, delay, duration0);
    var net := Base.New(sign, delay, duration0);
    forall st, trans
      ensures NetD.Consistent(sign, net, lblr, st, trans)
    {
      var lbl := lblr.decor.relabel(st, trans);
      assert (Decor.Invar(lblr.decor.relabel, lblr.decor.base, Spec.Embed(net).invar)(st, lbl) ==> NetD.ConsistentInterface(sign, lblr, st, lbl)) by {
        reveal NetD.ConsistentInterface();
      }
      assert (lblr.decor.base(lblr.decor.relabel(st, trans)) == trans);
    }
  }

  lemma Decorates<Value(!new), Sig(!new,00), Carrier(!new)>(sign: Signer, delay: nat, duration0: nat)
    ensures Decor.RefinesT(Decoration(sign, delay, duration0), Base.New(sign, delay, duration0), Fn.Identity<Carrier>)
  {
    NetDecorates(sign, delay, duration0);
    NetD.DecoratesT(sign, Base.New(sign, delay, duration0), Labeler(sign, delay, duration0), Fn.Identity<Carrier>);
  }

  lemma Refines<Value(!new), Sig(!new,00), Carrier(!new)>(sign: Signer, delay: nat, duration0: nat)
    ensures SimpleInductive.Refines(
      SimpleInductive.IdentityRefinementT(Fn.Identity<Carrier>),
      Decorated(sign, delay, duration0),
      NewBase(sign, delay, duration0))
  {
    NetDecorates(sign, delay, duration0);
    NetD.SoundnessT(sign, Base.New(sign, delay, duration0), Labeler(sign, delay, duration0), Fn.Identity<Carrier>);
  }
}

module EphemeralQuorum {
  import Option

  import Spec = SimpleSpec

  import Shared = SharedCode
  import Partition
  import Quorum
  
  datatype Node = Node(done: bool)

  datatype Decision<Value> =
    | Undecided
    | Provisional(v: Value)
    | Unanimous(v: Value, sendt: nat)
    | Failed

  datatype State<T> = State(
    delay: nat,
    duration0: nat,
    view: nat,
    stable: bool,
    time: nat,
    decision: Decision,
    deadline: Option.T<nat>, // deadline for unanimous if possible
    nodes: seq<Option.T<Node>>)
    
  ghost function Init(delay: nat, duration0: nat) : State -> bool {
    (st: State) =>
      var duration := Shared.NewViewDuration(peers := |st.nodes|, duration0 := st.duration0, view := st.view);
      && (st.delay == delay)
      && (st.duration0 == duration0)
      && (st.duration0 > 0)
      && !st.stable
      && (st.time == 0)
      && (st.decision == Undecided)
      && (st.deadline == Option.Some(duration))
      && (forall i: nat | i < |st.nodes| && st.nodes[i].Some? :: !st.nodes[i].v.done)
  }

  predicate Honest(st: State, id: nat) {
    && id < |st.nodes|
    && st.nodes[id].Some?
  }

  datatype Clock =
    | Timely(deadline: nat)
    | Waiting(deadline: nat)

  datatype Transition<Value> =
    | Noop(reg: Option.T, timely: bool, stopped: bool)
    | Stabilize(clock: Clock)
    | Tick
    | Timeout(global: bool, reg: Option.T, deadline: Option.T<nat>, timely: bool, deadlineq: Option.T<nat>)
    | Decide(global: bool, decision: Decision, stopped: bool, timely: bool, deadlineq: Option.T<nat>)
    | Done(id: nat, val: Value, hasq: bool, allq: bool, timely: bool)

  ghost function ExtractDeadline(trans: Transition) : Option.T<nat> {
    if trans.Decide? && trans.decision.Failed? then
      Option.None
    else if trans.Timeout? then
      trans.deadline
    else
      Option.None
  }

  ghost predicate DeadlinesMatch(trans: Transition) {
    && (trans.Timeout? ==> (trans.deadline == trans.deadlineq))
    && (trans.Decide? && trans.decision.Failed? ==> (trans.deadlineq.None?))
  }

  ghost function UpdateDeadline(curr: Option.T<nat>, next: Option.T<nat>, duration: nat) : Option.T<nat> {
    if next.None? then
      next
    else if curr.Some? && (next.v + duration) > curr.v then
      Option.Some(next.v + duration)
    else
      curr
  }

  ghost function Next(st: State, trans: Transition) : State {
    if trans.Noop? then
      st
    else if trans.Stabilize? then
      st.(stable := true)
    else if trans.Tick? then
      st.(time := st.time + 1)
    else if trans.Timeout? then
      var duration := Shared.NewViewDuration(peers := |st.nodes|, duration0 := st.duration0, view := st.view);
      st.(deadline := UpdateDeadline(st.deadline, trans.deadline, duration))
    else if trans.Decide? then
      var deadline := if trans.decision.Failed? then Option.None else st.deadline;
      var decision := if trans.decision.Unanimous? then trans.decision.(sendt := st.time) else trans.decision;
      if st.decision.Undecided? then
        st.(decision := decision, deadline := deadline)
      else if st.decision.Provisional? then
        if decision.Unanimous? then
          st.(decision := decision.(v := st.decision.v))
        else
          st
      else
        st
    else
      assert trans.Done?;
      if Honest(st, trans.id) && (st.decision.Provisional? || st.decision.Unanimous?) then
        st.(nodes := st.nodes[trans.id := Option.Some(st.nodes[trans.id].v.(done := true))])
      else
        st
  }

  ghost predicate TimelyPending(st: State) {
    && st.stable
    && st.decision.Unanimous?
    && st.decision.sendt + st.delay < st.time
  }

  predicate TimelyVoted(st: State) {
    && st.stable
    && st.decision.Unanimous?
    && st.time <= st.decision.sendt + (st.delay + 1)
  }

  ghost predicate {:opaque} AllHonestComplete(st: State) {
    forall dest: nat | Honest(st, dest) :: st.nodes[dest].v.done
  }

  function {:opaque} MapDone(nodes: seq<Option.T<Node>>) : (res: seq<bool>)
    ensures |nodes| == |res|
  {
    seq(|nodes|, (i: nat) requires i < |nodes| => nodes[i].Some? && nodes[i].v.done)
  }

  ghost function Invar(delay: nat, duration0: nat) : (State, Transition) -> bool {
    (st: State, trans: Transition) => InvarHelper(delay, duration0, st, trans)
  }

  ghost predicate InvarHelper(delay: nat, duration0: nat, st: State, trans: Transition) {
      var st' := Next(st, trans);
      var honest := Shared.MapSome(st'.nodes);
      var done' := MapDone(st'.nodes);
      var allq := trans.Done? && (honest == done');
      var hasq := trans.Done? && Quorum.Majority(Partition.Count(honest), Partition.Count(done'));
      var deadline := if st.decision.Unanimous? then st.decision.sendt + (st.delay + 1) else 0;
      var duration := Shared.NewViewDuration(peers := |st.nodes|, duration0 := st.duration0, view := st.view);

      var deadlineq := if (trans.Timeout? || trans.Decide?) && trans.deadlineq.Some? then Option.Some(trans.deadlineq.v + duration) else Option.None;
      var deadline' := if trans.Timeout? && trans.deadline.Some? then Option.Some(trans.deadline.v + duration) else Option.None;
      var xdeadline := if ExtractDeadline(trans).Some? then Option.Some(ExtractDeadline(trans).v + duration) else Option.None;

      && (st.delay == delay)
      && (st.duration0 == duration0)

      && (trans.Timeout? && st.deadline.Some? && st.time < st.deadline.v ==> trans.deadline.Some?)

      && (trans.Timeout? ==> (deadline' == st'.deadline))
      && (trans.Timeout? || trans.Decide? ==> deadlineq == st.deadline)
      && (DeadlinesMatch(trans) ==> (st.deadline == st'.deadline))
      && (!DeadlinesMatch(trans) ==> (xdeadline == st'.deadline))
      // && (trans.Decide? && !trans.deadlinem ==> trans.decision.Failed? && st.deadline.Some? && st'.deadline.None?)

      && (trans.Decide? ==> !trans.decision.Undecided?)

      && ((trans.Done? || trans.Timeout? || trans.Decide? || trans.Noop?) ==> trans.timely == TimelyVoted(st))

      // && (trans.Stabilize? && st.decision.Unanimous? && st.time < deadline ==> trans.clock.Timely? && (trans.clock.deadline == deadline))
      // && (trans.Stabilize? && st.deadline.Some? ==> trans.clock.Waiting? && trans.clock.deadline == st.deadline.v)

      && (trans.Timeout? && trans.deadline.Some? ==> trans.deadline.v <= st.time + 1)

      // && (trans.Timeout? && st.deadline.Some? && st.decision.Unanimous? && st.decision.sendt + (st.delay + 1) < st.deadline.v && st.time <= st.decision.sendt + (st.delay + 1) ==> trans.deadline.Some?)
      && (trans.Timeout? && st.deadline.Some? && st.decision.Unanimous? && st.time < st.deadline.v ==> trans.deadline.Some?)

      && (trans.Tick? && TimelyPending(st) ==> AllHonestComplete(st))

      && (trans.Decide? && (trans.decision.Provisional? || trans.decision.Unanimous?) ==> !st.decision.Failed?)
      && (trans.Decide? && trans.decision.Provisional? ==> st'.decision == trans.decision)
      && (trans.Decide? && trans.decision.Unanimous? ==> st'.decision.(sendt := 0) == trans.decision)
      // && (trans.Decide? && trans.decision.Unanimous? ==> trans.decision.sendt == st.time) // TODO necessary? have trans.decision.sendt == 0

      // TODO removed st.deadline.Some?
      // && (trans.Decide? && trans.decision.Unanimous? ==> (st.decision.Undecided? || st.decision.Provisional?) && st.deadline.Some?)
      && (trans.Decide? && trans.decision.Unanimous? ==> (st.decision.Undecided? || st.decision.Provisional?))

      // && (trans.Decide? && trans.deadline.None? ==> !trans.decision.Unanimous?)

      && (trans.Decide? && trans.decision.Undecided? ==> st.decision.Undecided?)
      && (trans.Decide? && trans.decision.Failed? ==> st.decision.Undecided? || st.decision.Failed?)
      // && (trans.Decide? && trans.decision.Failed? && st.decision.Undecided? ==> st.deadline.Some? && st.time >= st.deadline.v) // XXX not true: could have recently stabilized

      && (trans.Noop? || (trans.Decide? && (trans.decision.Provisional? || trans.decision.Unanimous?)) ==> (trans.stopped == st'.deadline.None?))

      && (trans.Done? ==> trans.id < |st.nodes| && st.nodes[trans.id].Some?)
      && (trans.Done? ==> (st.decision.Provisional? || st.decision.Unanimous?) && trans.val == st.decision.v && (trans.hasq == hasq) && (trans.allq == allq))

      // TODO added trans.Timeout?
      && ((trans.Noop? || trans.Timeout?) ==> ((st.decision.Provisional? || st.decision.Unanimous?) == trans.reg.Some?) && (trans.reg.Some? ==> (trans.reg.v == st.decision.v)))

      && (trans.Decide? && st.deadline.Some? && st.time < st.deadline.v ==> !trans.decision.Failed?)
  }

  datatype Task = 
    | StabilizeF
    | TickF
    | DoneF(id: nat)

  ghost predicate Fair(task: Task, st: State, trans: Transition) {
    if task.StabilizeF? then
      !st.stable ==> trans.Stabilize?
    else if task.TickF? then
      trans.Tick?
    else
      assert task.DoneF?;
      && Honest(st, task.id)
      && st.decision.Unanimous?
      && !st.nodes[task.id].v.done
      ==>
      && trans.Done?
      && trans.id == task.id
  }
  
  type T<!T> = Spec.T<State, Transition, Task>

  ghost function New(delay: nat, duration0: nat) : T {
    Spec.T(init := Init(delay, duration0), next := Next, invar := Invar(delay, duration0), fair := Fair)
  }
}

module EphemeralPollPackage {
  import Fn = Function
  import Option
  import Seq

  import Impl = ByzantineEphemeralVotingRoundImplementation

  import Base = ConcreteEphemeralPollBase
  import Concrete = ConcreteEphemeralPoll
  import Abstract = EphemeralQuorum

  import Inductive = SimpleInductive
  import Order

  import NetD = DecoratedNetwork

  import Shared = SharedCode

  import Encapsulate

  ghost function Interpret(trans: Concrete.Transition) : Abstract.Transition {
    if trans.Noop? then
      Abstract.Noop(trans.reg, trans.timely, trans.deadline.None?)
    else if trans.Stabilize? then
      var clock := if trans.waiting then Abstract.Waiting(trans.time) else Abstract.Timely(trans.time);
      Abstract.Stabilize(clock)
    else if trans.Tick? then
      Abstract.Tick
    else if trans.Call? then
      if trans.arg.Start? then
        Abstract.Noop(trans.reg, trans.timely, trans.deadline.None?)
      else if trans.arg.Claim? then
        if trans.hasq then
          if trans.allq then
            Abstract.Decide(false, Abstract.Unanimous(trans.arg.val, 0), trans.deadline.None?, trans.timely, trans.deadline)
          else
            Abstract.Decide(false, Abstract.Provisional(trans.arg.val), trans.deadline.None?, trans.timely, trans.deadline)
        else
          Abstract.Noop(trans.reg, trans.timely, trans.deadline.None?)
      else
        assert trans.arg.EarlyTimeout?;
        if trans.hasq then
          Abstract.Decide(false, Abstract.Failed, true, trans.timely, Option.None)
        else
          Abstract.Timeout(false, trans.reg, Option.None, trans.timely, Option.None)
    else if trans.Message? then
      if trans.meta.Some? && trans.meta.v.Receive? then
        var proof := trans.meta.v.proof.Some?;
        if proof then
          Abstract.Done(trans.dest, trans.msg.val, trans.hasq, trans.allq, trans.timely)
        else
          Abstract.Noop(trans.reg, trans.timely, trans.deadline.None?)
      else
        Abstract.Noop(trans.reg, trans.timely, trans.deadline.None?)
    else if trans.Timeout? then
      if trans.hasq then
        Abstract.Decide(true, Abstract.Failed, true, trans.timely, trans.deadlineq)
      else
        Abstract.Timeout(true, trans.reg, trans.deadline, trans.timely, trans.deadlineq)
    else
      assert trans.Fault?;
      Abstract.Noop(trans.reg, trans.timely, trans.deadline.None?)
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

  ghost predicate {:opaque} Init<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, duration0: nat, interp: Concrete.State -> Abstract.State) {
    forall st, ast | Concrete.New(sign, delay, duration0).init(st) && ast == interp(st) :: MatchSome(st, ast) && PreserveView(st, ast)
  }

  ghost predicate Sound<Value(!new), Sig(!new,00), ConcreteCarrier(!new), AbstractCarrier(!new)>(sign: Concrete.Signer, delay: nat, duration0: nat) {
    exists ref: Inductive.Refinement :: 
      var lessf: Order.T<ConcreteCarrier> -> Order.T<AbstractCarrier> :| true;
      && (ref.lessf == lessf || true)
      && Inductive.Refines(ref, Concrete.New(sign, delay, duration0), Abstract.New(delay, duration0))
      && Init(sign, delay, duration0, ref.interp.st)
      && ref.interp.trans == Interpret
  }
}
