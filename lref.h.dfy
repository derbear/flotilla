include "std.dfy"
include "api.dfy"
include "net.dfy"
include "spec.dfy"
include "pbft.dfy"
include "label.dfy"
include "principle.dfy"
include "specop.dfy"

include "eref.h.dfy"

module ConcreteLatentPollBase {
  import Net = Network
  import NetA = SimpleNetwork
  import Impl = ByzantineLatentVotingRoundImplementation
  import Spec = SimpleSpec

  type State<Value(==), Sig(==)> = Net.State<Impl.Node<Value, Sig>, Impl.Message<Value, Sig>>
  type Transition<Value(==), Sig(==)> = Net.Transition<Impl.Message<Value, Sig>, Impl.Argument<Value, Sig>, Sig>
  type Task<Value(==), Sig> = Net.Task<Impl.Message<Value, Sig>>

  type T<!Value(==), !Sig(==)> = NetA.T<Impl.Node<Value, Sig>, Impl.Message<Value, Sig>, Impl.Argument<Value, Sig>, Sig>

  ghost function New<Value(!new), Sig(!new,00)>(sign: Net.Signer<Impl.Message<Value, Sig>, Sig>, delay: nat, duration0: nat) : T {
    NetA.New(delay, sign, Impl.Program(duration0 := duration0))
  }

  lemma TypeCheck<Value(!new), Sig(!new,00)>(sign: Net.Signer<Impl.Message<Value, Sig>, Sig>, delay: nat, duration0: nat) {
    var spec := New(sign, delay, duration0);
    var check: Spec.T<State, Transition, Task> := spec;
  }
}

module ConcreteLatentPoll {
  import Physical = ConcreteLatentPollBase
  import Impl = ByzantineLatentVotingRoundImplementation
  import Shared = SharedCode

  import Fn = Function
  import Option
  import Partition
  import Quorum

  import Spec = SimpleSpec
  import Decor = Decoration
  import Inductive = SimpleInductive

  import API
  import Net = Network
  import NetD = DecoratedNetwork

  import Abstract = LatentQuorum

  type Node<Value(==), Sig> = Impl.Node<Value, Sig>
  type Message<Value(==), Sig> = Impl.Message<Value, Sig>
  type Argument<Value(==), Sig> = Impl.Argument<Value, Sig>
  type Interface<Value(==), Sig> = Impl.Metadata<Value, Sig>

  type State<Value(==), Sig(==)> = Net.State<Node, Message<Value, Sig>>
  type Task<Value(==), Sig> = Net.Task<Message<Value, Sig>>

  type MessageEvent<Value(==), Sig> = Net.MessageEvent<Message<Value, Sig>>

  type Signer<!Value(==), !Sig> = Net.Signer<Message<Value, Sig>, Sig>

  datatype Active =
    | Dormant
    | Majority
    | All

  function InterpretPhase(active: Active) : Abstract.Phase {
    if active.Dormant? then
      Abstract.Blocked
    else if active.Majority? then
      Abstract.Ambivalent
    else
      assert active.All?;
      Abstract.Active
  }

  function {:opaque} MapActive(nodes: seq<Option.T<Node>>) : (res: seq<bool>)
    ensures |nodes| == |res|
  {
    seq(|nodes|, (i: nat) requires i < |nodes| => nodes[i].Some? && !nodes[i].v.phase.Dormant?)
  }

  function InterpretActive(nodes: seq<Option.T<Node>>) : Active {
    var honest := Shared.MapSome(nodes);
    var active := MapActive(nodes);
    if honest == active then
      // TODO require at least one active here
      All
    else if Quorum.Majority(Partition.Count(honest), Partition.Count(active)) then
      Majority
    // TODO additional states:
    // 1. at least one active
    // 2. superminority active
    else
      Dormant
  }

  ghost function {:opaque} MapFixed<Value, Sig>(regval: Value, nodes: seq<Option.T<Node>>) : (res: seq<bool>)
    ensures |nodes| == |res|
  {
    seq(|nodes|, (i: nat) requires i < |nodes| => nodes[i].Some? && nodes[i].v.claim.AuthEntry? && nodes[i].v.claim.val == regval)
  }

  ghost predicate InterpretFixed<Value, Sig>(val: Value, nodes: seq<Option.T<Node>>) {
    var honest := Shared.MapSome(nodes);
    var fixed := MapFixed(val, nodes);
    Quorum.Majority(Partition.Count(honest), Partition.Count(fixed))
  }

  datatype Transition<Value, Sig> =
    | Stabilize
    | Tick
    | Noop(dest: nat)
    | Fault(dest: nat, tx: API.Transmit<Message<Value, Sig>>)
    | Call(dest: nat, arg: Argument<Value, Sig>, openq: bool, active: Active, fixed: bool, honest: bool, meta: Option.T<Interface<Value, Sig>>)
    | Timeout(dest: nat, time: nat, openq: bool, openm: bool, allx: bool, nullok: bool, meta: Option.T<Interface<Value, Sig>>)
    | Message(dest: nat, created: nat, src: nat, msg: Message<Value, Sig>, presig: Sig, active: Active, openq: bool, openm: bool, allx: bool, nullok: bool, allq: bool, meta: Option.T<Interface<Value, Sig>>)

  function Localize<Value, Sig>(trans: Transition) : Option.T<Interface<Value, Sig>> {
    if trans.Call? || trans.Timeout? || trans.Message? then
      trans.meta
    else
      Option.None
  }

  ghost function Base<Value, Sig>(trans: Transition) : Physical.Transition {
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

  function {:opaque} MapTimedOut(nodes: seq<Option.T<Node>>) : (res: seq<bool>)
    ensures |nodes| == |res|
  {
    seq(|nodes|, (i: nat) requires i < |nodes| => nodes[i].Some? && nodes[i].v.phase.Late?)
  }

  function {:opaque} MapNullVote(nodes: seq<Option.T<Node>>) : (res: seq<bool>)
    ensures |nodes| == |res|
  {
    seq(|nodes|, (i: nat) requires i < |nodes| => nodes[i].Some? && nodes[i].v.phase.Late? && !nodes[i].v.claim.AuthEntry?)
  }

  predicate InterpretOpen(nodes: seq<Option.T<Node>>) {
    var honest := Shared.MapSome(nodes);
    var timeouts := MapTimedOut(nodes);
    Quorum.Majority(Partition.Count(honest), Partition.Count(timeouts))
  }

  predicate InterpretNullOk(nodes: seq<Option.T<Node>>) {
    var honest := Shared.MapSome(nodes);
    var nvotes := MapNullVote(nodes);
    Quorum.Majority(Partition.Count(honest), Partition.Count(nvotes))
  }

  ghost function Relabel<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, duration0: nat) : (Physical.State, Physical.Transition) -> Transition {
    (st: Physical.State, trans: Physical.Transition) =>
      var st' := Physical.New(sign, delay, duration0).next(st, trans);
      RelabelFor(sign, delay, st, st', trans)
  }

  ghost function RelabelFor<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, st: Physical.State, st': Physical.State, trans: Physical.Transition) : Transition {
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

        var newset := Net.Honest(st, trans.dest) && st.nodes[trans.dest].v.claim.AuthNull? && !st.nodes[trans.dest].v.phase.Late?;

        if trans.l.Call? then
          var honest := Net.Honest(st, trans.dest);
          var openq := InterpretOpen(st'.nodes);
          if trans.l.arg.Claim? then
            var fixed := newset && InterpretFixed(trans.l.arg.val, st'.nodes);
            Call(trans.dest, trans.l.arg, openq, InterpretActive(st'.nodes), fixed, honest, meta)
          else
            Call(trans.dest, trans.l.arg, openq, InterpretActive(st'.nodes), false, honest, meta)
        else if trans.l.Timeout? then
          var newset2 := Net.Honest(st, trans.dest) && !st.nodes[trans.dest].v.phase.Late?;

          var openq := InterpretOpen(st'.nodes);
          var openm := openq == InterpretOpen(st.nodes);
          var nullok := newset && openq && InterpretNullOk(st'.nodes);
          var allx := newset2 && (Shared.MapSome(st'.nodes) == MapTimedOut(st'.nodes));

          Timeout(trans.dest, trans.l.time, openq, openm, allx, nullok, meta)
        else
          assert trans.l.Message?;
          var openq := InterpretOpen(st'.nodes);
          var openm := openq == InterpretOpen(st.nodes);

          var newset1 := Net.Honest(st, trans.dest) && meta.Some? && meta.v.Receive? && meta.v.timeout;
          var newset3 := Net.Honest(st, trans.dest) && meta.Some? && meta.v.Receive? && meta.v.cert.Some?;
          var allx := newset1 && (Shared.MapSome(st'.nodes) == MapTimedOut(st'.nodes));
          var allq := newset3 && AllCertsReceived(st');
          var nullok := newset1 && InterpretNullOk(st'.nodes);
          Message(trans.dest, trans.l.created, trans.l.src, trans.l.msg, trans.l.presig, InterpretActive(st'.nodes), openq, openm, allx, nullok, allq, meta)
  }

  ghost predicate {:opaque} AllCertsReceived(st: Physical.State) {
    forall i: nat | i < |st.nodes| && Net.Honest(st, i) :: Shared.CheckViewCertNoProofs(st.nodes[i].v.cert)
  }

  type T<!Value(==), !Sig> = Spec.T<State, Transition, Task>

  ghost function Decoration<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, duration0: nat) : Decor.Refinement<Physical.State, Physical.Transition, Transition> {
    Decor.Refinement(relabel := Relabel(sign, delay, duration0), base := Base)
  }

  type LabelerT<!Value, !Sig(==), !P> = NetD.Labeler<Impl.Node<Value, Sig>, Message<Value, Sig>, Argument<Value, Sig>, Sig, Transition, Interface<Value, Sig>>

  ghost function Labeler<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, duration0: nat) : LabelerT<Value, Sig, Transition> {
    NetD.Labeler(
      decor := Decoration(sign, delay, duration0),
      interface := Impl.NodeInfo,
      localize := Localize)
  }

  ghost function New<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, duration0: nat) : T {
    NetD.Spec(sign, Physical.New(sign, delay, duration0), Labeler(sign, delay, duration0))
  }

  ghost function Decorated<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, duration0: nat) : T {
    Decor.Spec(Labeler(sign, delay, duration0).decor, Physical.New(sign, delay, duration0))
  }

  lemma NetDecorates<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, duration0: nat)
    ensures NetD.Refines(sign, Physical.New(sign, delay, duration0), Labeler(sign, delay, duration0))
  {
    reveal NetD.Refines();

    var lblr := Labeler(sign, delay, duration0);
    var net := Physical.New(sign, delay, duration0);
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
    ensures Decor.RefinesT(Decoration(sign, delay, duration0), Physical.New(sign, delay, duration0), Fn.Identity<Carrier>)
  {
    NetDecorates(sign, delay, duration0);
    NetD.DecoratesT(sign, Physical.New(sign, delay, duration0), Labeler(sign, delay, duration0), Fn.Identity<Carrier>);
  }

  lemma Refines<Value(!new), Sig(!new,00), Carrier(!new)>(sign: Signer, delay: nat, duration0: nat)
    ensures Inductive.Refines(
      Inductive.IdentityRefinementT(Fn.Identity<Carrier>),
      Decorated(sign, delay, duration0),
      New(sign, delay, duration0))
  {
    NetDecorates(sign, delay, duration0);
    NetD.SoundnessT(sign, Physical.New(sign, delay, duration0), Labeler(sign, delay, duration0), Fn.Identity<Carrier>);
  }
}

module ConcreteLatentPollWithRegister {
  import Copair
  import Option
  import Quorum
  import Partition
  
  import BaseSpec = SimpleSpec

  import Right = ConcreteLatentPoll
  import LeftA = EphemeralQuorum

  import Impl = ByzantineLatentVotingRoundImplementation
  import Shared = SharedCode

  import Net = Network
  import NetD = DecoratedNetwork
  import NetS = SimpleNetwork

  import Pair = SpecPair

  type Signer<!Value(==), !Sig> = Net.Signer<Right.Message<Value, Sig>, Sig>

  type State<Value, Sig> = (LeftA.State<Value>, Right.State<Value, Sig>)
  type Transition<Value, Sig> = (LeftA.Transition<Value>, Right.Transition<Value, Sig>)
  type Task<Value, Sig> = Copair.T<LeftA.Task, Right.Task<Value, Sig>>

  predicate {:opaque} HonestMatch(st: State) {
    && (|st.0.nodes| == |st.1.nodes|)
    && (forall i: nat | i < |st.0.nodes| :: st.0.nodes[i].Some? == st.1.nodes[i].Some?)
  }

  ghost function Init(init: State -> bool) : State -> bool {
    (st: State) =>
      && init(st)
      && (|st.0.nodes| == |st.1.nodes|)
      && HonestMatch(st)
  }

  ghost function Invar<Value(!new), Sig(!new,00)>(
    next: (State, Transition) -> State,
    invar: (State, Transition) -> bool)
    : (State, Transition) -> bool
  {
    (st: State, trans: Transition) =>
      var st' := next(st, trans);
      && invar(st, trans)
      && TransInvar(trans)
  }

  ghost predicate TransInvar(trans: Transition) {
    var decide := trans.0.Decide? && (trans.0.decision.Provisional? || trans.0.decision.Unanimous?);
    // && (decide ==> trans.1.Call? && trans.1.arg.Start?)
    && (decide ==> trans.1.Noop?)
    && (trans.1.Call? && trans.1.arg.Claim? ==> trans.0.Done? && (trans.1.dest == trans.0.id) && (trans.1.arg.val == trans.0.val))

    // TODO must add reg to correct corresponding trans.0 (weaken more than just Noop?)
    && (trans.1.Message? ==> (trans.0.Noop? || trans.0.Timeout? || (trans.0.Decide? && trans.0.decision.Failed?)) && (trans.1.msg.slot.AuthEntry? && trans.1.meta.Some? && (trans.1.meta.v.Receive?) ==> (!trans.0.Decide? && trans.0.reg.Some? && (trans.1.msg.slot.val == trans.0.reg.v))))
    // && (trans.1.Message? ==> (trans.1.msg.slot.AuthEntry? && trans.1.meta.Some? && (trans.1.meta.v.Receive?) ==> (trans.0.reg.Some? && (trans.1.msg.slot.val == trans.0.reg.v))))

    // && (trans.0.Decide? && trans.0.decision.Unanimous? ==> trans.1.Call? && trans.1.arg.Start? && trans.1.active.All?)
    && (trans.0.Decide? && trans.0.decision.Failed? ==> (trans.1.Timeout? || trans.1.Message?) && trans.1.openq)

    && (trans.0.Done? == (trans.1.Call? && trans.1.arg.Claim?))
    && (trans.0.Stabilize? == trans.1.Stabilize?)
    && (trans.0.Tick? == trans.1.Tick?)
    // && (trans.0.Noop? <== (trans.1.Noop? || trans.1.Fault?))
    && (decide || trans.0.Noop? <== (trans.1.Noop? || trans.1.Fault?))

    && ((trans.1.Message? && (!trans.1.openm || trans.1.allx)) || (trans.1.Timeout? && trans.1.openq) ==> ((trans.0.Decide? && trans.0.decision.Failed?) || (trans.0.Timeout? && trans.0.deadline.None?)))
    && (trans.0.Decide? && trans.0.decision.Failed? ==> (trans.1.Timeout? || trans.1.Message?) && trans.1.openq)

    && (trans.1.Message? && trans.1.meta.Some? && trans.1.meta.v.Receive? && trans.1.meta.v.cert.Some? && trans.1.meta.v.cert.v.val.Some? ==> !trans.0.Decide? && (trans.1.meta.v.cert.v.val == trans.0.reg))
    // && (trans.1.Message? && trans.1.meta.Some? && trans.1.meta.v.Receive? && trans.1.meta.v.cert.Some? && Shared.AuthSlotVal(Shared.LatestClaim(trans.1.meta.v.cert.v)).Some? ==> !trans.0.Decide? && (Shared.AuthSlotVal(Shared.LatestClaim(trans.1.meta.v.cert.v)).v == ) && (trans.1.meta.v.cert.v.val == trans.0.reg))

    // && ((trans.0.Decide? && trans.0.decision.Failed?) || (trans.0.Timeout? && trans.0.reg.Some?) <== (trans.1.Timeout? || trans.1.Message?) && trans.1.openq && !trans.1.openm)

    // && (trans.1.Call? || trans.1.Message? ==> trans.0.Timeout? || trans.0.Decide?)
    // && ((trans.1.Call? || trans.1.Message?) && !trans.1.active.Dormant? && trans.0.Timeout? ==> trans.0.deadline.None?)
    // && ((trans.1.Call? || trans.1.Message?) && !trans.1.active.Dormant? && trans.0.Decide? ==> trans.0.decision.Failed?)
  }

  ghost function {:opaque} MapFixed<Value, Sig>(regval: Value, nodes: seq<Option.T<Right.Node>>) : seq<bool> {
    seq(|nodes|, (i: nat) requires i < |nodes| => nodes[i].Some? && (nodes[i].v.claim.AuthEntry? || nodes[i].v.claim.AuthOld?) && nodes[i].v.claim.val == regval)
  }

  ghost predicate InterpretFixed<Value, Sig>(val: Value, nodes: seq<Option.T<Right.Node>>) {
    var honest := Shared.MapSome(nodes);
    var fixed := MapFixed(val, nodes);
    Quorum.Majority(Partition.Count(honest), Partition.Count(fixed))
  }

  ghost function New<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, duration0: nat)
    : BaseSpec.T<State, Transition, Task>
  {
    var spec := LeftA.New(delay, duration0);
    var lblr1 := Right.Labeler(sign, delay, duration0);
    var spec1 := NetD.Spec(sign, NetS.New(delay, sign, Impl.Program(duration0 := duration0)), lblr1);
    assert spec1 == Right.New(sign, delay, duration0);
    var pspec := Pair.Spec(spec, spec1);

    pspec.(init := Init(pspec.init), invar := Invar(pspec.next, pspec.invar))
  }
}

module LatentQuorum {
  import Fn = Function
  import Option
  import Partition
  import Quorum
  import Shared = SharedCode

  import Spec = SimpleSpec

  datatype AuthSlot<Value> = 
    | AuthNull
    | AuthEntry(val: Value)
    | AuthOld(val: Value, view: nat)

  function AbstractAuthSlot(slot: Shared.AuthSlot) : AuthSlot {
    if slot.AuthNull? then
      AuthNull
    else if slot.AuthOld? then
      AuthOld(val := slot.val, view := slot.view)
    else
      AuthEntry(val := slot.val)
  }

  datatype Node<Value> = Node(prev: Option.T<AuthSlot>, entry: Option.T<AuthSlot>)

  datatype Phase =
    | Blocked
    | Ambivalent
    | Active

  datatype State<Value> = State(
    delay: nat,
    stable: bool,
    time: nat,
    reg: Option.T,
    phase: Phase,
    open: Option.T<(bool, nat)>,
    alldormant: bool,
    status: Status,
    nodes: seq<Option.T<Node>>
  )

  predicate Honest(st: State, i: nat) {
    && i < |st.nodes|
    && st.nodes[i].Some?
  }

  predicate NodeInit(st: State, i: nat) {
    Honest(st, i)
    ==>
    var node := st.nodes[i].v;
    && node.prev.None?
    && node.entry.None?
  }

  ghost function Init(delay: nat) : State -> bool {
    (st: State) => 
      && st.delay == delay
      && !st.stable
      && st.time == 0
      && st.reg.None?
      && st.phase.Blocked?
      && st.open.None?
      && st.alldormant
      && st.status.Default?
      && (forall i: nat | i < |st.nodes| :: NodeInit(st, i))
  }

  datatype Status =
    | Default
    | Fixed
    | NullOk

  datatype Transition<Value> =
    | Noop
    | Stabilize
    | Tick
    | Start(phase: Phase, id: nat, open: bool, wakeup: bool, prev: Option.T<AuthSlot>)
    | Fix(id: nat, fixed: bool)
    | Assign(v: Option.T<Value>)
    | MaybeOpen(phase: Phase, open: bool, openm: bool, allx: bool, nullok: bool)
    | Set(nullok: bool, allx: bool)
    | Done(phase: Phase, id: nat, entry: AuthSlot, allx: bool, nullok: bool, allq: bool)

  predicate TimelyPending(st: State) {
    && st.stable
    && st.open.Some?
    && st.open.v.1 + st.delay < st.time
  }

  ghost predicate {:opaque} AllHonestComplete(st: State) {
    forall dest: nat | Honest(st, dest) :: st.nodes[dest].v.entry.Some?
  }

  ghost predicate Invar(st: State, trans: Transition) {
    var st' := Next(st, trans);

    // && (trans.Start? && trans.fixed ==> !st'.phase.Blocked?)
    && (st.phase.Active? && trans.Start? ==> trans.phase.Active?)
    && (trans.Fix? && trans.fixed ==> !st.status.NullOk?)
    && (trans.Fix? && trans.fixed ==> st.reg.Some?)
    && (trans.Start? && trans.open ==> !st'.phase.Blocked?)
    && (trans.Start? && trans.prev.Some? ==> !trans.prev.v.AuthEntry?)

    ////
    // TODO need trans.MaybeOpen? && trans.open ==> !st.phase.Blocked?
    // probably can only obtain this by implementing nacks
    && (trans.MaybeOpen? && (trans.nullok || trans.allx) ==> !st'.phase.Blocked?)
    && (trans.MaybeOpen? && st.phase.Active? ==> trans.phase.Active?)
    && (trans.MaybeOpen? ==> (trans.openm == (trans.open == st.open.Some?)))
    && (trans.MaybeOpen? && trans.open ==> !st'.phase.Blocked?)
    // && (trans.MaybeOpen? && trans.nullok ==> st'.open)
    && (trans.MaybeOpen? && trans.nullok ==> trans.open)

    // TODO redundant? false?
    // && (trans.MaybeOpen? ==> trans.openm)
    && (trans.MaybeOpen? && trans.allx ==> trans.open)
    // && (trans.MaybeOpen? && !trans.openm ==> trans.open)
    ////

    && (trans.Set? ==> !st.phase.Blocked?)
    && (trans.Set? && trans.nullok ==> !st.status.Fixed?)

    // TODO might need condition over trans.Start? && trans.open
    // && (trans.Start? ==> (trans.open == st'.open))

    // && (trans.Done? && trans.nullok ==> !st'.phase.Blocked?)
    && (trans.Done? ==> !st.phase.Blocked?)

    && (trans.Done? ==> st.open.Some?)
    // && (trans.Start? && trans.status.NullOk? ==> !st.status.Fixed?)
    && (trans.Done? && !trans.entry.AuthEntry? ==> st.status.NullOk?)
    && (trans.Done? && trans.entry.AuthEntry? ==> st.reg.Some?)
    && (trans.Done? ==> Honest(st, trans.id))
    && (trans.Done? ==> trans.allq == (st.nodes[trans.id].v.entry.None? && AllHonestComplete(st')))

    // && (trans.Tick? && TimelyPending(st) ==> AllHonestComplete(st))
    && (trans.Tick? && TimelyPending(st) ==> st.open.v.0 && AllHonestComplete(st))
  }

  function {:opaque} NodesNotPastView(nodes: seq<Option.T<Node>>, view: nat) : (res: seq<bool>)
    ensures |nodes| == |res|
  {
    seq(|nodes|, (i: nat) requires i < |nodes| => nodes[i].Some? && (nodes[i].v.prev.None? || !nodes[i].v.prev.v.AuthOld? || nodes[i].v.prev.v.view <= view))
  }

  predicate ViewsBoundedBelow(nodes: seq<Option.T<Node>>, view: nat) {
    var honest := Shared.MapSome(nodes);
    var part := NodesNotPastView(nodes, view);
    Quorum.Majority(Partition.Count(honest), Partition.Count(part))
  }

  function NextEntry(st: State, trans: Transition) : Option.T<AuthSlot> {
    if trans.Done? then
      if st.status.Fixed? && st.reg.Some? then
        Option.Some(AuthEntry(st.reg.v))
      else if !trans.entry.AuthEntry? && !st.status.NullOk? then
        Option.None
      else if trans.entry.AuthOld? && !ViewsBoundedBelow(st.nodes, trans.entry.view) then
        Option.None
      else
        Option.Some(trans.entry)
    else
      Option.None
  }

  function Next(st: State, trans: Transition) : State {
    if trans.Stabilize? then
      st.(stable := true)
    else if trans.Tick? then
      st.(time := st.time + 1)
    else if trans.Start? then
      var phase := if st.phase.Blocked? || trans.phase.Active? then trans.phase else st.phase;
      var alldormant := st.alldormant && !trans.wakeup;

      var node := if trans.id < |st.nodes| then st.nodes[trans.id] else Option.None;
      var node' := if node.Some? && node.v.prev.None? && trans.prev.Some? then Option.Some(node.v.(prev := trans.prev)) else node;
      var nodes := if trans.id < |st.nodes| then st.nodes[trans.id := node'] else st.nodes;

      // var prev := if Honest(st, trans.id) && st.nodes[trans.id].v.prev.None? then trans.prev else st.nodes[trans.id].v.prev;
      // var node := st.nodes[trans.id].v.(prev := prev);
      // var nodes := if Honest(st, trans.id) then st.nodes[trans.id := Option.Some(node)] else st.nodes;

      st.(phase := phase, alldormant := alldormant, nodes := nodes)
    else if trans.Fix? then
      var status := if st.status.Default? && trans.fixed && st.reg.Some? then Fixed else st.status;
      st.(status := status)
    else if trans.Assign? then
      var assign := if st.reg.None? && trans.v.Some? then trans.v else st.reg;
      st.(reg := assign)
    else if trans.MaybeOpen? then
      var status := if st.status.Default? && trans.nullok then NullOk else st.status;
      var phase := if st.phase.Blocked? || trans.phase.Active? then trans.phase else st.phase;
      if phase.Blocked? then
        st
      else
        var open0 := if st.open.None? && trans.open then Option.Some((false, st.time)) else st.open;
        var open := if open0.Some? && !open0.v.0 && trans.allx then Option.Some((true, st.time)) else open0;
        st.(phase := phase, status := status, open := open)
    else if trans.Done? then
      if st.open.Some? && Honest(st, trans.id) then
        var phase := if st.phase.Blocked? || trans.phase.Active? then trans.phase else st.phase;
        var status := if st.status.Default? && trans.nullok then NullOk else st.status;
        var open := if !st.open.v.0 && trans.allx then Option.Some((true, st.time)) else st.open;
        var node := st.nodes[trans.id].v;
        if node.entry.None? then
          // var entry := trans.entry.Some? || !st.status.NullOk?;
          // var node' := node.(entry := Option.Some(st.reg.Some? && (entry || st.status.Fixed?)));
          var node' := node.(entry := NextEntry(st, trans));
          st.(phase := phase, status := status, open := open, nodes := st.nodes[trans.id := Option.Some(node')])
        else
          st.(phase := phase, status := status, open := open)
      else
        st
    else if trans.Set? then
      if !st.phase.Blocked? then
        var status := if st.status.Default? && trans.nullok then NullOk else st.status;
        var open0 := if st.open.None? then Option.Some((false, st.time)) else st.open;
        var open := if open0.Some? && !open0.v.0 && trans.allx then Option.Some((true, st.time)) else open0;
        st.(open := open, status := status)
      else
        st
    else
      assert trans.Noop?;
      st
  }

  // TODO additional condition: if superminority active, phase will eventually become active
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
      && st.phase.Active?
      && st.nodes[task.id].v.entry.None?
      ==>
      && trans.Done?
      && trans.id == task.id
  }

  type T<!Value> = Spec.T<State, Transition, Task>

  ghost function New(delay: nat) : T {
    Spec.T(init := Init(delay), next := Next, invar := Invar, fair := Fair)
  }
}

module CompoundQuorum {
  import Copair
  import Option
  import Quorum
  import Partition
  
  import BaseSpec = SimpleSpec

  import Right = LatentQuorum
  import LeftA = EphemeralQuorum

  import Impl = ByzantineLatentVotingRoundImplementation
  import Shared = SharedCode

  import Net = Network
  import NetD = DecoratedNetwork
  import NetS = SimpleNetwork

  import Pair = SpecPair

  type State<Value> = (LeftA.State<Value>, Right.State<Value>)
  type Transition<Value> = (LeftA.Transition<Value>, Right.Transition<Value>)
  type Task<Value> = Copair.T<LeftA.Task, Right.Task>

  predicate {:opaque} HonestMatch(st: State) {
    && (|st.0.nodes| == |st.1.nodes|)
    && (forall i: nat | i < |st.0.nodes| :: st.0.nodes[i].Some? == st.1.nodes[i].Some?)
  }

  ghost function Init(init: State -> bool) : State -> bool {
    (st: State) =>
      && init(st)
      && HonestMatch(st)
  }

  ghost function Invar<Value(!new)>(
    next: (State, Transition) -> State,
    invar: (State, Transition) -> bool)
    : (State, Transition) -> bool
  {
    (st: State, trans: Transition) =>
      var st' := next(st, trans);
      && invar(st, trans)
      && TransInvar(trans)

      // && (trans.1.Done? && (st.0.decision.Undecided? || st.0.decision.Failed?) ==> !trans.1.entry)

      // && (st.1.reg.Some? == (st.0.decision.Provisional? || st.0.decision.Unanimous?))

      // && (trans.1.Start? && trans.1.status ==> !st'.1.phase.Blocked?) // TODO push down
      // && (st.1.phase.Active? && trans.1.Start? ==> trans.1.phase.Active?) // TODO push down
      // && (trans.0.Decide? && trans.0.decision.Unanimous? ==> trans.0.decision.sendt == st.0.time) // TODO push down
      // && (trans.0.Decide? && trans.0.decision.Unanimous? ==> (st.0.decision.Undecided? || st.0.decision.Provisional?) && st.0.deadline.Some?) // TODO push down
      // && (trans.0.Decide? && trans.0.decision.Undecided? ==> st.0.decision.Undecided?) // TODO push down
      // && (trans.0.Decide? && trans.0.decision.Failed? ==> st.0.decision.Undecided? || st.0.decision.Failed?) // TODO push down

  }

  ghost predicate TransInvar(trans: Transition) {
    var decide := trans.0.Decide? && (trans.0.decision.Provisional? || trans.0.decision.Unanimous?);

    && (decide ==> trans.1.Assign? && (trans.1.v == Option.Some(trans.0.decision.v))) // && !trans.1.fixed)
    // && (trans.0.Decide? && (trans.0.decision.Unanimous? || trans.0.decision.Provisional?) ==> trans.1.Assign?) // && !trans.1.allx)
    && (trans.0.Done? ==> trans.1.Fix?)
    && ((trans.1.Assign? && trans.1.v.Some?) == (trans.0.Decide? && (trans.0.decision.Provisional? || trans.0.decision.Unanimous?)))
    // && ((trans.1.Start? && (!trans.1.openm || trans.1.allx)) || trans.1.Set? ==> ((trans.0.Decide? && trans.0.decision.Failed?) || (trans.0.Timeout? && trans.0.deadline.None?)))
    // && (trans.0.Decide? && trans.0.decision.Failed? ==> (trans.1.Set? || trans.1.Done? || (trans.1.Start? && trans.1.open)))

    ////
    // && (decide ==> trans.1.MaybeOpen? && (trans.1.assign == Option.Some(trans.0.decision.v))) // && !trans.1.fixed)
    // && (trans.0.Decide? && (trans.0.decision.Unanimous? || trans.0.decision.Provisional?) ==> trans.1.MaybeOpen? && !trans.1.allx)
    // && (trans.0.Done? ==> (trans.1.MaybeOpen? && trans.1.assign.None?))
    // && ((trans.1.MaybeOpen? && trans.1.assign.Some?) == (trans.0.Decide? && (trans.0.decision.Provisional? || trans.0.decision.Unanimous?)))
    && ((trans.1.MaybeOpen? && (!trans.1.openm || trans.1.allx)) || trans.1.Set? ==> ((trans.0.Decide? && trans.0.decision.Failed?) || (trans.0.Timeout? && trans.0.deadline.None?)))
    && (trans.0.Decide? && trans.0.decision.Failed? ==> (trans.1.Set? || trans.1.Done? || (trans.1.MaybeOpen? && trans.1.open)))
    ////

    // && (trans.1.Claim? ==> trans.0.Done? && (trans.1.dest == trans.0.id) && (trans.1.val == trans.0.val))
    // && (trans.1.Done? ==> trans.0.Noop?) // && (trans.1.entry ==> (trans.0.reg.Some?))) //  && (trans.1.msg.slot.val == trans.0.reg.v))))

    && (trans.0.Stabilize? == trans.1.Stabilize?)
    && (trans.0.Tick? == trans.1.Tick?)
    // && (trans.0.Noop? <== trans.1.Noop?)

    && (trans.1.Done? ==> trans.0.Noop? || trans.0.Timeout? || (trans.0.Decide? && trans.0.decision.Failed?))
    // && (trans.0.Decide? && trans.0.decision.Unanimous? ==> trans.1.phase.Active?)
    // && (trans.0.Decide? && trans.0.decision.Failed? ==> trans.0.deadline.None?)

    && (trans.1.Done? && trans.1.entry.AuthEntry? ==> !trans.0.Decide? && trans.0.reg.Some? && trans.1.entry.val == trans.0.reg.v)

    // && ((trans.0.Decide? && trans.0.decision.Failed?) || (trans.0.Timeout? && trans.0.deadline.None?)) ==> (trans.1.Start? && trans.1.open

    // XXX incorrect: clock can be early but not late to get !trans.1.phase.Blocked?
    // added: required for prepare deadline to match view-change phase
    // && (trans.1.Start? && !trans.1.phase.Blocked? ==> ((trans.0.Decide? && trans.0.decision.Failed?) || (trans.0.Timeout? && trans.0.deadline.None?)))

    // XXX incorrect: if timeout after decision, then st.open but !st'.open
    // && (trans.0.Timeout? && trans.1.Start? ==> trans.1.openm)

    // TODO want in interpretation:
    // decide + failed => set + nullok
    // decide + !failed => start + openm
    // timeout + none deadline => start + !open or set
    // timeout + some deadline => start + open or set
  }

  // ghost function {:opaque} MapFixed<Value, Sig>(regval: Value, nodes: seq<Option.T<Right.Node>>) : seq<bool> {
  //   seq(|nodes|, (i: nat) requires i < |nodes| => nodes[i].Some? && nodes[i].v.claim.AuthEntry? && nodes[i].v.claim.val == regval)
  // }

  // ghost predicate InterpretFixed<Value, Sig>(val: Value, nodes: seq<Option.T<Right.Node>>) {
  //   var honest := Shared.MapSome(nodes);
  //   var fixed := MapFixed(val, nodes);
  //   Quorum.Majority(Partition.Count(honest), Partition.Count(fixed))
  // }

  ghost function New<Value(!new)>(delay: nat, duration0: nat)
    : BaseSpec.T<State, Transition, Copair.T<LeftA.Task, Right.Task>>
  {
    // var spec := Reg.ASpec<Value>();
    var lspec := LeftA.New(delay, duration0);
    var rspec := Right.New(delay);
    // var lblr1 := Right.Labeler(sign, delay, duration0);
    // var spec1 := NetD.Spec(sign, NetS.New(delay, sign, Impl.Program(duration)), lblr1);
    // assert spec1 == Right.New(sign, delay, duration0);
    var pspec := Pair.Spec(lspec, rspec);

    pspec.(init := Init(pspec.init), invar := Invar(pspec.next, pspec.invar))
  }
}

module CompoundPollPackage {
  import Option
  import Fn = Function
  import Copair

  import Base = ConcreteLatentPollBase
  import Concrete = ConcreteLatentPollWithRegister
  import Abstract = CompoundQuorum

  import Left = EphemeralQuorum
  import RightC = ConcreteLatentPoll
  import RightA = LatentQuorum

  import BaseSpec = SimpleSpec
  import Inductive = SimpleInductive
  import Order
  import Pair = SpecPair

  import Net = Network
  import NetD = DecoratedNetwork

  import Shared = SharedCode

  import Encapsulate

  ghost function ComputePrev(prev: Option.T<Shared.ViewCert>) : Option.T<RightA.AuthSlot> {
    if prev.None? then
      Option.None
    else
      Option.Some(RightA.AbstractAuthSlot(Shared.ComputePrevClaim(prev.v)))
  }
  //   if cert.Some? then
  //     var claim := Shared.LatestClaim(cert.v);
  //     if claim.AuthEntry? then
  //       var view := cert.v.view;
  //       var val := claim.val;
  //       Option.Some(RightA.AuthOld(val, view))
  //     else if claim.AuthOld? then
  //       var view := claim.view;
  //       var val := claim.val;
  //       Option.Some(RightA.AuthOld(val, view))
  //     else
  //       Option.Some(RightA.AuthNull)
  //   else
  //     Option.None
  // }

  // function InterpretAuthSlot(slot: Shared.AuthSlot) : RightA.AuthSlot {
  //   if slot.AuthNull? then
  //     RightA.AuthNull
  //   else if slot.AuthOld? then
  //     RightA.AuthOld(val := slot.val, view := slot.view)
  //   else
  //     RightA.AuthEntry(val := slot.val)
  // }

  ghost function InterpretRight(trans: Concrete.Transition) : RightA.Transition {
    if trans.0.Decide? && (trans.0.decision.Provisional? || trans.0.decision.Unanimous?) then
      if trans.1.Noop? then
        RightA.Assign(v := Option.Some(trans.0.decision.v))
      else
        // unreachable
        RightA.Noop
    else if trans.1.Stabilize? then
      RightA.Stabilize
    else if trans.1.Tick? then
      RightA.Tick
    else if trans.1.Timeout? then
      if trans.1.openq then
        RightA.Set(nullok := trans.1.nullok, allx := trans.1.allx)
      else
        RightA.Noop

    else if trans.1.Call? && trans.1.arg.Start? then
      // if trans.1.arg.prev.Some? then
      //   var claim := Shared.LatestClaim(trans.1.arg.prev.v);
      //   if claim.AuthSlot? then
      //     var view := trans.1.arg.prev.v.view;
      //     var val := trans.1.arg.prev.v.val;
          
      //   RightA.Start(phase := RightC.InterpretPhase(trans.1.active), id := trans.1.dest, open := trans.1.openq, wakeup := trans.1.honest, prev := trans.1.arg.prev)
      // else
      var prev := if trans.1.meta.Some? && trans.1.meta.v.NewStart? then ComputePrev(trans.1.arg.prev) else Option.None;
      RightA.Start(phase := RightC.InterpretPhase(trans.1.active), id := trans.1.dest, open := trans.1.openq, wakeup := trans.1.honest, prev := prev)
    else if trans.1.Call? && trans.1.arg.Claim? then
      RightA.Fix(id := trans.1.dest, fixed := trans.1.fixed)
    else if trans.1.Message? then
      if trans.1.meta.Some? && trans.1.meta.v.Receive? && trans.1.meta.v.cert.Some? then
        var claim := Shared.LatestClaim(trans.1.meta.v.cert.v);
        var entry := RightA.AbstractAuthSlot(claim);
        // var entry := if claim.AuthNull? then Option.None else Option.Some(claim.val);
        // var entry := if claim.AuthNull? then RightA.AuthNull else if claim.AuthOld? then RightA.AuthOld(val := claim.val, view := claim.view) else RightA.AuthEntry(val := claim.val);
        RightA.Done(phase := RightC.InterpretPhase(trans.1.active), id := trans.1.dest, entry := entry, nullok := trans.1.nullok, allx := trans.1.allx, allq := trans.1.allq)
        // RightA.Done(phase := RightC.InterpretPhase(trans.1.active), id := trans.1.dest, entry := trans.1.meta.v.cert.v.val, nullok := trans.1.nullok, allx := trans.1.allx, allq := trans.1.allq)
      else
        RightA.MaybeOpen(phase := RightC.InterpretPhase(trans.1.active), open := trans.1.openq, openm := trans.1.openm, nullok := trans.1.nullok, allx := trans.1.allx)
    else
      RightA.Noop
  }

  ghost function Interpret(trans: Concrete.Transition) : Abstract.Transition {
    (trans.0, InterpretRight(trans))
  }

  ghost predicate MatchSome(st: Concrete.State, ast: Abstract.State) {
    && (st.0 == ast.0)
    && Shared.MatchSome(st.1.nodes, ast.1.nodes)
  }

  ghost predicate {:opaque} Init<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, duration0: nat, interp: Concrete.State -> Abstract.State) {
    forall st: Concrete.State, ast | Concrete.New(sign, delay, duration0).init(st) && ast == interp(st) :: MatchSome(st, ast)
  }

  lemma CheckDecoration<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, duration0: nat)
    ensures NetD.Refines(sign, Base.New(sign, delay, duration0), RightC.Labeler(sign, delay, duration0))
  {
    reveal NetD.ConsistentInterface();
    reveal NetD.Refines();
  }

  ghost predicate Sound<Value(!new), Sig(!new,00), ConcreteCarrier(!new), AbstractCarrier(!new)>(sign: Concrete.Signer, delay: nat, duration0: nat) {
    exists ref: Inductive.Refinement ::
      var lessf: Order.T<ConcreteCarrier> -> Order.T<AbstractCarrier> :| true;
      && (ref.lessf == lessf || ref.lessf != lessf)
      && Init(sign, delay, duration0, ref.interp.st)
      && Inductive.Refines(ref, Concrete.New(sign, delay, duration0), Abstract.New(delay, duration0))
      && ref.interp.trans == Interpret
  }
}
