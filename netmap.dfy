include "std.dfy"
include "api.dfy"
include "vapimap.dfy"
include "net.dfy"
include "label.dfy"
include "specop.dfy"

module Reimplement2 {
  import Fn = Function
  import Base = SimpleSpec
  import Inductive = SimpleInductive
  import Abstraction = SimpleSpecAbstraction
  import Order

  datatype Refinement<!State0, !State1> = Refinement(
    interp: State0 -> State1,
    invert: State1 -> State0,
    invar: State0 -> bool)

  function Init<State0, State1(==)>(interp: State0 -> State1, invert: State1 -> State0, init: State0 -> bool) : State1 -> bool {
    (st: State1) => init(invert(st)) && (interp(invert(st)) == st)
  }

  function Next<State0, State1, Transition>(interp: State0 -> State1, invert: State1 -> State0, next: (State0, Transition) -> State0) : (State1, Transition) -> State1 {
    (st: State1, trans: Transition) => interp(next(invert(st), trans))
  }

  function Invar<State0, State1(==), Transition>(interp: State0 -> State1, invert: State1 -> State0, invar0: State0 -> bool, next: (State0, Transition) -> State0, invar: (State0, Transition) -> bool) : (State1, Transition) -> bool {
    (st: State1, trans: Transition) => 
      var st' := Next(interp, invert, next)(st, trans);
      && invar(invert(st), trans)
      && (interp(invert(st)) == st)
      && (interp(invert(st')) == st')
      && invar0(invert(st))
      && invar0(invert(st'))
  }

  function Fair<State0, State1, Transition, Task>(invert: State1 -> State0, fair: (Task, State0, Transition) -> bool) : (Task, State1, Transition) -> bool {
    (task: Task, st: State1, trans: Transition) => fair(task, invert(st), trans)
  }

  function Spec<State0, State1(==), Transition, Task>(ref: Refinement<State0, State1>, spec: Base.T<State0, Transition, Task>) : Base.T<State1, Transition, Task> {
    Base.T(init := Init(ref.interp, ref.invert, spec.init), next := Next(ref.interp, ref.invert, spec.next), invar := Invar(ref.interp, ref.invert, ref.invar, spec.next, spec.invar), fair := Fair(ref.invert, spec.fair))
  }

  function Measure<State0, State1, Transition, Task, Carrier>(less: Order.T<Carrier>, task: Task, st: State0, trans: Transition, mu: Task -> Carrier) : Carrier {
    mu(task)
  }

  function Embed<State0, State1, Transition, Task, Carrier>(ref: Refinement<State0, State1>) : Inductive.Refinement<State0, Transition, Task, Carrier, State1, Transition, Task, Carrier> {
    Inductive.Refinement(
      lessf := Fn.Identity,
      interp := Abstraction.T(st := ref.interp, trans := Fn.Identity),
      measure := Measure<State0, State1, Transition, Task, Carrier>,
      invar := ref.invar)
  }

  function EmbedT<State0, State1, Transition, Task, Carrier>(ref: Refinement<State0, State1>, dummy: Carrier -> Carrier) : Inductive.Refinement<State0, Transition, Task, Carrier, State1, Transition, Task, Carrier> {
    Embed(ref)
  }

  predicate Inverts<State0(==), State1>(ref: Refinement<State0, State1>, st: State0) {
    ref.invert(ref.interp(st)) == st
  }

  ghost predicate {:opaque} Inverse<State0(!new), State1(!new)>(ref: Refinement<State0, State1>) {
    forall st | ref.invar(st) :: Inverts(ref, st)
  }

  ghost predicate InvarInit<State0(!new), Transition(!new), Task(!new)>(invar: State0 -> bool, spec: Base.T<State0, Transition, Task>) {
    forall st | spec.init(st) :: invar(st)
  }

  ghost predicate InvarPres<State0(!new), Transition(!new), Task(!new)>(invar: State0 -> bool, spec: Base.T<State0, Transition, Task>) {
    forall st, trans | invar(st) :: invar(spec.next(st, trans))
  }

  lemma Refines<State0(!new), State1(!new), Transition(!new), Task(!new), Carrier(!new)>(ref: Refinement<State0, State1>, spec: Base.T<State0, Transition, Task>)
    requires Inverse(ref)
    requires InvarInit(ref.invar, spec)
    requires InvarPres(ref.invar, spec)
    ensures Inductive.Refines(Embed<State0, State1, Transition, Task, Carrier>(ref), spec, Spec(ref, spec))
  {
    reveal Inductive.Refines();

    forall st | ref.invar(st)
      ensures ref.invert(ref.interp(st)) == st
    {
      reveal Inverse();
      assert Inverts(ref, st);
    }
  }

  lemma RefinesT<State0(!new), State1(!new), Transition(!new), Task(!new), Carrier(!new)>(ref: Refinement<State0, State1>, spec: Base.T<State0, Transition, Task>, id: Carrier -> Carrier)
    requires Inverse(ref)
    requires InvarInit(ref.invar, spec)
    requires InvarPres(ref.invar, spec)
    ensures Inductive.Refines(EmbedT<State0, State1, Transition, Task, Carrier>(ref, id), spec, Spec(ref, spec))
  {
    Refines<State0, State1, Transition, Task, Carrier>(ref, spec);
  }
}

module NetmapSpec {
  import Fn = Function
  import Option
  import InfiniteMap

  import Spec = SimpleSpec
  import Map = SpecMap
  import Inductive = SimpleInductive
  import Decor = Decoration

  import API
  import Physical = APIMap
  import Virtual = VirtualAPIMap
  import Extension = APIMapInfiniteExtension
  import Net = Network
  import NetS = SimpleNetwork
  import NetD = DecoratedNetwork

  ghost function CSpec<Tag(!new), Node, Aux, Message(!new), ArgumentM, Argument, Label, InterfaceM, Nondet(!new)>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblrm: NetD.Labeler<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>)
    : NetD.SpecT<imap<Tag, Label>, Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)>
  {
    var net := NetS.New(delay, sign, Physical.Program(impl, lblrm.interface));
    NetD.Spec(sign, net, lblrm)
  }

  ghost function SignTag<Tag, Message, Nondet>(sign: Net.Signer<(Tag, Message), Nondet>, tag: Tag) : Net.Signer<Message, Nondet> {
    (src: nat, msg: Message, nondet: Nondet) => sign(src, (tag, msg), nondet)
  }

  ghost function NetSpecAt<Tag(!new), Node, Message(!new), Argument, Nondet(!new), Label, Interface>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    prog: API.Program<Node, Message, Argument, Nondet>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    tag: Tag)
    : NetD.SpecT<Label, Node, Message>
  {
    var decor := Decor.Refinement(lblr(tag).decor.relabel, lblr(tag).decor.base);
    Decor.Spec(decor, NetS.New(delay, SignTag(sign, tag), prog))
  }

  ghost function NetSpec<Tag(!new), Node, Message(!new), Argument, Nondet(!new), Label, Interface>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    prog: API.Program<Node, Message, Argument, Nondet>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>)
    : Tag -> NetD.SpecT<Label, Node, Message>
  {
    (tag: Tag) => NetSpecAt(delay, sign, prog, lblr, tag)
  }

  ghost function AInit<Tag(!new), Node, Aux, Message(!new), ArgumentM, Argument, Nondet(!new), InterfaceM>(
    delay: nat,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    interface: Virtual.Interface<Tag, Node, Message, ArgumentM, Nondet, InterfaceM>,
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    init: imap<Tag, Net.State<Node, Message>> -> bool)
    : imap<Tag, Net.State<Node, Message>> -> bool
  {
    var prog := Virtual.Program(coupling, interface);
    (st: imap<Tag, Net.State<Node, Message>>) =>
      && init(st)
      && Net.Init(delay, prog.init)(StateInvert(st))
      && (st == StateInterpVirtual(StateInvert(st)))
      && Extension.ZeroExtendTruncateInversion(zero, auxf, StateInvert(st).nodes)
  }
    
  ghost predicate {:opaque} AInvarNext<Tag(!new), Node, Aux, Message(!new), ArgumentM, Argument, Nondet(!new), Label, InterfaceM>(
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    interface: Virtual.Interface<Tag, Node, Message, ArgumentM, Nondet, InterfaceM>,
    base: imap<Tag, Label> -> Net.Transition<(Tag, Message), ArgumentM, Nondet>,
    next: (imap<Tag, Net.State<Node, Message>>, imap<Tag, Label>) -> imap<Tag, Net.State<Node, Message>>,
    st: imap<Tag, Net.State<Node, Message>>,
    trans: imap<Tag, Label>)
  {
    var prog := Virtual.Program(coupling, interface);
    var st' := next(st, trans);
    && (StateInvert(st') == Net.Next(sign, prog.auth, prog.run)(StateInvert(st), base(trans)))
    && Extension.ZeroExtendTruncateInversion(zero, auxf, StateInvert(st').nodes)
    && (st' == StateInterpVirtual(StateInvert(st')))
  }

  ghost function {:opaque} AInvar<Tag(!new), Node, Aux, Message(!new), ArgumentM, Argument, Nondet(!new), Label, InterfaceM>(
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    // interface: Virtual.Interface<Tag, Node, Message, ArgumentM, Nondet, InterfaceM>,
    // base: imap<Tag, Label> -> Net.Transition<(Tag, Message), ArgumentM, Nondet>,
    next: (imap<Tag, Net.State<Node, Message>>, imap<Tag, Label>) -> imap<Tag, Net.State<Node, Message>>,
    invar: (imap<Tag, Net.State<Node, Message>>, imap<Tag, Label>) -> bool)
    : (imap<Tag, Net.State<Node, Message>>, imap<Tag, Label>) -> bool
  {
    (st: imap<Tag, Net.State<Node, Message>>, trans: imap<Tag, Label>) =>
      && invar(st, trans)
      && NetD.ConsistentInterface(sign, lblrm, StateInvert(st), trans)
      && AInvarNext(sign, coupling, zero, auxf, lblrm.interface, lblrm.decor.base, next, st, trans)
      && Extension.ZeroExtendTruncateInversion(zero, auxf, StateInvert(st).nodes)
      && (st == StateInterpVirtual(StateInvert(st)))
      && (trans == lblrm.decor.relabel(StateInvert(st), lblrm.decor.base(trans)))
  }

  ghost function ASpec0<Tag(!new), Node, Message(!new), ArgumentM, Argument, Nondet(!new), Label, InterfaceM, Interface>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>)
    : Spec.T<imap<Tag, Net.State<Node, Message>>, imap<Tag, Label>, (Tag, Net.Task<Message>)>
  {
    Map.Spec(NetSpec(delay, sign, coupling.local, lblr))
  }

  ghost predicate {:opaque} AInvar0<Tag(!new), Node, Message(!new), ArgumentM, Argument, Nondet(!new), Label, InterfaceM, Interface>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    st: imap<Tag, Net.State<Node, Message>>,
    trans: imap<Tag, Label>)
  {
    ASpec0(delay, sign, coupling, lblr, lblrm).invar(st, trans)
  }

  ghost function ASpec<Tag(!new), Node, Aux, Message(!new), ArgumentM, Argument, Nondet(!new), Label, InterfaceM, Interface>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux)
    : Spec.T<imap<Tag, Net.State<Node, Message>>, imap<Tag, Label>, (Tag, Net.Task<Message>)>
  {
    var spec := ASpec0(delay, sign, coupling, lblr, lblrm);
    spec.(
      init := AInit(delay, coupling, lblrm.interface, zero, auxf, spec.init), 
      invar := AInvar(sign, coupling, lblrm, zero, auxf, spec.next, spec.invar))
  }

  ghost function PickKeyBool<Key>(st: imap<Key, bool>) : Option.T<Key> {
    if !(exists tag :: tag in st && st[tag]) then
      Option.None
    else
      var tag :| tag in st && st[tag];
      Option.Some(tag)
  }

  ghost function {:opaque} Membership<Key(!new), Value>(st: imap<Key, Value>) : imap<Key, bool> {
    imap key :: key in st
  }

  ghost function PickKey<Key(!new), Value>(st: imap<Key, Value>) : (key: Option.T<Key>)
    ensures (exists tag :: tag in st) ==> key.Some? && key.v in st
    ensures !(exists tag :: tag in st) ==> key.None?
  {
    reveal Membership();
    assert (exists tag :: tag in st) ==> (exists tag' :: tag' in Membership(st) && Membership(st)[tag']) by {
      if (exists tag :: tag in st) {
        var tag :| tag in st;
        assert tag in Membership(st);
        assert Membership(st)[tag];
      }
    }

    PickKeyBool(Membership(st))
  }

  ghost function {:opaque} PendingMembership<Tag(!new), Node, Message>(st: imap<Tag, Net.State<Node, Message>>) : imap<Tag, bool> {
    imap tag | tag in st :: st[tag].sched.pendingm != {}
  }

  ghost function {:opaque} DoneMembership<Tag(!new), Node, Message>(st: imap<Tag, Net.State<Node, Message>>) : imap<Tag, bool> {
    imap tag | tag in st :: st[tag].sched.donem != {}
  }

  ghost function {:opaque} MergeMessages<Tag, Message>(msgs: set<(Tag, set<Net.MessageEvent<Message>>)>) : set<Net.MessageEvent<(Tag, Message)>> {
    set mevts, mevt | mevts in msgs && mevt in mevts.1 :: 
      Net.MessageEvent(created := mevt.created, dest := mevt.dest, src := mevt.src, msg := (mevts.0, mevt.msg))
  }

  ghost function {:opaque} PendingMessages<Tag, Node, Message>(tags: set<Tag>, st: imap<Tag, Net.State<Node, Message>>) : set<(Tag, set<Net.MessageEvent<Message>>)> {
    set tag | tag in tags && tag in st :: (tag, st[tag].sched.pendingm)
  }

  ghost function {:opaque} DoneMessages<Tag, Node, Message>(tags: set<Tag>, st: imap<Tag, Net.State<Node, Message>>) : set<(Tag, set<Net.MessageEvent<Message>>)> {
    set tag | tag in tags && tag in st :: (tag, st[tag].sched.donem)
  }

  ghost function MergeMessagesPending<Tag(!new), Node, Message>(st: imap<Tag, Net.State<Node, Message>>) : set<Net.MessageEvent<(Tag, Message)>> {
    var tags := InfiniteMap.FiniteKeys(PendingMembership(st));
    MergeMessages(PendingMessages(tags, st))
  }

  ghost function MergeMessagesDone<Tag(!new), Node, Message>(st: imap<Tag, Net.State<Node, Message>>) : set<Net.MessageEvent<(Tag, Message)>> {
    var tags := InfiniteMap.FiniteKeys(DoneMembership(st));
    MergeMessages(DoneMessages(tags, st))
  }

  ghost function StateInvertSched<Tag(!new), Node, Message>(st: imap<Tag, Net.State<Node, Message>>) : Net.Schedule<(Tag, Message)> {
    var keyok := (exists tag :: tag in st);
    if !keyok then
      Net.Schedule(
        delay := 0,
        time := 0,
        stable := false,
        pendingm := {},
        pendingt := {},
        donem := {},
        donet := {})
    else
      var key0 := PickKey(st).v;
      var sched0 := st[key0].sched;
      Net.Schedule(
        delay := sched0.delay,
        time := sched0.time,
        stable := sched0.stable,
        pendingm := MergeMessagesPending(st),
        pendingt := sched0.pendingt,
        donem := MergeMessagesDone(st),
        donet := sched0.donet)
  }

  ghost function {:opaque} StateInvertNodeFor<Tag, Node, Message>(st: imap<Tag, Net.State<Node, Message>>, i: nat) : Virtual.Map<Tag, Node> {
    imap tag | tag in st && i < |st[tag].nodes| && st[tag].nodes[i].Some? :: st[tag].nodes[i].v
  }

  ghost function {:opaque} StateInvertNodes<Tag(!new), Node, Message>(st: imap<Tag, Net.State<Node, Message>>) : seq<Option.T<Virtual.Map<Tag, Node>>> {
    var keyok := (exists tag :: tag in st);
    if !keyok then
      []
    else
      var key0 := PickKey(st).v;
      var nodes0 := st[key0].nodes;
      seq(|nodes0|, (i: nat) requires i < |nodes0| =>
        if nodes0[i].None? then
          Option.None
        else
          Option.Some(StateInvertNodeFor(st, i)))
  }

  ghost function StateInvert<Tag(!new), Node, Message>(st: imap<Tag, Net.State<Node, Message>>) : Net.State<Virtual.Map<Tag, Node>, (Tag, Message)> {
    Net.State(StateInvertSched(st), StateInvertNodes(st))
  }

  ghost function ExpandTransition<Tag, Message, Argument, ArgumentM, InterfaceM, Nondet>(
    dispatch: Physical.Dispatch<Tag, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    iface: Option.T<InterfaceM>,
    sign: Net.Signer<(Tag, Message), Nondet>,
    tag: Tag,
    trans: Net.Transition<(Tag, Message), ArgumentM, Nondet>)
    : Net.Transition<Message, Argument, Nondet>
  {
    if trans.Global? then
      if trans.g.Stabilize? then
        Net.Global(Net.Stabilize)
      else
        assert trans.g.Tick?;
        Net.Global(Net.Tick)
    else
      assert trans.Local?;
      if trans.l.Noop? then
        Net.Local(trans.dest, Net.Noop)
      else if trans.l.Fault? then
        if trans.l.tx.msg.0 == tag then
          Net.Local(trans.dest, Net.Fault(API.Transmit(trans.l.tx.dest, trans.l.tx.msg.1)))
        else
          Net.Local(trans.dest, Net.Noop)
      else
        var recv := Net.AsReceive(sign, trans.l);
        var xrecv := dispatch(recv, iface);
        if recv.Timeout? then
          Net.Local(trans.dest, Net.Timeout(recv.time))
        else if recv.Call? then
          if tag in xrecv then
            Net.Local(trans.dest, Net.Call(xrecv[tag]))
          else 
            Net.Local(trans.dest, Net.Noop)
        else
          assert recv.Message?;
          if trans.l.msg.0 == tag then
            var ltrans := Net.Message(created := trans.l.created, src := trans.l.src, msg := trans.l.msg.1, presig := trans.l.presig);
            Net.Local(trans.dest, ltrans)
          else if tag in xrecv then
            Net.Local(trans.dest, Net.Call(xrecv[tag]))
          else
            Net.Local(trans.dest, Net.Noop)
  }

  ghost predicate {:opaque} LabelerConsistency<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM, Argument, Nondet(!new), Label(!new), InterfaceM, Interface>(
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux)
  {
    forall st, trans, tag :: LabelerConsistencyFor(sign, coupling, lblr, lblrm, zero, auxf, st, trans, tag)
  }

  ghost predicate LabelerConsistencyFor<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM, Argument, Nondet(!new), Label(!new), InterfaceM, Interface>(
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    st: AState<Tag, Node, Message>,
    trans: imap<Tag, Label>,
    tag: Tag)
  {
    // var stx := imap tag :: Net.State(sched := FilterSched(StateInvert(st).sched, tag), nodes := Virtual.SplitNodes(tag, StateInvert(st).nodes)); // Virtual.SplitNodes(tag, Extension.ZeroExtend(zero, st.nodes)));
    && tag in st
    && tag in trans 
    && (lblrm.decor.relabel(StateInvert(st), lblrm.decor.base(trans)) == trans)
    && (StateInterpVirtual(StateInvert(st)) == st)
    && Extension.ZeroExtendTruncateInversion(zero, auxf, StateInvert(st).nodes)
    // && (stx == st)
    // && (InterpretState(coupling.joint.zero)(StateInvert(st)) == st)
    ==>
    // var xtrans := lblr.decor.base(trans[tag]);
    // var ytrans := lblrm.decor.base(trans);

    // && (lblrm.decor.relabel(StateInvert(st), lblrm.decor.base(trans))[tag] == lblr.decor.relabel(st[tag], ExpandTransition(coupling.joint.dispatch, lblrm.localize(trans), sign, tag, lblrm.decor.base(trans))))

    var ytrans := lblrm.decor.base(trans);
    var meta := if ytrans.Local? && Net.Receivable(ytrans.l) && Net.Honest(StateInvert(st), ytrans.dest) then lblrm.interface(StateInvert(st).nodes[ytrans.dest].v, Net.AsReceive(sign, ytrans.l)) else Option.None;

    && (lblrm.decor.relabel(StateInvert(st), ytrans)[tag] == lblr(tag).decor.relabel(st[tag], ExpandTransition(coupling.joint.dispatch, meta, sign, tag, ytrans)))

  }

  ghost predicate BaseLabelerCompleteFor<Tag(!new), Node(!new), Message(!new), ArgumentM, Nondet(!new), Label(!new), InterfaceM>(
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    tag: Tag,
    st: AState<Tag, Node, Message>,
    trans: imap<Tag, Label>)
  {
    tag in st ==> tag in lblrm.decor.relabel(StateInvert(st), lblrm.decor.base(trans))
  }

  ghost predicate {:opaque} BaseLabelerComplete<Tag(!new), Node(!new), Message(!new), ArgumentM, Nondet(!new), Label(!new), InterfaceM>(
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>)
  {
    forall tag, st, trans :: BaseLabelerCompleteFor(lblrm, tag, st, trans)
  }

  ghost predicate {:opaque} DecorInverseTags<Tag(!new), Node(!new), Message(!new), Argument(!new), Nondet(!new), Label(!new), Interface>(
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>)
  {
    forall tag :: Decor.Inverse(lblr(tag).decor)
  }

  ghost predicate StatelessSoundnessConditions<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM(!new), Argument(!new), Nondet(!new), Label(!new), InterfaceM(!new), Interface>(
    sign: Net.Signer<(Tag, Message), Nondet>,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    lblrm: NetD.Labeler<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>)
  {
    var vlblrm := VirtualizeLabeler(impl.joint.zero, auxf, lblrm);
    && Physical.ValidChoice(impl.joint.choice)
    // && Decor.Inverse(lblr.decor)
    && DecorInverseTags(lblr)
    && Decor.Inverse(vlblrm.decor)
    && LabelerConsistency(sign, Extension.VirtualizeProgram(impl, auxf), lblr, vlblrm, impl.joint.zero, auxf)
    && BaseLabelerComplete(vlblrm)
  }

  ghost predicate {:opaque} VirtualSoundnessConditionsNodes<Tag(!new), Node(!new), Aux(!new), Message(!new), Argument(!new), ArgumentM(!new), Nondet(!new), InterfaceM(!new)>(
    auxf: Virtual.Map<Tag, Node> -> Aux,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    interface: Physical.Interface<Tag, Node, Aux, Message, ArgumentM, Nondet, InterfaceM>,
    st: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)>)
  {
    var zero := impl.joint.zero;
    forall i: nat | i < |st.nodes| && st.nodes[i].Some? ::
      var node := st.nodes[i].v;
      && Extension.AuxInversionFor(zero, auxf, node)
      && Extension.FiniteTransmitsOnTimeoutFor(impl, node)
      && Extension.VirtualTimeoutUpdateFor(impl, node)
      && Extension.UnaffectedUpdatesFor(impl, interface, node)
  }
  
  ghost predicate JointAuthInvar<Tag(!new), Node, Aux, Message(!new), ArgumentM, Argument, InterfaceM, Nondet(!new)>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    interface: Physical.Interface<Tag, Node, Aux, Message, ArgumentM, Nondet, InterfaceM>,
    st: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)>,
    trans: Net.Transition<(Tag, Message), ArgumentM, Nondet>)
  {
    && trans.Local?
    && trans.dest < |st.nodes|
    && Net.Receivable(trans.l)
    ==>
    var prog := Physical.Program(impl, interface);
    var res := Net.NextRun(sign, prog.auth, prog.run, st, trans);
    forall i: nat | i < |res.1| :: Net.ValidAuth(sign, impl.joint.auth, st.sched.pendingm, res.1[i])
  }
    
  ghost predicate {:opaque} VirtualSoundnessConditionsStrength<Tag(!new), Node(!new), Aux(!new), Message(!new), Argument(!new), ArgumentM(!new), Nondet(!new), InterfaceM(!new)>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    interface: Physical.Interface<Tag, Node, Aux, Message, ArgumentM, Nondet, InterfaceM>,
    invar: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)> -> bool)
  {
    var cspec := Extension.CSpec(delay, sign, impl, interface);
    && (forall st | invar(st) :: VirtualSoundnessConditionsNodes(auxf, impl, interface, st))
    && (forall st, trans | cspec.invar(st, trans) && invar(st) :: JointAuthInvar(delay, sign, impl, interface, st, trans))
  }

  ghost predicate {:opaque} VirtualSoundnessConditionsInvar<Tag(!new), Node(!new), Aux(!new), Message(!new), Argument(!new), ArgumentM(!new), Nondet(!new), InterfaceM(!new)>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    interface: Physical.Interface<Tag, Node, Aux, Message, ArgumentM, Nondet, InterfaceM>,
    invar: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)> -> bool)
  {
    var cspec := Extension.CSpec(delay, sign, impl, interface);
    && (forall st | cspec.init(st) :: invar(st))
    && (forall st, trans | cspec.invar(st, trans) && invar(st) :: invar(cspec.next(st, trans)))
  }

  ghost predicate {:opaque} VirtualSoundnessConditionsInit<Tag(!new), Node(!new), Aux(!new), Message(!new), Argument(!new), ArgumentM(!new), Nondet(!new), InterfaceM(!new)>(
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>)
  {
    var zero := impl.joint.zero;
    var init := impl.joint.init;
    var initl := impl.local.init;
    forall nodes | Physical.Init(zero, init, initl)(nodes) ::
      && Extension.NoTagsZeroAt(zero, nodes)
      && Extension.ZeroInitValid(zero, initl, nodes)
  }

  ghost predicate VirtualSoundnessConditions<Tag(!new), Node(!new), Aux(!new), Message(!new), Argument(!new), ArgumentM(!new), Nondet(!new), InterfaceM(!new)>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    interface: Physical.Interface<Tag, Node, Aux, Message, ArgumentM, Nondet, InterfaceM>,
    invar: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)> -> bool)
  {
    && VirtualSoundnessConditionsInvar(delay, sign, impl, interface, invar)
    && VirtualSoundnessConditionsInit(impl)
    && VirtualSoundnessConditionsStrength(delay, sign, auxf, impl, interface, invar)
  }

  ghost function VirtualizeRelabel<Tag(!new), Node, Aux, Message(!new), Argument, Label, Nondet(!new)>(
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    relabel: (Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)>, Net.Transition<(Tag, Message), Argument, Nondet>) -> imap<Tag, Label>)
    : (Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>, Net.Transition<(Tag, Message), Argument, Nondet>) -> imap<Tag, Label>
  {
    (st: Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>, trans: Net.Transition<(Tag, Message), Argument, Nondet>) =>
      var pst := Net.State(sched := st.sched, nodes := Extension.ZeroTruncate(zero, auxf, st.nodes));
      relabel(pst, trans)
  }

  ghost function VirtualizeLabeler<Tag(!new), Node, Aux, Message(!new), ArgumentM, Label, InterfaceM, Nondet(!new)>(
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    lblrm: NetD.Labeler<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>)
    : NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>
  {
    NetD.Labeler(
      decor := Decor.Refinement(
        relabel := VirtualizeRelabel(zero, auxf, lblrm.decor.relabel),
        base := lblrm.decor.base),
      interface := Extension.VirtualizeInterface(zero, auxf, lblrm.interface),
      localize := lblrm.localize)
  }

  ghost predicate SoundnessConditions<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM(!new), Argument(!new), Nondet(!new), Label(!new), InterfaceM(!new), Interface>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    lblrm: NetD.Labeler<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    invar: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)> -> bool)
  {
    && StatelessSoundnessConditions(sign, impl, auxf, lblr, lblrm)
    && VirtualSoundnessConditions(delay, sign, auxf, impl, lblrm.interface, invar)
  }

  ghost function {:opaque} FilterMessages<Tag, Message>(evts: set<Net.MessageEvent<(Tag, Message)>>, tag: Tag) : set<Net.MessageEvent<Message>> {
    set evt | evt in evts && evt.msg.0 == tag ::
      Net.MessageEvent(
        created := evt.created,
        dest := evt.dest,
        src := evt.src,
        msg := evt.msg.1)
  }

  ghost function FilterSched<Tag, Message>(sched: Net.Schedule<(Tag, Message)>, tag: Tag) : Net.Schedule<Message> {
    Net.Schedule(
      delay := sched.delay,
      time := sched.time,
      stable := sched.stable,
      pendingm := FilterMessages(sched.pendingm, tag),
      pendingt := sched.pendingt,
      donem := FilterMessages(sched.donem, tag),
      donet := sched.donet)
  }

  // ghost function {:opaque} InterpretStateAtVirtual<Tag(!new), Node(!new), Message(!new)>(
  //   // zero: Physical.Zero<Tag, Node, Aux>,
  //   // sched: Net.Schedule<(Tag, Message)>,
  //   // nodes: seq<Option.T<Virtual.Map<Tag, Node>>>)
  //   st: Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>)
  //   : imap<Tag, Net.State<Node, Message>>
  // {
  //   imap tag :: Net.State(sched := FilterSched(st.sched, tag), nodes := Virtual.SplitNodes(tag, st.nodes))
  // }

  ghost function StateInterpVirtualFor<Tag, Node, Message>(st: Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>, tag: Tag) : Net.State<Node, Message> {
    Net.State(FilterSched(st.sched, tag), Virtual.SplitNodes(tag, st.nodes))
  }

  ghost function {:opaque} StateInterpVirtual<Tag(!new), Node, Message>(st: Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>) : imap<Tag, Net.State<Node, Message>> {
    imap tag :: StateInterpVirtualFor(st, tag)
  }

  ghost function InterpretStateAt<Tag(!new), Node(!new), Aux(!new), Message(!new)>(
    zero: Physical.Zero<Tag, Node, Aux>,
    st: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)>)
    : imap<Tag, Net.State<Node, Message>>
  {
    var vnodes := Extension.ZeroExtend(zero, st.nodes);
    StateInterpVirtual(Net.State(st.sched, vnodes))
    // InterpretStateAtVirtual(zero, st.sched, vnodes)
  }

  ghost function InterpretState<Tag(!new), Node(!new), Aux(!new), Message(!new)>(
    zero: Physical.Zero<Tag, Node, Aux>)
    : Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)> -> imap<Tag, Net.State<Node, Message>>
  {
    (st: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)>) =>
      InterpretStateAt(zero, st)
  }

  ghost predicate VSpecJointAuthInvar<Tag(!new), Node, Message(!new), ArgumentM, Argument, Label, InterfaceM, Nondet(!new)>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    st: Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>,
    trans: imap<Tag, Label>)
  {
    var prog := Virtual.Program(coupling, lblrm.interface);
    && lblrm.decor.base(trans).Local?
    && lblrm.decor.base(trans).dest < |st.nodes|
    && Net.Receivable(lblrm.decor.base(trans).l)
    ==>
    var res := Net.NextRun(sign, prog.auth, prog.run, st, lblrm.decor.base(trans));
    forall i: nat | i < |res.1| :: Net.ValidAuth(sign, coupling.joint.auth, st.sched.pendingm, res.1[i])
  }

  ghost predicate VSpecAllInvarsFor<Tag(!new), Node, Message(!new), ArgumentM, Argument, Label, InterfaceM, Nondet(!new)>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,

    base: (Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>, imap<Tag, Label>) -> bool,
    st: Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>,
    trans: imap<Tag, Label>)
  {
    && base(st, trans)
    && VSpecJointAuthInvar(delay, sign, coupling, lblrm, st, trans)
  }

  ghost function VSpecAllInit<Tag(!new), Node, Aux, Message(!new)>(
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,

    base: Net.State<Virtual.Map<Tag, Node>, (Tag, Message)> -> bool)
    : Net.State<Virtual.Map<Tag, Node>, (Tag, Message)> -> bool
  {
    (st: Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>) =>
      && Extension.ZeroExtendTruncateInversion(zero, auxf, st.nodes)
      && base(st)
  }

  ghost function VSpecAllInvars<Tag(!new), Node, Aux, Message(!new), ArgumentM, Argument, Label, InterfaceM, Nondet(!new)>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,

    base: (Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>, imap<Tag, Label>) -> bool)
    : (Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>, imap<Tag, Label>) -> bool
  {
    var net := NetS.New(delay, sign, Virtual.Program(coupling, lblrm.interface));
    var spec := NetD.Spec(sign, net, lblrm);
    (st: Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>, trans: imap<Tag, Label>) =>
      && VSpecAllInvarsFor(delay, sign, coupling, lblrm, base, st, trans)
      && Extension.FiniteTimeoutReceives(coupling.local.run)(st)
      && Extension.ZeroExtendTruncateInversion(zero, auxf, st.nodes)
      && Extension.ZeroExtendTruncateInversion(zero, auxf, spec.next(st, trans).nodes)
  }

  ghost function VSpec<Tag(!new), Node, Aux, Message(!new), ArgumentM, Argument, Label, InterfaceM, Nondet(!new)>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux)
    : NetD.SpecT<imap<Tag, Label>, Virtual.Map<Tag, Node>, (Tag, Message)>
  {
    var net := NetS.New(delay, sign, Virtual.Program(coupling, lblrm.interface));
    var spec := NetD.Spec(sign, net, lblrm);
    spec.(init := VSpecAllInit(zero, auxf, spec.init), invar := VSpecAllInvars(delay, sign, coupling, lblrm, zero, auxf, spec.invar))
  }

  type CState<!Tag, Node, Aux, Message(==)> = Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)>
  type AState<!Tag, Node, Message> = imap<Tag, Net.State<Node, Message>>

  type Refinement<!Tag, !Node, !Aux, !Message, !Label, !Carrier> = Inductive.Refinement<
    // Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)>,
    CState<Tag, Node, Aux, Message>,
    imap<Tag, Label>,
    Net.Task<(Tag, Message)>,
    Carrier,
    // imap<Tag, Net.State<Node, Message>>,
    AState<Tag, Node, Message>,
    imap<Tag, Label>,
    (Tag, Net.Task<Message>),
    Carrier>

  ghost predicate Refines<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM(!new), Argument(!new), Nondet(!new), Label(!new), InterfaceM(!new), Interface, Carrier(!new)>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    lblrm: NetD.Labeler<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    invar: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)> -> bool,
    id: Carrier -> Carrier)
  {
    var cspec := CSpec(delay, sign, impl, lblrm);
    var aspec := ASpec(delay, sign, Extension.VirtualizeProgram(impl, auxf), lblr, VirtualizeLabeler(impl.joint.zero, auxf, lblrm), impl.joint.zero, auxf);

    SoundnessConditions(delay, sign, impl, auxf, lblr, lblrm, invar)
    ==>
    exists ref: Refinement<Tag, Node, Aux, Message, Label, Carrier> :: 
      && Inductive.Refines(ref, cspec, aspec)
      && (ref.interp.st == InterpretState(impl.joint.zero))
      && (ref.interp.trans == Fn.Identity)
  }

  type VRefinement<!Tag, !Node, !Aux, !Message(==), !Label, !Carrier> = Inductive.Refinement<
    Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)>,
    imap<Tag, Label>,
    Net.Task<(Tag, Message)>,
    Carrier,
    Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>,
    imap<Tag, Label>,
    Net.Task<(Tag, Message)>,
    Carrier>

  ghost predicate VRefines<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM(!new), Argument(!new), Nondet(!new), Label(!new), InterfaceM(!new), Interface, Carrier(!new)>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    lblrm: NetD.Labeler<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    invar: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)> -> bool,
    id: Carrier -> Carrier)
  {
    var cspec := CSpec(delay, sign, impl, lblrm);
    var vspec := VSpec(delay, sign, Extension.VirtualizeProgram(impl, auxf), VirtualizeLabeler(impl.joint.zero, auxf, lblrm), impl.joint.zero, auxf);

    SoundnessConditions(delay, sign, impl, auxf, lblr, lblrm, invar)
    ==>
    exists ref: VRefinement<Tag, Node, Aux, Message, Label, Carrier> :: 
      && Inductive.Refines(ref, cspec, vspec)
      && (ref.interp.st == Extension.InterpretState(impl.joint.zero))
      && (ref.interp.trans == Fn.Identity)
  }

  type ARefinement<!Tag, !Node, !Message(==), !Label, !Carrier> = Inductive.Refinement<
    Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>,
    imap<Tag, Label>,
    Net.Task<(Tag, Message)>,
    Carrier,
    AState<Tag, Node, Message>,
    imap<Tag, Label>,
    (Tag, Net.Task<Message>),
    Carrier>

  ghost predicate ARefines<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM(!new), Argument(!new), Nondet(!new), Label(!new), InterfaceM(!new), Interface, Carrier(!new)>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    lblrm: NetD.Labeler<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    invar: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)> -> bool,
    id: Carrier -> Carrier)
  {
    var vspec := VSpec(delay, sign, Extension.VirtualizeProgram(impl, auxf), VirtualizeLabeler(impl.joint.zero, auxf, lblrm), impl.joint.zero, auxf);
    var aspec := ASpec(delay, sign, Extension.VirtualizeProgram(impl, auxf), lblr, VirtualizeLabeler(impl.joint.zero, auxf, lblrm), impl.joint.zero, auxf);

    SoundnessConditions(delay, sign, impl, auxf, lblr, lblrm, invar)
    ==>
    exists ref: ARefinement<Tag, Node, Message, Label, Carrier> :: 
      && Inductive.Refines(ref, vspec, aspec)
      && (ref.interp.st == StateInterpVirtual)
      && (ref.interp.trans == Fn.Identity)
  }

  lemma AuthReduction<Tag(!new), Node(!new), Aux(!new), Message(!new), Argument(!new), ArgumentM(!new), Nondet(!new), InterfaceM(!new)>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    interface: Physical.Interface<Tag, Node, Aux, Message, ArgumentM, Nondet, InterfaceM>,
    invar: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)> -> bool,
    extinvar: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)> -> bool)

    requires
      var cspec := Extension.CSpec(delay, sign, impl, interface);
      (forall st, trans | cspec.invar(st, trans) && invar(st) :: JointAuthInvar(delay, sign, impl, interface, st, trans))

    requires forall st | invar(st) :: extinvar(st)
    requires Extension.SoundnessConditions(delay, sign, auxf, impl, interface, extinvar)
    requires VirtualSoundnessConditionsInvar(delay, sign, impl, interface, invar)
    ensures VirtualSoundnessConditions(delay, sign, auxf, impl, interface, invar)
  {
    reveal VirtualSoundnessConditionsNodes();
    reveal VirtualSoundnessConditionsStrength();
    reveal VirtualSoundnessConditionsInvar();
    reveal VirtualSoundnessConditionsInit();
    reveal Extension.SoundnessConditionsStrength();
    reveal Extension.SoundnessConditionsNodes();
    reveal Extension.SoundnessConditionsInvar();
    reveal Extension.SoundnessConditionsInit();

    var cspec := Extension.CSpec(delay, sign, impl, interface);
    assert (forall st | invar(st) :: VirtualSoundnessConditionsNodes(auxf, impl, interface, st));
    assert (forall st, trans | cspec.invar(st, trans) && invar(st) :: JointAuthInvar(delay, sign, impl, interface, st, trans));
  }
}

module NetmapDecorator {
  import opened NetmapSpec

  ghost predicate {:opaque} FiniteEmbedding<K(!new), V>(im: imap<K, V>, m: map<K, V>) {
    && (forall tag :: tag in im <==> tag in m)
    && (forall tag | tag in im :: (im[tag] == m[tag]))
  }

  ghost function AnyFiniteEmbedding<K(!new), V(!new)>(im: imap<K, V>) : map<K, V> {
    if exists m :: FiniteEmbedding(im, m) then
      var m :| FiniteEmbedding(im, m);
      m
    else
      map[]
  }

  lemma FiniteEmbeddingUnique<K(!new), V>(im: imap<K, V>, m: map<K, V>, m': map<K, V>)
    requires FiniteEmbedding(im, m)
    requires FiniteEmbedding(im, m')
    ensures m == m'
  {
    reveal FiniteEmbedding();
  }

  lemma PhysicalLabelerSoundnessHelper<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM(!new), Argument(!new), Nondet(!new), Label, InterfaceM, Interface>(
    sign: Net.Signer<(Tag, Message), Nondet>,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    compress: map<Tag, Argument> -> Option.T<ArgumentM>,
    interface: (Physical.DefaultMap<Tag, Node, Aux>, API.Receive<(Tag, Message), ArgumentM, Nondet>) -> Option.T<InterfaceM>,
    localize: imap<Tag, Label> -> Option.T<InterfaceM>,
    st: CState<Tag, Node, Aux, Message>,
    trans0: Net.Transition<(Tag, Message), ArgumentM, Nondet>,
    tag: Tag,
    tag0: Tag)

    requires Decor.Inverse(lblr(tag).decor)

    ensures tag in InterpretState(impl.joint.zero)(st)
    ensures tag in Labeler(sign, impl, lblr, compress, interface, localize, tag0).decor.relabel(st, trans0)
    ensures
      var meta := if trans0.Local? && Net.Receivable(trans0.l) && Net.Honest(st, trans0.dest) then interface(st.nodes[trans0.dest].v, Net.AsReceive(sign, trans0.l)) else Option.None;
      Labeler(sign, impl, lblr, compress, interface, localize, tag0).decor.relabel(st, trans0)[tag] == lblr(tag).decor.relabel(InterpretState(impl.joint.zero)(st)[tag], ExpandTransition(dispatch := impl.joint.dispatch, iface := meta, sign := sign, tag := tag, trans := trans0))
    ensures 
      var meta := if trans0.Local? && Net.Receivable(trans0.l) && Net.Honest(st, trans0.dest) then interface(st.nodes[trans0.dest].v, Net.AsReceive(sign, trans0.l)) else Option.None;
      lblr(tag).decor.base(Labeler(sign, impl, lblr, compress, interface, localize, tag0).decor.relabel(st, trans0)[tag]) == ExpandTransition(dispatch := impl.joint.dispatch, iface := meta, sign := sign, tag := tag, trans := trans0)
  {
    var lblrm := Labeler(sign, impl, lblr, compress, interface, localize, tag0);

    var ast: imap<Tag, Net.State<Node, Message>> := InterpretState(impl.joint.zero)(st);
    var trans: imap<Tag, Label> := lblrm.decor.relabel(st, trans0);

    var meta := if trans0.Local? && Net.Receivable(trans0.l) && Net.Honest(st, trans0.dest) then interface(st.nodes[trans0.dest].v, Net.AsReceive(sign, trans0.l)) else Option.None;

    assert tag in ast by {
      reveal StateInterpVirtual();
    }
    var itrans := ExpandTransition(dispatch := impl.joint.dispatch, iface := meta, sign := sign, tag := tag, trans := trans0);
    assert tag in trans && trans[tag] == lblr(tag).decor.relabel(ast[tag], itrans) by {
      reveal StateInterpVirtual();
      reveal Relabel();
    }
    var vtrans := lblr(tag).decor.base(trans[tag]);
    assert vtrans == itrans by {
      reveal Decor.Inverse();
      assert Decor.Inverts(lblr(tag).decor, ast[tag], itrans);
    }
  }

  ghost predicate CompressInvertsAt<Tag, Message, Argument, Interface, ArgumentM, Nondet>(
    dispatch: (API.Receive<(Tag, Message), ArgumentM, Nondet>, Option.T<Interface>) -> map<Tag, Argument>,
    compress: map<Tag, Argument> -> Option.T<ArgumentM>,
    arg: ArgumentM,
    meta: Option.T<Interface>)
  {
    compress(dispatch(API.Call(arg), meta)) == Option.Some(arg)
  }

  ghost predicate {:opaque} CompressInverts<Tag, Message, Argument, Interface(!new), ArgumentM(!new), Nondet>(
    dispatch: (API.Receive<(Tag, Message), ArgumentM, Nondet>, Option.T<Interface>) -> map<Tag, Argument>,
    compress: map<Tag, Argument> -> Option.T<ArgumentM>)
  {
    forall arg, meta :: CompressInvertsAt(dispatch, compress, arg, meta)
  }

  ghost predicate DispatchNonemptyAt<Tag, Message, Argument, Interface, ArgumentM, Nondet>(
    dispatch: (API.Receive<(Tag, Message), ArgumentM, Nondet>, Option.T<Interface>) -> map<Tag, Argument>,
    arg: ArgumentM,
    meta: Option.T<Interface>)
  {
    dispatch(API.Call(arg), meta) != map[]
  }

  ghost predicate {:opaque} DispatchNonempty<Tag, Message, Argument, Interface(!new), ArgumentM(!new), Nondet>(
    dispatch: (API.Receive<(Tag, Message), ArgumentM, Nondet>, Option.T<Interface>) -> map<Tag, Argument>)
  {
    forall arg, meta :: DispatchNonemptyAt(dispatch, arg, meta)
  }

  lemma PhysicalLabelerSoundnessAtCall<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM(!new), Argument(!new), Nondet(!new), Label(!new), InterfaceM(!new), Interface>(
    sign: Net.Signer<(Tag, Message), Nondet>,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    compress: map<Tag, Argument> -> Option.T<ArgumentM>,
    interface: (Physical.DefaultMap<Tag, Node, Aux>, API.Receive<(Tag, Message), ArgumentM, Nondet>) -> Option.T<InterfaceM>,
    localize: imap<Tag, Label> -> Option.T<InterfaceM>,
    tag0: Tag,
    st: CState<Tag, Node, Aux, Message>,
    trans0: Net.Transition<(Tag, Message), ArgumentM, Nondet>)

    requires CompressInverts(impl.joint.dispatch, compress)
    requires DispatchNonempty(impl.joint.dispatch)
    requires DecorInverseTags(lblr)
    requires trans0.Local?
    requires trans0.l.Call?
    ensures 
      var lblrm := Labeler(sign, impl, lblr, compress, interface, localize, tag0);
      Decor.Inverts(lblrm.decor, st, trans0)
  {
    var lblrm := Labeler(sign, impl, lblr, compress, interface, localize, tag0);

    var ast := InterpretState(impl.joint.zero)(st);
    var trans := lblrm.decor.relabel(st, trans0);

    var meta := if trans0.Local? && Net.Receivable(trans0.l) && Net.Honest(st, trans0.dest) then interface(st.nodes[trans0.dest].v, Net.AsReceive(sign, trans0.l)) else Option.None;
    var itrans := ExpandTransition(dispatch := impl.joint.dispatch, iface := meta, sign := sign, tag := tag0, trans := trans0);
    assert Decor.Inverse(lblr(tag0).decor) by {
      reveal DecorInverseTags();
    }
    PhysicalLabelerSoundnessHelper(sign, impl, lblr, compress, interface, localize, st, trans0, tag0, tag0);

    var vtrans := BaseTags(lblr, trans);
    var args := BaseTagsArgs(vtrans);

    var expand := impl.joint.dispatch(API.Call(trans0.l.arg), meta);
    assert FiniteEmbedding(args, expand) by {
      forall tag
        ensures tag in expand <==> tag in args
        ensures tag in expand ==> (expand[tag] == args[tag])
      {
        assert Decor.Inverse(lblr(tag).decor) by {
          reveal DecorInverseTags();
        }
        PhysicalLabelerSoundnessHelper(sign, impl, lblr, compress, interface, localize, st, trans0, tag, tag0);
        reveal Base();
        reveal BaseTags();
        reveal BaseTagsArgs();
      }
      reveal FiniteEmbedding();
    }
    FiniteEmbeddingUnique(args, AnyFiniteEmbedding(args), expand);
    assert expand == AnyFiniteEmbedding(args);

    var arg := compress(expand);

    forall tag | tag in trans
      ensures 
        var ptrans := lblr(tag).decor.base(trans[tag]);
        ptrans.Local? && (ptrans.l.Noop? || ptrans.l.Call?) && ptrans.dest == trans0.dest
    {
      assert Decor.Inverse(lblr(tag).decor) by {
        reveal DecorInverseTags();
      }
      PhysicalLabelerSoundnessHelper(sign, impl, lblr, compress, interface, localize, st, trans0, tag, tag0);
    }

    assert exists tag :: tag in vtrans && vtrans[tag].Local? && vtrans[tag].l.Call? by {
      assert exists tag :: tag in expand by {
        assert DispatchNonemptyAt(impl.joint.dispatch, trans0.l.arg, meta) by {
          reveal DispatchNonempty();
        }
        assert expand != map[];
      }
      var tagx :| tagx in expand;
      assert Decor.Inverse(lblr(tagx).decor) by {
        reveal DecorInverseTags();
      }
      PhysicalLabelerSoundnessHelper(sign, impl, lblr, compress, interface, localize, st, trans0, tagx, tag0);

      reveal Base();
      reveal BaseTags();

      assert tagx in vtrans && vtrans[tagx].Local? && vtrans[tagx].l.Call?;
    }
    assert exists tag :: tag in vtrans && vtrans[tag].Local? && vtrans[tag].l.Call?;

    assert CompressInvertsAt(impl.joint.dispatch, compress, trans0.l.arg, meta) by {
      reveal CompressInverts();
    }
    assert arg.Some? && arg.v == trans0.l.arg;

    reveal Base();
    reveal BaseTags();
    assert lblrm.decor.base(trans) == trans0;
  }

  lemma PhysicalLabelerSoundnessAt<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM(!new), Argument(!new), Nondet(!new), Label(!new), InterfaceM(!new), Interface>(
    sign: Net.Signer<(Tag, Message), Nondet>,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    compress: map<Tag, Argument> -> Option.T<ArgumentM>,
    interface: (Physical.DefaultMap<Tag, Node, Aux>, API.Receive<(Tag, Message), ArgumentM, Nondet>) -> Option.T<InterfaceM>,
    localize: imap<Tag, Label> -> Option.T<InterfaceM>,
    tag0: Tag,
    st: CState<Tag, Node, Aux, Message>,
    trans0: Net.Transition<(Tag, Message), ArgumentM, Nondet>)

    requires CompressInverts(impl.joint.dispatch, compress)
    requires DispatchNonempty(impl.joint.dispatch)
    requires DecorInverseTags(lblr)
    ensures 
      var lblrm := Labeler(sign, impl, lblr, compress, interface, localize, tag0);
      Decor.Inverts(lblrm.decor, st, trans0)
  {
    var lblrm := Labeler(sign, impl, lblr, compress, interface, localize, tag0);

    var ast := InterpretState(impl.joint.zero)(st);
    var trans := lblrm.decor.relabel(st, trans0);

    var meta := if trans0.Local? && Net.Receivable(trans0.l) && Net.Honest(st, trans0.dest) then interface(st.nodes[trans0.dest].v, Net.AsReceive(sign, trans0.l)) else Option.None;
    var itrans := ExpandTransition(dispatch := impl.joint.dispatch, iface := meta, sign := sign, tag := tag0, trans := trans0);
    assert Decor.Inverse(lblr(tag0).decor) by {
      reveal DecorInverseTags();
    }
    PhysicalLabelerSoundnessHelper(sign, impl, lblr, compress, interface, localize, st, trans0, tag0, tag0);

    if trans0.Global? {
      assert lblrm.decor.base(trans) == trans0 by {
        reveal BaseTags();
        reveal Base();
      }
    } else {
      if trans0.l.Timeout? {
        assert lblrm.decor.base(trans) == trans0 by {
          reveal BaseTags();
          reveal Base();
        }
      } else if trans0.l.Noop? {
        assert itrans.Local?;
        assert itrans.l.Noop?;
        forall tag | tag in trans
          ensures lblr(tag).decor.base(trans[tag]).Local? && lblr(tag).decor.base(trans[tag]).l.Noop? && lblr(tag).decor.base(trans[tag]).dest == trans0.dest
          {
            assert Decor.Inverse(lblr(tag).decor) by {
              reveal DecorInverseTags();
            }
            PhysicalLabelerSoundnessHelper(sign, impl, lblr, compress, interface, localize, st, trans0, tag, tag0);
          }
          assert lblrm.decor.base(trans) == trans0 by {
            reveal BaseTags();
            reveal Base();
          }
      } else if trans0.l.Message? {
        var itrans := ExpandTransition(dispatch := impl.joint.dispatch, iface := meta, sign := sign, tag := trans0.l.msg.0, trans := trans0);

        assert Decor.Inverse(lblr(trans0.l.msg.0).decor) by {
          reveal DecorInverseTags();
        }
        PhysicalLabelerSoundnessHelper(sign, impl, lblr, compress, interface, localize, st, trans0, trans0.l.msg.0, tag0);

        forall tag | tag in trans
          ensures 
          var ptrans := lblr(tag).decor.base(trans[tag]);
          (ptrans.Local? && ptrans.l.Message?) ==> (tag == trans0.l.msg.0)
            ensures
            var ptrans := lblr(tag).decor.base(trans[tag]);
            (ptrans.Local? && (ptrans.l.Message? || ptrans.l.Call? || ptrans.l.Noop?))
          {
            assert Decor.Inverse(lblr(tag).decor) by {
              reveal DecorInverseTags();
            }
            PhysicalLabelerSoundnessHelper(sign, impl, lblr, compress, interface, localize, st, trans0, tag, tag0);
          }

          reveal Base();
          reveal BaseTags();

          var vtrans := BaseTags(lblr, trans);
          assert trans0.l.msg.0 in vtrans;
          assert vtrans[trans0.l.msg.0].Local?;
          assert vtrans[trans0.l.msg.0].l.Message?;

          assert lblrm.decor.base(trans) == trans0 by {
            reveal Base();
          }
      } else if trans0.l.Fault? {
        var itrans := ExpandTransition(dispatch := impl.joint.dispatch, iface := meta, sign := sign, tag := trans0.l.tx.msg.0, trans := trans0);
        assert Decor.Inverse(lblr(trans0.l.tx.msg.0).decor) by {
          reveal DecorInverseTags();
        }
        PhysicalLabelerSoundnessHelper(sign, impl, lblr, compress, interface, localize, st, trans0, trans0.l.tx.msg.0, tag0);

        forall tag | tag in trans
          ensures 
            var ptrans := lblr(tag).decor.base(trans[tag]);
            (ptrans.Local? && ptrans.l.Fault?) ==> (tag == trans0.l.tx.msg.0)
          ensures
            var ptrans := lblr(tag).decor.base(trans[tag]);
            (ptrans.Local? && (ptrans.l.Fault? || ptrans.l.Noop?))
        {
          assert Decor.Inverse(lblr(tag).decor) by {
            reveal DecorInverseTags();
          }
          PhysicalLabelerSoundnessHelper(sign, impl, lblr, compress, interface, localize, st, trans0, tag, tag0);
        }

        var vtrans := BaseTags(lblr, trans);
        reveal BaseTags();
        assert trans0.l.tx.msg.0 in vtrans;
        assert vtrans[trans0.l.tx.msg.0].Local?;
        assert vtrans[trans0.l.tx.msg.0].l.Fault?;

        assert lblrm.decor.base(trans) == trans0 by {
          reveal Base();
        }
      } else if trans0.l.Call? {
        PhysicalLabelerSoundnessAtCall(sign, impl, lblr, compress, interface, localize, tag0, st, trans0);
      } else {
        assert lblrm.decor.base(trans) == trans0;
      }
    }
  }

  lemma PhysicalLabelerSoundness<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM(!new), Argument(!new), Nondet(!new), Label(!new), InterfaceM(!new), Interface>(
    sign: Net.Signer<(Tag, Message), Nondet>,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    compress: map<Tag, Argument> -> Option.T<ArgumentM>,
    interface: (Physical.DefaultMap<Tag, Node, Aux>, API.Receive<(Tag, Message), ArgumentM, Nondet>) -> Option.T<InterfaceM>,
    localize: imap<Tag, Label> -> Option.T<InterfaceM>,
    tag0: Tag)

    requires CompressInverts(impl.joint.dispatch, compress)
    requires DispatchNonempty(impl.joint.dispatch)
    requires DecorInverseTags(lblr)
    ensures 
      var lblrm := Labeler(sign, impl, lblr, compress, interface, localize, tag0);
      Decor.Inverse(lblrm.decor)
  {
    var lblrm := Labeler(sign, impl, lblr, compress, interface, localize, tag0);
    forall st: CState<Tag, Node, Aux, Message>, trans0: Net.Transition<(Tag, Message), ArgumentM, Nondet>
      ensures Decor.Inverts(lblrm.decor, st, trans0)
    {
      PhysicalLabelerSoundnessAt(sign, impl, lblr, compress, interface, localize, tag0, st, trans0);
    }
    reveal Decor.Inverse();
    assert Decor.Inverse(lblrm.decor);
  }

  lemma LabelerSoundness<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM(!new), Argument(!new), Nondet(!new), Label(!new), InterfaceM(!new), Interface>(
    sign: Net.Signer<(Tag, Message), Nondet>,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    compress: map<Tag, Argument> -> Option.T<ArgumentM>,
    interface: (Physical.DefaultMap<Tag, Node, Aux>, API.Receive<(Tag, Message), ArgumentM, Nondet>) -> Option.T<InterfaceM>,
    localize: imap<Tag, Label> -> Option.T<InterfaceM>,
    tag0: Tag)

    requires CompressInverts(impl.joint.dispatch, compress)
    requires DispatchNonempty(impl.joint.dispatch)
    requires DecorInverseTags(lblr)
    ensures 
      var lblrm := Labeler(sign, impl, lblr, compress, interface, localize, tag0);
      var vlblrm := VirtualizeLabeler(impl.joint.zero, auxf, lblrm);
      && Decor.Inverse(vlblrm.decor)
      && BaseLabelerComplete(vlblrm)
      && LabelerConsistency(sign, Extension.VirtualizeProgram(impl, auxf), lblr, vlblrm, impl.joint.zero, auxf)
  {
    var lblrm := Labeler(sign, impl, lblr, compress, interface, localize, tag0);
    var vlblrm := VirtualizeLabeler(impl.joint.zero, auxf, lblrm);

    PhysicalLabelerSoundness(sign, impl, lblr, compress, interface, localize, tag0);
    assert Decor.Inverse(lblrm.decor);

    assert Decor.Inverse(vlblrm.decor) by {
      reveal Decor.Inverse();
      forall st, trans0
        ensures Decor.Inverts(vlblrm.decor, st, trans0)
      {
        var pst := Net.State(sched := st.sched, nodes := Extension.ZeroTruncate(impl.joint.zero, auxf, st.nodes));
        assert Decor.Inverts(lblrm.decor, pst, trans0);
      }
    }

    assert BaseLabelerComplete(vlblrm) by {
      reveal Relabel();
      reveal BaseLabelerComplete();
      reveal StateInterpVirtual();
    }

    assert LabelerConsistency(sign, Extension.VirtualizeProgram(impl, auxf), lblr, vlblrm, impl.joint.zero, auxf) by {
      reveal LabelerConsistency();
      reveal Relabel();
      var vimpl := Extension.VirtualizeProgram(impl, auxf);
      forall st, trans, tag
        ensures LabelerConsistencyFor(sign, vimpl, lblr, vlblrm, impl.joint.zero, auxf, st, trans, tag)
      {
        var ast := StateInvert(st);
        var pst := Net.State(sched := ast.sched, nodes := Extension.ZeroTruncate(impl.joint.zero, auxf, ast.nodes));

        if tag in st && tag in trans && (vlblrm.decor.relabel(StateInvert(st), vlblrm.decor.base(trans)) == trans) && (StateInterpVirtual(StateInvert(st)) == st) && Extension.ZeroExtendTruncateInversion(impl.joint.zero, auxf, StateInvert(st).nodes) {

          assert pst == Net.State(StateInvertSched(st), Extension.ZeroTruncate(impl.joint.zero, auxf, StateInvertNodes(st)));

          assert InterpretState(impl.joint.zero)(pst) == st;

          var ptrans := vlblrm.decor.base(trans);
          var meta := if ptrans.Local? && Net.Receivable(ptrans.l) && Net.Honest(StateInvert(st), ptrans.dest) then vlblrm.interface(StateInvert(st).nodes[ptrans.dest].v, Net.AsReceive(sign, ptrans.l)) else Option.None;

          if ptrans.Local? {
            assert Net.Honest(StateInvert(st), ptrans.dest) == Net.Honest(pst, ptrans.dest) by {
              reveal Extension.ZeroTruncate();
            }

            if Net.Receivable(ptrans.l) && Net.Honest(pst, ptrans.dest) {
              assert vlblrm.interface(StateInvert(st).nodes[ptrans.dest].v, Net.AsReceive(sign, ptrans.l)) == Extension.VirtualizeInterface(impl.joint.zero, auxf, interface)(StateInvert(st).nodes[ptrans.dest].v, Net.AsReceive(sign, ptrans.l));

              var aux := auxf(StateInvert(st).nodes[ptrans.dest].v);
              var pm := Physical.DefaultMap(Extension.ZeroTruncateNode(impl.joint.zero, aux, StateInvert(st).nodes[ptrans.dest].v), aux);
              assert vlblrm.interface(StateInvert(st).nodes[ptrans.dest].v, Net.AsReceive(sign, ptrans.l)) == interface(pm, Net.AsReceive(sign, ptrans.l));

              assert pm == pst.nodes[ptrans.dest].v by {
                reveal Extension.ZeroTruncate();
              }

              assert vlblrm.interface(StateInvert(st).nodes[ptrans.dest].v, Net.AsReceive(sign, ptrans.l)) == interface(pst.nodes[ptrans.dest].v, Net.AsReceive(sign, ptrans.l));
            }
          }

          var pmeta := if ptrans.Local? && Net.Receivable(ptrans.l) && Net.Honest(pst, ptrans.dest) then interface(pst.nodes[ptrans.dest].v, Net.AsReceive(sign, ptrans.l)) else Option.None;
          assert meta == pmeta;
        }
      }
    }
  }
      
  ghost function Labeler<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM(!new), Argument(!new), Nondet(!new), Label, InterfaceM, Interface>(
    sign: Net.Signer<(Tag, Message), Nondet>,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    compress: map<Tag, Argument> -> Option.T<ArgumentM>,
    interface: (Physical.DefaultMap<Tag, Node, Aux>, API.Receive<(Tag, Message), ArgumentM, Nondet>) -> Option.T<InterfaceM>,
    localize: imap<Tag, Label> -> Option.T<InterfaceM>,
    tag0: Tag)
    : NetD.Labeler<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>
  {
    NetD.Labeler(decor := Decorator(sign, impl, lblr, compress, interface, tag0), interface := interface, localize := localize)
  }
    
  ghost function Decorator<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM(!new), Argument(!new), Nondet(!new), Label, InterfaceM, Interface>(
    sign: Net.Signer<(Tag, Message), Nondet>,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    compress: map<Tag, Argument> -> Option.T<ArgumentM>,
    interface: (Physical.DefaultMap<Tag, Node, Aux>, API.Receive<(Tag, Message), ArgumentM, Nondet>) -> Option.T<InterfaceM>,
    tag0: Tag)
    : Decor.Refinement<CState<Tag, Node, Aux, Message>, Net.Transition<(Tag, Message), ArgumentM, Nondet>, imap<Tag, Label>>
  {
    Decor.Refinement(
      relabel := Relabel(sign, impl, lblr, interface),
      base := Base(sign, lblr, compress, tag0))
  }

  ghost function {:opaque} BaseTags<Node, Tag, Message, Argument, Label, Interface, Nondet>(
    // base: Label -> Net.Transition<Message, Argument, Nondet>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    trans: imap<Tag, Label>)
    : imap<Tag, Net.Transition<Message, Argument, Nondet>> {
    imap tag | tag in trans :: lblr(tag).decor.base(trans[tag])
  }

  ghost function {:opaque} BaseTagsArgs<Tag, Message, Argument, Nondet>(trans: imap<Tag, Net.Transition<Message, Argument, Nondet>>) : imap<Tag, Argument> {
    imap tag | tag in trans && trans[tag].Local? && trans[tag].l.Call? :: trans[tag].l.arg
  }

  ghost function {:opaque} Base<Tag(!new), Node, Message(!new), ArgumentM(!new), Argument(!new), Nondet(!new), Label, Interface>(
    sign: Net.Signer<(Tag, Message), Nondet>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    compress: map<Tag, Argument> -> Option.T<ArgumentM>,
    tag0: Tag)
    : imap<Tag, Label> -> Net.Transition<(Tag, Message), ArgumentM, Nondet>
  {
    (trans: imap<Tag, Label>) => 
      // var vtrans := BaseTags(lblr.decor.base, trans);
      var vtrans := BaseTags(lblr, trans);

      if tag0 in vtrans && vtrans[tag0].Global? && vtrans[tag0].g.Stabilize? then
        Net.Global(Net.Stabilize)
      else if tag0 in vtrans && vtrans[tag0].Global? && vtrans[tag0].g.Tick? then
        Net.Global(Net.Tick)
      else if tag0 in vtrans && vtrans[tag0].Local? && vtrans[tag0].l.Timeout? then
        Net.Local(vtrans[tag0].dest, Net.Timeout(vtrans[tag0].l.time))
      else if exists tag :: tag in vtrans && vtrans[tag].Local? && vtrans[tag].l.Message? then
        var tag :| tag in vtrans && vtrans[tag].Local? && vtrans[tag].l.Message?;
        var ltrans := vtrans[tag].l;
        Net.Local(vtrans[tag].dest, Net.Message(created := ltrans.created, src := ltrans.src, msg := (tag, ltrans.msg), presig := ltrans.presig))
      else if exists tag :: tag in vtrans && vtrans[tag].Local? && vtrans[tag].l.Fault? then
        var tag :| tag in vtrans && vtrans[tag].Local? && vtrans[tag].l.Fault?;
        var ltrans := vtrans[tag].l;
        Net.Local(vtrans[tag].dest, Net.Fault(API.Transmit(dest := ltrans.tx.dest, msg := (tag, ltrans.tx.msg))))
      else if exists tag :: tag in vtrans && vtrans[tag].Local? && vtrans[tag].l.Call? then
        var tag :| tag in vtrans && vtrans[tag].Local? && vtrans[tag].l.Call?;
        var args := BaseTagsArgs(vtrans);
        var arg := compress(AnyFiniteEmbedding(args));
        if arg.Some? then
          Net.Local(vtrans[tag].dest, Net.Call(arg := arg.v))
        else
          // unreachable
          Net.Local(vtrans[tag].dest, Net.Noop)
      else if exists tag :: tag in vtrans && vtrans[tag].Local? && vtrans[tag].l.Noop? then
        var tag :| tag in vtrans && vtrans[tag].Local? && vtrans[tag].l.Noop?;
        Net.Local(vtrans[tag].dest, Net.Noop)
      else
        // unreachable
        Net.Global(Net.Stabilize)
  }

  ghost function RelabelFor<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM(!new), Argument, Nondet(!new), Label, InterfaceM, Interface>(
    sign: Net.Signer<(Tag, Message), Nondet>,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    interface: (Physical.DefaultMap<Tag, Node, Aux>, API.Receive<(Tag, Message), ArgumentM, Nondet>) -> Option.T<InterfaceM>,
    st: CState<Tag, Node, Aux, Message>,
    trans: Net.Transition<(Tag, Message), ArgumentM, Nondet>,
    tst: Net.State<Node, Message>,
    tag: Tag)
    : Label
  {
    var meta := if trans.Local? && Net.Receivable(trans.l) && Net.Honest(st, trans.dest) then interface(st.nodes[trans.dest].v, Net.AsReceive(sign, trans.l)) else Option.None;
    var itrans := ExpandTransition(dispatch := impl.joint.dispatch, iface := meta, sign := sign, tag := tag, trans := trans);
    lblr(tag).decor.relabel(tst, itrans)
  }
    

  ghost function {:opaque} Relabel<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM(!new), Argument, Nondet(!new), Label, InterfaceM, Interface>(
    sign: Net.Signer<(Tag, Message), Nondet>,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    interface: (Physical.DefaultMap<Tag, Node, Aux>, API.Receive<(Tag, Message), ArgumentM, Nondet>) -> Option.T<InterfaceM>)
    : (CState<Tag, Node, Aux, Message>, Net.Transition<(Tag, Message), ArgumentM, Nondet>) -> imap<Tag, Label>
  {
    (st: CState<Tag, Node, Aux, Message>, trans: Net.Transition<(Tag, Message), ArgumentM, Nondet>) =>
      // var meta := if trans.Local? && Net.Receivable(trans.l) && Net.Honest(st, trans.dest) then interface(st.nodes[trans.dest].v, Net.AsReceive(sign, trans.l)) else Option.None;
      var ast: imap<Tag, Net.State<Node, Message>> := InterpretState(impl.joint.zero)(st);
      imap tag | tag in ast :: RelabelFor(sign, impl, lblr, interface, st, trans, ast[tag], tag)
        // var itrans := ExpandTransition(dispatch := impl.joint.dispatch, iface := meta, sign := sign, tag := tag, trans := trans);
        // lblr.decor.relabel(ast[tag], itrans)
  }
}

module NetmapRefinement {
  import Fn = Function
  import Option
  import InfiniteMap

  import Decl = NetmapSpec

  import Spec = SimpleSpec
  import Map = SpecMap
  import Reimplement = Reimplement2
  import Retask
  import Inductive = SimpleInductive
  import Abstraction = SimpleSpecAbstraction
  import Order
  import Decor = Decoration

  import API
  import Physical = APIMap
  import Virtual = VirtualAPIMap
  import Extension = APIMapInfiniteExtension
  import Net = Network
  import NetD = DecoratedNetwork
  import NetS = SimpleNetwork
  import NetH = NetworkHelper

  type CState<!Tag, Node, Message(==)> = Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>
  type AState<!Tag, Node, Message> = imap<Tag, Net.State<Node, Message>>
  type CTask<Tag, Message> = Net.Task<(Tag, Message)>
  type ATask<Tag, Message> = (Tag, Net.Task<Message>)

  // ghost function {:opaque} NodesAtTag<Tag, Node>(nodes: seq<Option.T<Virtual.Map<Tag, Node>>>, tag: Tag) : seq<Option.T<Node>> {
  //   seq(|nodes|, (i: nat) requires i < |nodes| =>
  //     if nodes[i].None? || tag !in nodes[i].v then
  //       Option.None
  //     else
  //       Option.Some(nodes[i].v[tag]))
  // }

  // ghost function StateInterpFor<Tag, Node, Message>(st: Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>, tag: Tag) : Net.State<Node, Message> {
  //   Net.State(Decl.FilterSched(st.sched, tag), Virtual.SplitNodes(tag, st.nodes))
  // }

  // ghost function {:opaque} StateInterp<Tag(!new), Node, Message>(st: Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>) : imap<Tag, Net.State<Node, Message>> {
  //   imap tag :: StateInterpFor(st, tag)
  // }
  
  ghost predicate {:opaque} StateInvarFor<Tag(!new), Node>(node: Virtual.Map<Tag, Node>) {
    forall tag :: tag in node
  }

  ghost predicate {:opaque} StateInvar<Tag(!new), Node, Message>(st: Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>) {
    forall i: nat | i < |st.nodes| && st.nodes[i].Some? :: StateInvarFor(st.nodes[i].v)
  }

  lemma MSpecStateInverseAt<Tag(!new), Node(!new), Message(!new)>(st: Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>)
    requires exists tag: Tag :: InfiniteMap.True(tag)
    requires StateInvar(st)
    ensures Reimplement.Inverts(Reimplement.Refinement(Decl.StateInterpVirtual, Decl.StateInvert, StateInvar), st)
  {
    reveal Decl.StateInterpVirtual();
    reveal Decl.StateInvertNodes();

    var ast := Decl.StateInterpVirtual(st);

    var keyok := (exists tag :: tag in ast);

    assert keyok by {
      if !keyok {
        var tag: Tag :| true;
        assert tag in ast;
        assert false;
      }
    }

    var key0 := Decl.PickKey(ast).v;
    var nodes0 := ast[key0].nodes;
    assert |Decl.StateInvertNodes(ast)| == |st.nodes| by {
      reveal Virtual.SplitNodes();
    }

    forall i: nat | i < |st.nodes|
      ensures Decl.StateInvertNodes(ast)[i] == st.nodes[i]
    {
      if st.nodes[i].Some? {
        assert StateInvarFor(st.nodes[i].v) by {
          reveal StateInvar();
        }
        assert key0 in st.nodes[i].v by {
          reveal StateInvarFor();
        }
        reveal Decl.StateInvertNodeFor();
        reveal Virtual.SplitNodes();
        assert Decl.StateInvertNodeFor(ast, i) == st.nodes[i].v;
      }
      reveal Virtual.SplitNodes();
    }
    assert Decl.StateInvertNodes(ast) == st.nodes;


    var sched0 := ast[key0].sched;

    assert sched0.delay == st.sched.delay;

    assert Decl.StateInvertSched(ast).delay == st.sched.delay;

    var ptags := InfiniteMap.FiniteKeys(Decl.PendingMembership(ast));
    var dtags := InfiniteMap.FiniteKeys(Decl.DoneMembership(ast));

    forall mevt | mevt in Decl.MergeMessages(Decl.PendingMessages(ptags, ast))
      ensures mevt in st.sched.pendingm
    {
      reveal Decl.MergeMessages();
      var mevts, mevtm :| mevts in Decl.PendingMessages(ptags, ast) && mevtm in mevts.1 && mevt == Net.MessageEvent(created := mevt.created, dest := mevt.dest, src := mevt.src, msg := (mevts.0, mevtm.msg));

      reveal Decl.PendingMessages();
      var tag :| tag in ptags && tag in ast && mevts == (tag, ast[tag].sched.pendingm);

      reveal Decl.FilterMessages();
    }

    forall mevt | mevt in st.sched.pendingm
      ensures mevt in Decl.MergeMessages(Decl.PendingMessages(ptags, ast))
    {
      reveal Decl.FilterMessages();

      var tsent := set mevt | mevt in st.sched.pendingm :: mevt.msg.0;
      assert Decl.PendingMembership(ast) == InfiniteMap.Embed(tsent) by {
        reveal InfiniteMap.Embed();
        reveal Decl.PendingMembership();

        forall tag | tag in InfiniteMap.Embed(tsent)
          ensures InfiniteMap.Embed(tsent)[tag] == Decl.PendingMembership(ast)[tag]
        {
          if tag in tsent {
            assert InfiniteMap.Embed(tsent)[tag];
            var mevtm :| mevtm in st.sched.pendingm && mevtm.msg.0 == tag;
            var mevt0 := Net.MessageEvent(created := mevtm.created, dest := mevtm.dest, src := mevtm.src, msg := mevtm.msg.1);
            assert mevt0 in Decl.FilterMessages(st.sched.pendingm, tag);
          }
        }
      }

      InfiniteMap.EmbedFiniteKeys(tsent);
      assert ptags == tsent;
      var tag := mevt.msg.0;
      assert tag in ptags;

      reveal Decl.PendingMessages();

      assert (tag, ast[tag].sched.pendingm) in Decl.PendingMessages(ptags, ast);
      var mevt0 := Net.MessageEvent(created := mevt.created, dest := mevt.dest, src := mevt.src, msg := mevt.msg.1);
      assert mevt0 in ast[tag].sched.pendingm;
      // assert exists mevts, mevtm :: mevts in Decl.PendingMessages(ptags, ast) && mevtm in mevts.1 && mevt == Net.MessageEvent(created := mevt.created, dest := mevt.dest, src := mevt.src, msg := (mevts.0, mevtm.msg));

      reveal Decl.MergeMessages();
    }

    assert Decl.StateInvertSched(ast).pendingm == st.sched.pendingm;

    forall mevt | mevt in Decl.MergeMessages(Decl.DoneMessages(dtags, ast))
      ensures mevt in st.sched.donem
    {
      reveal Decl.MergeMessages();
      var mevts, mevtm :| mevts in Decl.DoneMessages(dtags, ast) && mevtm in mevts.1 && mevt == Net.MessageEvent(created := mevt.created, dest := mevt.dest, src := mevt.src, msg := (mevts.0, mevtm.msg));

      reveal Decl.DoneMessages();
      var tag :| tag in dtags && tag in ast && mevts == (tag, ast[tag].sched.donem);

      reveal Decl.FilterMessages();
    }

    forall mevt | mevt in st.sched.donem
      ensures mevt in Decl.MergeMessages(Decl.DoneMessages(dtags, ast))
    {
      reveal Decl.FilterMessages();

      var tsent := set mevt | mevt in st.sched.donem :: mevt.msg.0;
      assert Decl.DoneMembership(ast) == InfiniteMap.Embed(tsent) by {
        reveal InfiniteMap.Embed();
        reveal Decl.DoneMembership();

        forall tag | tag in InfiniteMap.Embed(tsent)
          ensures InfiniteMap.Embed(tsent)[tag] == Decl.DoneMembership(ast)[tag]
        {
          if tag in tsent {
            assert InfiniteMap.Embed(tsent)[tag];
            var mevtm :| mevtm in st.sched.donem && mevtm.msg.0 == tag;
            var mevt0 := Net.MessageEvent(created := mevtm.created, dest := mevtm.dest, src := mevtm.src, msg := mevtm.msg.1);
            assert mevt0 in Decl.FilterMessages(st.sched.donem, tag);
          }
        }
      }

      InfiniteMap.EmbedFiniteKeys(tsent);
      assert dtags == tsent;
      var tag := mevt.msg.0;
      assert tag in dtags;

      reveal Decl.DoneMessages();

      assert (tag, ast[tag].sched.donem) in Decl.DoneMessages(dtags, ast);
      var mevt0 := Net.MessageEvent(created := mevt.created, dest := mevt.dest, src := mevt.src, msg := mevt.msg.1);
      assert mevt0 in ast[tag].sched.donem;
      // assert exists mevts, mevtm :: mevts in Decl.DoneMessages(dtags, ast) && mevtm in mevts.1 && mevt == Net.MessageEvent(created := mevt.created, dest := mevt.dest, src := mevt.src, msg := (mevts.0, mevtm.msg));

      reveal Decl.MergeMessages();
    }

    assert Decl.StateInvertSched(ast).donem == st.sched.donem;
  }


  lemma MSpecStateInverse<Tag(!new), Node(!new), Message(!new)>()
    requires exists tag: Tag :: InfiniteMap.True(tag)
    ensures Reimplement.Inverse(Reimplement.Refinement(Decl.StateInterpVirtual<Tag, Node, Message>, Decl.StateInvert, StateInvar))
  {
    var ref := Reimplement.Refinement(Decl.StateInterpVirtual<Tag, Node, Message>, Decl.StateInvert, StateInvar);
    forall st | StateInvar(st)
      ensures Reimplement.Inverts(ref, st)
    {
      MSpecStateInverseAt(st);
    }
    reveal Reimplement.Inverse();
  }

  ghost function MSpecStateRef<Tag(!new), Node(!new), Message(!new)>() : Reimplement.Refinement<CState, AState> {
    Reimplement.Refinement(Decl.StateInterpVirtual<Tag, Node, Message>, Decl.StateInvert, StateInvar)
  }
  
  lemma MSpecStateRefinement<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM, Argument, Label(!new), InterfaceM, Nondet(!new), Carrier(!new)>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    // lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    id: Carrier -> Carrier)

    requires exists tag: Tag :: InfiniteMap.True(tag)
    ensures 
      var cspec := Decl.VSpec(delay, sign, coupling, lblrm, zero, auxf);
      Inductive.Refines(Reimplement.EmbedT(MSpecStateRef(), id), cspec, Reimplement.Spec(MSpecStateRef(), cspec))
  {
    var cspec := Decl.VSpec(delay, sign, coupling, lblrm, zero, auxf);
    var ref := MSpecStateRef();
    MSpecStateInverse<Tag, Node, Message>();

    forall st | cspec.init(st)
      ensures ref.invar(st)
    {
      reveal StateInvar();
      reveal StateInvarFor();
      reveal Virtual.InitAll();
      reveal Virtual.TagInAll();

      forall i: nat | i < |st.nodes| && st.nodes[i].Some?
        ensures StateInvarFor(st.nodes[i].v)
      {
        forall tag
          ensures tag in st.nodes[i].v
        {
          assert Virtual.TagInAll(tag, st.nodes);
        }
      }
    }

    forall st, trans | ref.invar(st)
      ensures ref.invar(cspec.next(st, trans))
    {
      reveal StateInvar();
      reveal StateInvarFor();
      reveal Virtual.InitAll();
      reveal Virtual.TagInAll();

      var st' := cspec.next(st, trans);
      forall i: nat | i < |st'.nodes| && st'.nodes[i].Some?
        ensures StateInvarFor(st'.nodes[i].v)
      {
        assert StateInvarFor(st.nodes[i].v);
        forall tag
          ensures tag in st'.nodes[i].v
        {
          assert tag in st.nodes[i].v;
          assert Virtual.TagInAll(tag, st.nodes);
          reveal Virtual.DispatchReceive();
          reveal Virtual.AsNode();
          assert Virtual.TagInAll(tag, st'.nodes);
        }
      }
      assert StateInvar(st');
    }

    Reimplement.RefinesT(ref, cspec, id);
  }

  ghost function TaskInterp<Tag(!new), Message>(tag0: Tag) : Net.Task<(Tag, Message)> -> (Tag, Net.Task<Message>) {
    (task: Net.Task<(Tag, Message)>) => 
      if task.TickF? then
        (tag0, Net.TickF)
      else if task.StabilizeF? then
        (tag0, Net.StabilizeF)
      else if task.MessageF? then
        var tag := task.mevt.msg.0;
        var mevt := Net.MessageEvent(created := task.mevt.created, dest := task.mevt.dest, src := task.mevt.src, msg := task.mevt.msg.1);
        (tag, Net.MessageF(mevt))
      else
        var tevt := Net.TimeoutEvent(created := task.tevt.created, dest := task.tevt.dest);
        (tag0, Net.TimeoutF(tevt))
  }

  ghost function TaskInvert<Tag(!new), Message>(task: (Tag, Net.Task<Message>)) : Net.Task<(Tag, Message)> {
    if task.1.TickF? then
      Net.TickF
    else if task.1.StabilizeF? then
      Net.StabilizeF
    else if task.1.MessageF? then
      var mevt := Net.MessageEvent(created := task.1.mevt.created, dest := task.1.mevt.dest, src := task.1.mevt.src, msg := (task.0, task.1.mevt.msg));
      Net.MessageF(mevt)
    else
      var tevt := Net.TimeoutEvent(created := task.1.tevt.created, dest := task.1.tevt.dest);
      Net.TimeoutF(tevt)
  }

  lemma MSpecTaskInverse<Tag(!new), Message(!new)>(tag0: Tag)
    ensures Retask.Inverse(Retask.Refinement(TaskInterp<Tag, Message>(tag0), TaskInvert))
  {
    reveal Retask.Inverse();
  }

  ghost function MSpecTaskRef<Tag(!new), Message(!new)>(tag0: Tag) : Retask.Refinement<CTask, ATask> {
    Retask.Refinement(TaskInterp<Tag, Message>(tag0), TaskInvert)
  }

  lemma MSpecTaskRefinement<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM, Argument, Nondet(!new), Label(!new), InterfaceM, Carrier(!new)>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    // lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    id: Carrier -> Carrier,
    tag0: Tag)

    ensures
      var cspec := Decl.VSpec(delay, sign, coupling, lblrm, zero, auxf);
      var mspec := Reimplement.Spec(MSpecStateRef(), cspec);
      // Inductive.Refines(Retask.EmbedT(MSpecTaskRef(tag0), id), mspec, Retask.Spec(MSpecTaskRef(tag0).invert, mspec))
      Inductive.Refines(Retask.EmbedT(MSpecTaskRef(tag0), id), mspec, MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0))
  {
    var cspec := Decl.VSpec(delay, sign, coupling, lblrm, zero, auxf);
    var mspec := Reimplement.Spec(MSpecStateRef(), cspec);
    MSpecTaskInverse<Tag, Message>(tag0);
    Retask.RefinesT(MSpecTaskRef(tag0), mspec, id);
  }

  ////////////////

  lemma ValidAuthImplies<Tag(!new), Node(!new), Message(!new), ArgumentM, Argument, Nondet(!new), Label(!new), InterfaceM>(
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    tag: Tag,
    st: AState<Tag, Node, Message>,
    dest: nat,
    msg: Message)

    requires Decl.StateInterpVirtual(Decl.StateInvert(st)) == st
    requires tag in st
    requires Net.ValidAuth(sign, Virtual.Program(coupling, lblrm.interface).auth, Decl.StateInvert(st).sched.pendingm, API.Transmit(dest, (tag, msg))) // ytrans.l.tx
    ensures Net.ValidAuth(Decl.SignTag(sign, tag), coupling.local.auth, st[tag].sched.pendingm, API.Transmit(dest, msg)) // xtrans.l.tx
  {
    var subs := coupling.local.auth(msg);
    forall i: nat | i < |subs|
      ensures Net.PendingSource(st[tag].sched.pendingm, subs[i].0, subs[i].1)
      ensures Net.Verify(Decl.SignTag(sign, tag), subs[i].0, subs[i].1, subs[i].2)
    {
      var subsx := Virtual.Program(coupling, lblrm.interface).auth((tag, msg));

      reveal Physical.AuthSelf();
      assert i < |subsx|;
      assert subs[i].0 == subsx[i].0 && subs[i].1 == subsx[i].1.1 && subsx[i].1.0 == tag && subs[i].2 == subsx[i].2;

      var j := i;

      assert Net.PendingSource(Decl.StateInvert(st).sched.pendingm, subsx[j].0, subsx[j].1) by {
        reveal NetH.PendingAuth();
      }

      var mevt0 :| Net.EventWithMessageFromSource(mevt0, Decl.StateInvert(st).sched.pendingm, subsx[j].0, subsx[j].1);
      var evt0 := Net.MessageEvent(created := mevt0.created, dest := mevt0.dest, src := mevt0.src, msg := mevt0.msg.1);

      assert Decl.StateInterpVirtual(Decl.StateInvert(st)) == st;
      assert st[tag].nodes == Virtual.SplitNodes(tag, Decl.StateInvert(st).nodes) by {
        reveal Decl.StateInterpVirtual();
      }
      assert st[tag].sched == Decl.FilterSched(Decl.StateInvert(st).sched, tag) by {
        reveal Decl.StateInterpVirtual();
      }
      reveal Decl.FilterMessages();

      assert Net.EventWithMessageFromSource(evt0, st[tag].sched.pendingm, subs[i].0, subs[i].1);

      assert Net.Verify(sign, subsx[j].0, subsx[j].1, subsx[j].2);
      var nondet :| subsx[j].2 == sign(subsx[j].0, subsx[j].1, nondet);
      assert subs[j].2 == Decl.SignTag(sign, tag)(subs[j].0, subs[j].1, nondet);
    }
  }

  lemma ValidAuthJointImplies<Tag(!new), Node(!new), Message(!new), ArgumentM, Argument, Nondet(!new), Label(!new), InterfaceM>(
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    tag: Tag,
    st: AState<Tag, Node, Message>,
    dest: nat,
    msg: Message)

    requires Decl.StateInterpVirtual(Decl.StateInvert(st)) == st
    requires tag in st
    requires Net.ValidAuth(Decl.SignTag(sign, tag), coupling.local.auth, st[tag].sched.pendingm, API.Transmit(dest, msg)) // xtrans.l.tx
    requires Net.ValidAuth(sign, coupling.joint.auth, Decl.StateInvert(st).sched.pendingm, API.Transmit(dest, (tag, msg)))
    ensures Net.ValidAuth(sign, Virtual.Program(coupling, lblrm.interface).auth, Decl.StateInvert(st).sched.pendingm, API.Transmit(dest, (tag, msg))) // ytrans.l.tx
  {
    var prog := Virtual.Program(coupling, lblrm.interface);
    var subs := prog.auth((tag, msg));
    forall i: nat | i < |subs|
      ensures Net.PendingSource(Decl.StateInvert(st).sched.pendingm, subs[i].0, subs[i].1)
      ensures Net.Verify(sign, subs[i].0, subs[i].1, subs[i].2)
    {
      var subsl := coupling.local.auth(msg);
      var subsr := coupling.joint.auth((tag, msg));
      reveal Physical.AuthSelf();

      if i < |subsl| {
        assert subs[i].0 == subsl[i].0 && subs[i].1.1 == subsl[i].1 && subs[i].1.0 == tag && subs[i].2 == subsl[i].2;
        var j := i;

        assert Net.PendingSource(st[tag].sched.pendingm, subsl[j].0, subsl[j].1) by {
          reveal NetH.PendingAuth();
        }

        var evt :| Net.EventWithMessageFromSource(evt, st[tag].sched.pendingm, subsl[j].0, subsl[j].1);
        var mevt := Net.MessageEvent(created := evt.created, dest := evt.dest, src := evt.src, msg := (tag, evt.msg));

        assert Decl.StateInterpVirtual(Decl.StateInvert(st)) == st;
        assert st[tag].nodes == Virtual.SplitNodes(tag, Decl.StateInvert(st).nodes) by {
          reveal Decl.StateInterpVirtual();
        }
        assert st[tag].sched == Decl.FilterSched(Decl.StateInvert(st).sched, tag) by {
          reveal Decl.StateInterpVirtual();
        }
        reveal Decl.FilterMessages();

        assert Net.EventWithMessageFromSource(mevt, Decl.StateInvert(st).sched.pendingm, subs[j].0, subs[j].1);

        assert Net.Verify(sign, subs[i].0, subs[i].1, subs[i].2);
        assert Net.PendingSource(Decl.StateInvert(st).sched.pendingm, subs[i].0, subs[i].1);
      } else {
        assert Net.Verify(sign, subs[i].0, subs[i].1, subs[i].2);
        assert Net.PendingSource(Decl.StateInvert(st).sched.pendingm, subs[i].0, subs[i].1);
      }
    }
  }

  ghost function MSpec<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM, Argument, Nondet(!new), Label(!new), InterfaceM>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    tag0: Tag)
    : Spec.T<AState<Tag, Node, Message>, imap<Tag, Label>, ATask<Tag, Message>>
  {
    var cspec := Decl.VSpec(delay, sign, coupling, lblrm, zero, auxf);
    var mspec0 := Reimplement.Spec(MSpecStateRef(), cspec);
    Retask.Spec(MSpecTaskRef(tag0).invert, mspec0)
  }

  lemma MainRefinesInvar0<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM(!new), Argument(!new), Nondet(!new), Label(!new), InterfaceM, Interface>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    tag0: Tag,
    st: AState<Tag, Node, Message>,
    trans: imap<Tag, Label>)

    requires Decl.DecorInverseTags(lblr)
    requires Decor.Inverse(lblrm.decor)
    requires Decl.LabelerConsistency(sign, coupling, lblr, lblrm, zero, auxf)
    requires Decl.BaseLabelerComplete(lblrm)

    requires Invertibility(zero, auxf, st)
    requires MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).invar(st, trans)
    ensures Decl.AInvar0(delay, sign, coupling, lblr, lblrm, st, trans)
    // ensures Decl.ASpec(delay, sign, coupling, lblr, lblrm).invar(st, trans)
  {
    var gen := Decl.NetSpec(delay, sign, coupling.local, lblr);
    forall tag
      ensures Map.AndCond(gen(tag).invar, st, trans, tag)
    {
      var decorm := Decor.Refinement(lblrm.decor.relabel, lblrm.decor.base);
      var nspecm := NetS.New(delay, sign, Virtual.Program(coupling, lblrm.interface));
      assert Decor.Spec(decorm, nspecm).invar(Decl.StateInvert(st), trans);
      assert nspecm.invar(Decl.StateInvert(st), lblrm.decor.base(trans));
      assert trans == lblrm.decor.relabel(Decl.StateInvert(st), lblrm.decor.base(trans));

      if tag in st {
        assert Decl.BaseLabelerCompleteFor(lblrm, tag, st, trans) by {
          reveal Decl.BaseLabelerComplete();
        }
        assert tag in trans;

        assert Decl.LabelerConsistencyFor(sign, coupling, lblr, lblrm, zero, auxf, st, trans, tag) by {
          reveal Decl.LabelerConsistency();
        }

        var decor := Decor.Refinement(lblr(tag).decor.relabel, lblr(tag).decor.base);
        var nspec := NetS.New(delay, Decl.SignTag(sign, tag), coupling.local);

        var xtrans := lblr(tag).decor.base(trans[tag]);
        var ytrans := lblrm.decor.base(trans);

        var meta := if ytrans.Local? && Net.Receivable(ytrans.l) && Net.Honest(Decl.StateInvert(st), ytrans.dest) then lblrm.interface(Decl.StateInvert(st).nodes[ytrans.dest].v, Net.AsReceive(sign, ytrans.l)) else Option.None;

        // var xtrans' := Decl.ExpandTransition(coupling.joint.dispatch, lblrm.localize(trans), sign, tag, ytrans);
        var xtrans' := Decl.ExpandTransition(coupling.joint.dispatch, meta, sign, tag, ytrans);

        assert Decor.Inverse(lblr(tag).decor) by {
          reveal Decl.DecorInverseTags();
        }
        assert Decor.Inverts(lblr(tag).decor, st[tag], xtrans') by {
          reveal Decor.Inverse();
        }
        assert Decor.Inverts(lblr(tag).decor, st[tag], xtrans) by {
          reveal Decor.Inverse();
        }
        assert Decor.Inverts(lblrm.decor, Decl.StateInvert(st), ytrans) by {
          reveal Decor.Inverse();
        }

        assert xtrans == xtrans';

        assert trans[tag] == lblr(tag).decor.relabel(st[tag], xtrans) by {
          reveal Decor.Inverse();

          assert lblrm.decor.relabel(Decl.StateInvert(st), ytrans)[tag] == lblr(tag).decor.relabel(st[tag], xtrans);
        }
        assert trans == lblrm.decor.relabel(Decl.StateInvert(st), ytrans);

        assert Decl.StateInterpVirtual(Decl.StateInvert(st)) == st;
        assert st[tag].nodes == Virtual.SplitNodes(tag, Decl.StateInvert(st).nodes) by {
          reveal Decl.StateInterpVirtual();
        }
        assert st[tag].sched == Decl.FilterSched(Decl.StateInvert(st).sched, tag) by {
          reveal Decl.StateInterpVirtual();
        }

        assert NetH.MessagesPendingAuth(coupling.local.auth, st[tag].sched.pendingm) by {
          forall evt | evt in st[tag].sched.pendingm
            ensures NetH.PendingAuth(coupling.local.auth, st[tag].sched.pendingm, evt)
          {
            var subs := coupling.local.auth(evt.msg);
            forall i: nat | i < |subs|
              ensures Net.PendingSource(st[tag].sched.pendingm, subs[i].0, subs[i].1)
            {
              assert NetH.MessagesPendingAuth(Virtual.Program(coupling, lblrm.interface).auth, Decl.StateInvert(st).sched.pendingm);

              var mevt := Net.MessageEvent(created := evt.created, dest := evt.dest, src := evt.src, msg := (tag, evt.msg));
              assert mevt in Decl.StateInvert(st).sched.pendingm by {
                reveal Decl.FilterMessages();
              }

              assert NetH.PendingAuth(Virtual.Program(coupling, lblrm.interface).auth, Decl.StateInvert(st).sched.pendingm, mevt) by {
                reveal NetH.MessagesPendingAuth();
              }

              assert Virtual.Program(coupling, lblrm.interface).auth == Physical.Auth(coupling.joint.auth, coupling.local.auth);

              var subsx := Virtual.Program(coupling, lblrm.interface).auth(mevt.msg);

              reveal Physical.AuthSelf();
              assert i < |subsx|;
              assert subs[i].0 == subsx[i].0 && subs[i].1 == subsx[i].1.1 && subsx[i].1.0 == tag;

              var j := i;
              // assert exists j: nat :: j < |subsx| && subs[i].0 == subsx[j].0 && subs[i].1 == subsx[j].1.1 && subsx[j].1.0 == tag;
              // var j: nat :| j < |subsx| && subs[i].0 == subsx[j].0 && subs[i].1 == subsx[j].1.1 && subsx[j].1.0 == tag;

              assert Net.PendingSource(Decl.StateInvert(st).sched.pendingm, subsx[j].0, subsx[j].1) by {
                reveal NetH.PendingAuth();
              }

              var mevt0 :| Net.EventWithMessageFromSource(mevt0, Decl.StateInvert(st).sched.pendingm, subsx[j].0, subsx[j].1);
              var evt0 := Net.MessageEvent(created := mevt0.created, dest := mevt0.dest, src := mevt0.src, msg := mevt0.msg.1);

              assert evt0 in st[tag].sched.pendingm by {
                reveal Decl.FilterMessages();
              }
              assert Net.EventWithMessageFromSource(evt0, st[tag].sched.pendingm, subs[i].0, subs[i].1);
            }
            reveal NetH.PendingAuth();
          }
          reveal NetH.MessagesPendingAuth();
        }

        assert nspecm.invar(Decl.StateInvert(st), ytrans);


        if xtrans.Local? {
          if xtrans.l.Message? {
            reveal Decl.FilterMessages();
            assert Net.AsMessageEvent(ytrans) in Decl.StateInvert(st).sched.pendingm;
            assert Net.AsMessageEvent(xtrans) in st[tag].sched.pendingm;
            assert NetH.Invar(Decl.SignTag(sign, tag), coupling.local.auth)(st[tag], xtrans);
          } else if xtrans.l.Fault? {
            reveal Decl.FilterMessages();
            assert Net.ValidAuth(sign, Virtual.Program(coupling, lblrm.interface).auth, Decl.StateInvert(st).sched.pendingm, ytrans.l.tx);

            ValidAuthImplies(sign, coupling, lblrm, tag, st, ytrans.l.tx.dest, ytrans.l.tx.msg.1);

            assert Net.ValidAuth(Decl.SignTag(sign, tag), coupling.local.auth, st[tag].sched.pendingm, xtrans.l.tx);
            assert NetH.Invar(Decl.SignTag(sign, tag), coupling.local.auth)(st[tag], xtrans);
          }
          if !xtrans.l.Noop? {
            assert ytrans.dest < |Decl.StateInvert(st).nodes|;
            assert ytrans.dest < |st[tag].nodes|;
            assert xtrans.dest < |st[tag].nodes|;
            assert NetH.Invar(Decl.SignTag(sign, tag), coupling.local.auth)(st[tag], xtrans);
          }
        } else {
          if xtrans.g.Tick? && st[tag].sched.stable {
            // reveal Decl.FilterMessages();
            assert Net.TickOk(Decl.StateInvert(st).sched, |Decl.StateInvert(st).nodes|);
            forall evt
              ensures Net.MessageDeliveryComplete(st[tag].sched, |st[tag].nodes|, evt)
            {
              var mevt := Net.MessageEvent(created := evt.created, dest := evt.dest, src := evt.src, msg := (tag, evt.msg));
              assert Net.MessageDeliveryComplete(Decl.StateInvert(st).sched, |Decl.StateInvert(st).nodes|, mevt);
              reveal Decl.FilterMessages();
            }
            forall evt
              ensures Net.TimeoutDeliveryComplete(st[tag].sched, |st[tag].nodes|, evt)
            {
              var tevt := Net.TimeoutEvent(created := evt.created, dest := evt.dest);
              assert Net.TimeoutDeliveryComplete(Decl.StateInvert(st).sched, |Decl.StateInvert(st).nodes|, tevt);
            }
            assert Net.TickOk(st[tag].sched, |st[tag].nodes|);
          }
          assert NetH.Invar(Decl.SignTag(sign, tag), coupling.local.auth)(st[tag], xtrans);
        }

        assert nspec.invar(st[tag], xtrans);

        assert Decor.Invar(lblr(tag).decor.relabel, lblr(tag).decor.base, nspec.invar)(st[tag], trans[tag]);
        assert Decor.Spec(decor, NetS.New(delay, Decl.SignTag(sign, tag), coupling.local)).invar(st[tag], trans[tag]);
        assert Decl.NetSpecAt(delay, sign, coupling.local, lblr, tag).invar(st[tag], trans[tag]);
        assert gen(tag).invar(st[tag], trans[tag]);
      }
    }
    reveal Decl.AInvar0();
  }

  lemma StateInvarPreserved<Tag(!new), Node(!new), Message(!new), ArgumentM, Argument, Label, InterfaceM, Nondet(!new)>(
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    st: Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>,
    trans: Net.Transition<(Tag, Message), ArgumentM, Nondet>)

    requires StateInvar(st)
    ensures var prog := Virtual.Program(coupling, lblrm.interface); StateInvar(Net.Next(sign, prog.auth, prog.run)(st, trans))
  {
    var prog := Virtual.Program(coupling, lblrm.interface);
    reveal StateInvar();
    reveal StateInvarFor();
    reveal Virtual.InitAll();
    reveal Virtual.TagInAll();

    var st' := Net.Next(sign, prog.auth, prog.run)(st, trans);
    forall i: nat | i < |st'.nodes| && st'.nodes[i].Some?
      ensures StateInvarFor(st'.nodes[i].v)
    {
      assert StateInvarFor(st.nodes[i].v);
      forall tag
        ensures tag in st'.nodes[i].v
      {
        assert tag in st.nodes[i].v;
        assert Virtual.TagInAll(tag, st.nodes);
        reveal Virtual.DispatchReceive();
        reveal Virtual.AsNode();
        forall j: nat | j < |st'.nodes| && st'.nodes[j].Some?
          ensures tag in st'.nodes[j].v
        {
          assert tag in st.nodes[j].v;
        }

        assert Virtual.TagInAll(tag, st'.nodes);
      }
    }
    assert StateInvar(st');
  }

  lemma MainRefinesInvar<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM(!new), Argument(!new), Nondet(!new), Label(!new), InterfaceM, Interface>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    tag0: Tag,
    st: AState<Tag, Node, Message>,
    trans: imap<Tag, Label>)

    requires Decl.DecorInverseTags(lblr)
    requires Decor.Inverse(lblrm.decor)
    requires Decl.LabelerConsistency(sign, coupling, lblr, lblrm, zero, auxf)
    requires Decl.BaseLabelerComplete(lblrm)

    requires Invertibility(zero, auxf, st)
    requires MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).next(st, trans) == Decl.ASpec(delay, sign, coupling, lblr, lblrm, zero, auxf).next(st, trans)
    requires MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).invar(st, trans)
    ensures Decl.ASpec(delay, sign, coupling, lblr, lblrm, zero, auxf).invar(st, trans)
  {
    var spec := Decl.ASpec0(delay, sign, coupling, lblr, lblrm);
    assert Decl.AInvarNext(sign, coupling, zero, auxf, lblrm.interface, lblrm.decor.base, spec.next, st, trans) ==> Decl.ASpec(delay, sign, coupling, lblr, lblrm, zero, auxf).invar(st, trans) by {
      MainRefinesInvar0(delay, sign, coupling, lblr, lblrm, zero, auxf, tag0, st, trans);
      reveal Decl.AInvar0();
      reveal Decl.AInvar();
    }

    var prog := Virtual.Program(coupling, lblrm.interface);
    var vnext := NetD.Spec(sign, NetS.New(delay, sign, prog), lblrm).next;
    var cspec := Decl.VSpec(delay, sign, coupling, lblrm, zero, auxf);
    assert Reimplement.Invar(Decl.StateInterpVirtual, Decl.StateInvert, StateInvar, cspec.next, cspec.invar)(st, trans);
    assert StateInvar(vnext(Decl.StateInvert(st), trans)) by {
      StateInvarPreserved(sign, coupling, lblrm, Decl.StateInvert(st), lblrm.decor.base(trans));
    }
    assert Decl.StateInvert(Decl.StateInterpVirtual(vnext(Decl.StateInvert(st), trans))) == vnext(Decl.StateInvert(st), trans) by {
      assert InfiniteMap.True(tag0);
      assert exists tag: Tag :: InfiniteMap.True(tag);
      assert StateInvar(vnext(Decl.StateInvert(st), trans));
      MSpecStateInverseAt(vnext(Decl.StateInvert(st), trans));
    }

    reveal Decl.AInvarNext();
    assert Decl.AInvarNext(sign, coupling, zero, auxf, lblrm.interface, lblrm.decor.base, spec.next, st, trans);
  }

  ghost predicate AllTagsPresentFor<Tag(!new), Node(!new), Message(!new)>(st: AState<Tag, Node, Message>, tag: Tag, dest: nat) {
    && dest < |Decl.StateInvert(st).nodes|
    && Decl.StateInvert(st).nodes[dest].Some?
    ==>
    && tag in Decl.StateInvert(st).nodes[dest].v
  }

  ghost predicate {:opaque} AllTagsPresent<Tag(!new), Node(!new), Message(!new)>(st: AState<Tag, Node, Message>) {
    forall tag, dest :: AllTagsPresentFor(st, tag, dest)
  }

  ghost predicate Invertibility<Tag(!new), Node(!new), Aux(!new), Message(!new)>(zero: Physical.Zero<Tag, Node, Aux>, auxf: Virtual.Map<Tag, Node> -> Aux, st: AState<Tag, Node, Message>) {
    && Extension.ZeroExtendTruncateInversion(zero, auxf, Decl.StateInvert(st).nodes)
    && Decl.StateInterpVirtual(Decl.StateInvert(st)) == st
  }

  ghost predicate MainInternalInvar<Tag(!new), Node(!new), Message(!new)>(st: AState<Tag, Node, Message>) {
    && AllTagsPresent(st)
    // && Invertibility(zero, auxf, st)
  }

  lemma FilterMessagesUnion<Tag, Message>(lmsgs: set<Net.MessageEvent<(Tag, Message)>>, rmsgs: set<Net.MessageEvent<(Tag, Message)>>, tag: Tag)
    ensures Decl.FilterMessages(lmsgs + rmsgs, tag) == Decl.FilterMessages(lmsgs, tag) + Decl.FilterMessages(rmsgs, tag)
  {
    reveal Decl.FilterMessages();
  }

  lemma MainRefinesInit<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM, Argument, Nondet(!new), Label(!new), InterfaceM, Interface>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    tag0: Tag,
    st: AState<Tag, Node, Message>)

    requires MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).init(st)
    ensures Decl.ASpec(delay, sign, coupling, lblr, lblrm, zero, auxf).init(st)
    ensures Invertibility(zero, auxf, st)
  {
    var cspec := MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0);
    var gen := Decl.NetSpec(delay, sign, coupling.local, lblr);
    forall tag: Tag | tag in st
      ensures gen(tag).init(st[tag])
    {
      var cnspec := Net.New(delay, sign, Virtual.Program(coupling, lblrm.interface));
      var init := Reimplement.Init(Decl.StateInterpVirtual, Decl.StateInvert, cnspec.init);
      assert init(st);
      assert cnspec.init(Decl.StateInvert(st));
      assert Decl.StateInterpVirtual(Decl.StateInvert(st)) == st;

      var asched := Decl.StateInvert(st).sched;
      assert Net.InitSched(delay, asched);
      assert st[tag].sched == Decl.FilterSched(asched, tag) by {
        reveal Decl.StateInterpVirtual();
      }
      reveal Decl.FilterMessages();
      assert Net.InitSched(delay, st[tag].sched);

      var anodes := Decl.StateInvert(st).nodes;
      assert Virtual.Program(coupling, lblrm.interface).init(anodes);
      assert Virtual.InitAll(coupling.local.init, anodes);
      assert st[tag].nodes == Virtual.SplitNodes(tag, anodes) by {
        reveal Decl.StateInterpVirtual();
      }
      assert coupling.local.init(Virtual.SplitNodes(tag, anodes)) by {
        reveal Virtual.InitAll();
      }
      assert coupling.local.init(st[tag].nodes);

      assert Net.New(delay, Decl.SignTag(sign, tag), coupling.local).init(st[tag]);
      assert Decl.NetSpecAt(delay, sign, coupling.local, lblr, tag).init(st[tag]);
    }
    assert Map.And0(gen)(st);
  }

  lemma MainRefinesTask<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM(!new), Argument(!new), Nondet(!new), Label(!new), InterfaceM, Interface, Carrier(!new)>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    id: Carrier -> Carrier,
    tag0: Tag,
    less: Order.T<Carrier>,
    atask: ATask<Tag, Message>,
    st: AState<Tag, Node, Message>, st': AState<Tag, Node, Message>,
    trans: imap<Tag, Label>, trans': imap<Tag, Label>,
    mu: ATask<Tag, Message> -> Carrier, mu': ATask<Tag, Message> -> Carrier)

    requires Decl.DecorInverseTags(lblr)
    requires Decor.Inverse(lblrm.decor)
    requires Decl.LabelerConsistency(sign, coupling, lblr, lblrm, zero, auxf)
    ensures Inductive.RefinesTask(Inductive.IdentityRefinementT(id).(invar := MainInternalInvar), MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0), Decl.ASpec(delay, sign, coupling, lblr, lblrm, zero, auxf), less, atask, st, st', trans, trans', mu, mu')
  {
    var ref := Inductive.IdentityRefinementT(id).(invar := MainInternalInvar);
    var cspec := MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0);
    var aspec := Decl.ASpec(delay, sign, coupling, lblr, lblrm, zero, auxf);

    if Inductive.LivenessAssumptions(ref, cspec, less, st, st', trans, trans', mu, mu') {
      assert Inductive.MeasuresFor(cspec.fair, ref.lessf(less), atask, st, trans, mu(atask), mu'(atask));
      if less(mu'(atask), mu(atask)) {
        assert Inductive.MeasuresFor(aspec.fair, ref.lessf(less), atask, st, trans, mu(atask), mu'(atask));
      } else {
        assert cspec.fair(atask, st, trans);

        var mspec0 := Decl.VSpec(delay, sign, coupling, lblrm, zero, auxf);
        var mspec1 := Reimplement.Spec(MSpecStateRef(), mspec0);
        assert mspec1.fair(TaskInvert(atask), st, trans);

        assert Decl.StateInterpVirtual(Decl.StateInvert(st)) == st;
        MSpecTaskInverse<Tag, Message>(atask.0);
        assert TaskInvert(TaskInterp(atask.0)(TaskInvert(atask))) == TaskInvert(atask) by {
          reveal Retask.Inverse();
        }
        if atask.0 in st && atask.0 in trans {
          assert st[atask.0].sched == Decl.FilterSched(Decl.StateInvert(st).sched, atask.0) by {
            reveal Decl.StateInterpVirtual();
          }
          assert st[atask.0].nodes == Virtual.SplitNodes(atask.0, Decl.StateInvert(st).nodes) by {
            reveal Decl.StateInterpVirtual();
          }

          assert Decl.LabelerConsistencyFor(sign, coupling, lblr, lblrm, zero, auxf, st, trans, atask.0) by {
            reveal Decl.LabelerConsistency();
          }

          var ytrans := lblrm.decor.base(trans);
          var meta := if ytrans.Local? && Net.Receivable(ytrans.l) && Net.Honest(Decl.StateInvert(st), ytrans.dest) then lblrm.interface(Decl.StateInvert(st).nodes[ytrans.dest].v, Net.AsReceive(sign, ytrans.l)) else Option.None;
          var xtrans' := Decl.ExpandTransition(coupling.joint.dispatch, meta, sign, atask.0, lblrm.decor.base(trans));

          // var xtrans' := Decl.ExpandTransition(coupling.joint.dispatch, lblrm.localize(trans), sign, atask.0, lblrm.decor.base(trans));
          assert Decor.Inverse(lblr(atask.0).decor) by {
            reveal Decl.DecorInverseTags();
          }
          assert Decor.Inverts(lblr(atask.0).decor, st[atask.0], xtrans') by {
            reveal Decor.Inverse();
          }
        }

        // var ytrans := lblrm.decor.base(trans);
        // var meta := if ytrans.Local? && Net.Receivable(ytrans.l) && Net.Honest(Decl.StateInvert(st), ytrans.dest) then lblrm.interface(Decl.StateInvert(st).nodes[ytrans.dest].v, Net.AsReceive(sign, ytrans.l)) else Option.None;
        // var xtrans' := Decl.ExpandTransition(coupling.joint.dispatch, meta, sign, atask.0, lblrm.decor.base(trans));
        // var xtrans := lblr.decor.base(trans[tag]);
        // assert xtrans == xtrans';

        if atask.1.TickF? {
          assert aspec.fair(atask, st, trans);
        }
        if atask.1.MessageF? {
          reveal Decl.FilterMessages();
          assert aspec.fair(atask, st, trans);
        }
        if atask.1.TimeoutF? {
          assert aspec.fair(atask, st, trans);
        }

        if atask.1.StabilizeF? {
          assert aspec.fair(atask, st, trans);
        }
        assert Inductive.MeasuresFor(aspec.fair, ref.lessf(less), atask, st, trans, mu(atask), mu'(atask));
      }
    }
  }

  lemma MainRefinesInternalInit<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM, Argument, Nondet(!new), Label(!new), InterfaceM, Interface>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    tag0: Tag,
    st: AState<Tag, Node, Message>)

    requires MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).init(st)
    ensures AllTagsPresent(st)
  {
    reveal Virtual.InitAll();
    reveal Virtual.TagInAll();
    reveal AllTagsPresent();

    forall tag: Tag, dest: nat
      ensures AllTagsPresentFor(st, tag, dest)
    {
      assert Decl.StateInterpVirtual(Decl.StateInvert(st)) == st;
      reveal Decl.StateInterpVirtual();

      assert Virtual.InitAll(coupling.local.init, Decl.StateInvert(st).nodes);
      assert Virtual.TagInAll(tag, Decl.StateInvert(st).nodes);
      if dest < |Decl.StateInvert(st).nodes| && Decl.StateInvert(st).nodes[dest].Some? {
        assert tag in Decl.StateInvert(st).nodes[dest].v;
      }
    }
  }

  lemma MainRefinesInternalNext<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM(!new), Argument(!new), Nondet(!new), Label(!new), InterfaceM, Interface>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    tag0: Tag,
    st: AState<Tag, Node, Message>,
    trans: imap<Tag, Label>)

    requires Decl.DecorInverseTags(lblr)
    requires Decor.Inverse(lblrm.decor)
    requires Decl.LabelerConsistency(sign, coupling, lblr, lblrm, zero, auxf)
    requires Decl.BaseLabelerComplete(lblrm)

    requires MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).invar(st, trans)
    requires Invertibility(zero, auxf, st)
    requires AllTagsPresent(st)
    ensures AllTagsPresent(MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).next(st, trans))
    // ensures Invertibility(MSpec(delay, sign, coupling, lblrm, tag0).next(st, trans))
  {
    var st' := MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).next(st, trans);
    reveal AllTagsPresent();
    forall dest: nat, tag: Tag
      ensures AllTagsPresentFor(st', tag, dest)
    {
      assert AllTagsPresentFor(st, tag, dest);

      if dest < |Decl.StateInvert(st').nodes| && Decl.StateInvert(st').nodes[dest].Some? {
        reveal Decl.StateInterpVirtual();
        assert Decl.StateInterpVirtual(Decl.StateInvert(st)) == st;

        assert tag in st;

        var tag0 := Decl.PickKey(st).v;
        var tag0' := Decl.PickKey(st').v;
        assert Decl.Membership(st) == Decl.Membership(st') by {
          reveal Decl.Membership();
        }
        assert tag0 == tag0';

        reveal Decl.StateInvertNodes();

        assert st[tag].nodes == Virtual.SplitNodes(tag, Decl.StateInvert(st).nodes) by {
          reveal Decl.StateInterpVirtual();
        }
        assert st[tag0].nodes == Virtual.SplitNodes(tag0, Decl.StateInvert(st).nodes) by {
          reveal Decl.StateInterpVirtual();
        }

        reveal Virtual.SplitNodes();

        var prog := Virtual.Program(coupling, lblrm.interface);
        var lst := Net.Next(sign, prog.auth, prog.run)(Decl.StateInvert(st), lblrm.decor.base(trans));
        assert tag in Decl.StateInvert(st).nodes[dest].v;
        reveal Virtual.DispatchReceive();
        reveal Virtual.AsNode();
        assert tag in lst.nodes[dest].v;
        assert tag in Decl.StateInvert(st).nodes[dest].v;
        assert tag in st';

        reveal Decl.StateInvertNodeFor();
      }
    }
  }

  lemma StateInvertTag<Tag(!new), Node(!new), Message(!new)>(st: AState<Tag, Node, Message>, dest: nat, tag: Tag)
    requires Decl.StateInterpVirtual(Decl.StateInvert(st)) == st
    requires tag in st
    requires AllTagsPresent(st)
    ensures Net.Honest(st[tag], dest) == Net.Honest(Decl.StateInvert(st), dest)
  {
    reveal Virtual.SplitNodes();

    assert st[tag].nodes == Virtual.SplitNodes(tag, Decl.StateInvert(st).nodes) by {
      reveal Decl.StateInterpVirtual();
    }

    assert |st[tag].nodes| == |Decl.StateInvert(st).nodes|;
    if dest < |st[tag].nodes| {
      assert st[tag].nodes[dest].Some? == Virtual.SplitNodes(tag, Decl.StateInvert(st).nodes)[dest].Some?;
      if Decl.StateInvert(st).nodes[dest].Some? {
        assert Decl.StateInvert(st).nodes[dest].v == Decl.StateInvertNodeFor(st, dest) by {
          reveal Decl.StateInvertNodes();
        }
        reveal Decl.StateInvertNodeFor();
        assert AllTagsPresentFor(st, tag, dest) by {
          reveal AllTagsPresent();
        }
        assert tag in Decl.StateInvert(st).nodes[dest].v;
      }
      assert Decl.StateInvert(st).nodes[dest].Some? == Virtual.SplitNodes(tag, Decl.StateInvert(st).nodes)[dest].Some?;
    }
  }

  lemma MainRefinesNextTagFault<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM(!new), Argument(!new), Nondet(!new), Label(!new), InterfaceM, Interface>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    tag0: Tag,
    st: AState<Tag, Node, Message>,
    trans: imap<Tag, Label>,
    tag: Tag)

    requires Decor.Inverse(lblr(tag).decor)
    requires Decl.LabelerConsistency(sign, coupling, lblr, lblrm, zero, auxf)
    requires Decl.BaseLabelerComplete(lblrm)
    requires AllTagsPresent(st)

    requires MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).invar(st, trans)
    requires tag in MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).next(st, trans)
    requires tag in Decl.ASpec(delay, sign, coupling, lblr, lblrm, zero, auxf).next(st, trans)

    requires lblrm.decor.base(trans).Local?
    requires lblrm.decor.base(trans).l.Fault?

    requires Decl.AInvar0(delay, sign, coupling, lblr, lblrm, st, trans)
    ensures MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).next(st, trans)[tag] == Decl.ASpec(delay, sign, coupling, lblr, lblrm, zero, auxf).next(st, trans)[tag]
  {
    var lhs := MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).next(st, trans);
    var rhs := Decl.ASpec(delay, sign, coupling, lblr, lblrm, zero, auxf).next(st, trans);

    var prog := Virtual.Program(coupling, lblrm.interface);
    var next := Net.Next(sign, prog.auth, prog.run);
    assert lhs == Decl.StateInterpVirtual(next(Decl.StateInvert(st), lblrm.decor.base(trans)));

    assert Decl.StateInterpVirtual(Decl.StateInvert(st)) == st;

    assert Decl.BaseLabelerCompleteFor(lblrm, tag, st, trans) by {
      reveal Decl.BaseLabelerComplete();
    }
    assert Decl.LabelerConsistencyFor(sign, coupling, lblr, lblrm, zero, auxf, st, trans, tag) by {
      reveal Decl.LabelerConsistency();
    }

    var xtrans := lblr(tag).decor.base(trans[tag]);
    var ytrans := lblrm.decor.base(trans);

    var xtrans' := Decl.ExpandTransition(coupling.joint.dispatch, lblrm.localize(trans), sign, tag, ytrans);

    assert Decor.Inverts(lblr(tag).decor, st[tag], xtrans') by {
      reveal Decor.Inverse();
    }
    assert Decor.Inverts(lblr(tag).decor, st[tag], xtrans) by {
      reveal Decor.Inverse();
    }
    // assert Decor.Inverts(lblrm.decor, Decl.StateInvert(st), ytrans) by {
    //   reveal Decor.Inverse();
    // }
    assert xtrans == xtrans';

    var gen := Decl.NetSpec(delay, sign, coupling.local, lblr);

    // assert Decl.StateInterpVirtual(next(Decl.StateInvert(st), ytrans))[tag] == Decl.StateInterpVirtualFor(next(Decl.StateInvert(st), ytrans), tag) by {
    //   reveal Decl.StateInterpVirtual();
    // }

    var lst := Net.Next(sign, prog.auth, prog.run)(Decl.StateInvert(st), ytrans);

    // assert lhs[tag].nodes == Virtual.SplitNodes(tag, lst.nodes) by {
    //   reveal Decl.StateInterpVirtual();
    // }
    // assert lhs[tag].sched == Decl.FilterSched(lst.sched, tag) by {
    //   reveal Decl.StateInterpVirtual();
    // }

    // assert st[tag].nodes == Virtual.SplitNodes(tag, Decl.StateInvert(st).nodes) by {
    //   reveal Decl.StateInterpVirtual();
    // }
    // assert st[tag].sched == Decl.FilterSched(Decl.StateInvert(st).sched, tag) by {
    //   reveal Decl.StateInterpVirtual();
    // }

    // MainRefinesInvar(delay, sign, coupling, lblr, lblrm, zero, auxf, tag0, st, trans);

    StateInvertTag(st, ytrans.dest, tag);
    if !Net.Honest(st[tag], ytrans.dest) {
      assert lhs[tag].sched == rhs[tag].sched by {
        assert lhs[tag].sched == Decl.FilterSched(lst.sched, tag) by {
          reveal Decl.StateInterpVirtual();
        }
        assert st[tag].sched == Decl.FilterSched(Decl.StateInvert(st).sched, tag) by {
          reveal Decl.StateInterpVirtual();
        }

        reveal Decl.FilterMessages();

        if ytrans.l.tx.msg.0 == tag {
          var tx := API.Transmit(msg := ytrans.l.tx.msg.1, dest := ytrans.l.tx.dest);
          var txs := [tx];
          var msg := Net.TransmitToMessage(txs, 0, st[tag].sched.time, ytrans.dest);

          var txsm := [ytrans.l.tx];
          var msgm := Net.TransmitToMessage(txsm, 0, st[tag].sched.time, ytrans.dest);
        }

        reveal Decl.AInvar0();
      }
      assert lhs[tag] == rhs[tag] by {
        assert st[tag].nodes == Virtual.SplitNodes(tag, Decl.StateInvert(st).nodes) by {
          reveal Decl.StateInterpVirtual();
        }
        assert lhs[tag].nodes == Virtual.SplitNodes(tag, lst.nodes) by {
          reveal Decl.StateInterpVirtual();
        }

        reveal Virtual.SplitNodes();
      }
    } else {
      assert st[tag].nodes == Virtual.SplitNodes(tag, Decl.StateInvert(st).nodes) by {
        reveal Decl.StateInterpVirtual();
      }
      assert lhs[tag].nodes == Virtual.SplitNodes(tag, lst.nodes) by {
        reveal Decl.StateInterpVirtual();
      }
      assert lst == Decl.StateInvert(st);
    }          
    assert lhs[tag] == rhs[tag];
  }

  lemma MainRefinesNextTagLocalPendingNoop<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM(!new), Argument(!new), Nondet(!new), Label(!new), InterfaceM, Interface>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    tag0: Tag,
    st: AState<Tag, Node, Message>,
    trans: imap<Tag, Label>,
    tag: Tag)

    // requires Decl.DecorInverseTags(lblr)
    requires Decor.Inverse(lblr(tag).decor)
    requires Decor.Inverse(lblrm.decor)
    requires NetD.ConsistentInterface(sign, lblrm, Decl.StateInvert(st), trans)
    requires Decl.LabelerConsistency(sign, coupling, lblr, lblrm, zero, auxf)
    requires Decl.BaseLabelerComplete(lblrm)
    requires AllTagsPresent(st)

    requires MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).invar(st, trans)
    requires tag in MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).next(st, trans)
    requires tag in Decl.ASpec(delay, sign, coupling, lblr, lblrm, zero, auxf).next(st, trans)

    requires lblrm.decor.base(trans).Local?
    requires !lblrm.decor.base(trans).l.Fault?
    requires !lblrm.decor.base(trans).l.Noop?
    requires !Net.Honest(st[tag], lblrm.decor.base(trans).dest)

    requires Invertibility(zero, auxf, st)
    requires Decl.AInvar0(delay, sign, coupling, lblr, lblrm, st, trans)
    ensures MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).next(st, trans)[tag].sched.pendingm == Decl.ASpec(delay, sign, coupling, lblr, lblrm, zero, auxf).next(st, trans)[tag].sched.pendingm
  {
    var lhs := MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).next(st, trans);
    var rhs := Decl.ASpec(delay, sign, coupling, lblr, lblrm, zero, auxf).next(st, trans);

    var prog := Virtual.Program(coupling, lblrm.interface);
    var next := Net.Next(sign, prog.auth, prog.run);
    assert lhs == Decl.StateInterpVirtual(next(Decl.StateInvert(st), lblrm.decor.base(trans)));

    assert Decl.StateInterpVirtual(Decl.StateInvert(st)) == st;

    assert Decl.BaseLabelerCompleteFor(lblrm, tag, st, trans) by {
      reveal Decl.BaseLabelerComplete();
    }
    assert Decl.LabelerConsistencyFor(sign, coupling, lblr, lblrm, zero, auxf, st, trans, tag) by {
      reveal Decl.LabelerConsistency();
    }

    var xtrans := lblr(tag).decor.base(trans[tag]);
    var ytrans := lblrm.decor.base(trans);

    var meta := if ytrans.Local? && Net.Receivable(ytrans.l) && Net.Honest(Decl.StateInvert(st), ytrans.dest) then lblrm.interface(Decl.StateInvert(st).nodes[ytrans.dest].v, Net.AsReceive(sign, ytrans.l)) else Option.None;

    var xtrans' := Decl.ExpandTransition(coupling.joint.dispatch, meta, sign, tag, ytrans);
    // var xtrans' := Decl.ExpandTransition(coupling.joint.dispatch, lblrm.localize(trans), sign, tag, ytrans);

    assert Decor.Inverts(lblr(tag).decor, st[tag], xtrans') by {
      reveal Decor.Inverse();
    }
    assert Decor.Inverts(lblr(tag).decor, st[tag], xtrans) by {
      reveal Decor.Inverse();
    }
    assert Decor.Inverts(lblrm.decor, Decl.StateInvert(st), ytrans) by {
      reveal Decor.Inverse();
    }
    assert xtrans == xtrans';

    var gen := Decl.NetSpec(delay, sign, coupling.local, lblr);

    assert Decl.StateInterpVirtual(next(Decl.StateInvert(st), ytrans))[tag] == Decl.StateInterpVirtualFor(next(Decl.StateInvert(st), ytrans), tag) by {
      reveal Decl.StateInterpVirtual();
    }

    var lst := Net.Next(sign, prog.auth, prog.run)(Decl.StateInvert(st), ytrans);

    // assert lhs[tag].nodes == Virtual.SplitNodes(tag, lst.nodes) by {
    //   reveal Decl.StateInterpVirtual();
    // }
    assert lhs[tag].sched == Decl.FilterSched(lst.sched, tag) by {
      reveal Decl.StateInterpVirtual();
    }

    // assert st[tag].nodes == Virtual.SplitNodes(tag, Decl.StateInvert(st).nodes) by {
    //   reveal Decl.StateInterpVirtual();
    // }
    assert st[tag].sched == Decl.FilterSched(Decl.StateInvert(st).sched, tag) by {
      reveal Decl.StateInterpVirtual();
    }

    // MainRefinesInvar(delay, sign, coupling, lblr, lblrm, zero, auxf, tag0, st, trans);

    StateInvertTag(st, ytrans.dest, tag);

    reveal Decl.FilterMessages();
  }

  lemma MainRefinesNextTagLocalPendingUpdate<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM(!new), Argument(!new), Nondet(!new), Label(!new), InterfaceM, Interface>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    tag0: Tag,
    st: AState<Tag, Node, Message>,
    trans: imap<Tag, Label>,
    tag: Tag)

    requires Decor.Inverse(lblr(tag).decor)
    requires Decor.Inverse(lblrm.decor)
    requires NetD.ConsistentInterface(sign, lblrm, Decl.StateInvert(st), trans)
    requires Decl.LabelerConsistency(sign, coupling, lblr, lblrm, zero, auxf)
    requires Decl.BaseLabelerComplete(lblrm)
    requires AllTagsPresent(st)

    requires MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).invar(st, trans)
    requires tag in MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).next(st, trans)
    requires tag in Decl.ASpec(delay, sign, coupling, lblr, lblrm, zero, auxf).next(st, trans)

    requires lblrm.decor.base(trans).Local?
    requires !lblrm.decor.base(trans).l.Fault?
    requires !lblrm.decor.base(trans).l.Noop?
    requires Net.Honest(st[tag], lblrm.decor.base(trans).dest)

    requires lblr(tag).decor.base(trans[tag]).Local?
    requires !lblr(tag).decor.base(trans[tag]).l.Noop?

    requires Invertibility(zero, auxf, st)
    requires Decl.AInvar0(delay, sign, coupling, lblr, lblrm, st, trans)
    ensures MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).next(st, trans)[tag].sched.pendingm == Decl.ASpec(delay, sign, coupling, lblr, lblrm, zero, auxf).next(st, trans)[tag].sched.pendingm
  {
    var lhs := MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).next(st, trans);
    var rhs := Decl.ASpec(delay, sign, coupling, lblr, lblrm, zero, auxf).next(st, trans);

    var prog := Virtual.Program(coupling, lblrm.interface);
    var next := Net.Next(sign, prog.auth, prog.run);
    assert lhs == Decl.StateInterpVirtual(next(Decl.StateInvert(st), lblrm.decor.base(trans)));

    assert Decl.StateInterpVirtual(Decl.StateInvert(st)) == st;

    assert Decl.BaseLabelerCompleteFor(lblrm, tag, st, trans) by {
      reveal Decl.BaseLabelerComplete();
    }
    assert Decl.LabelerConsistencyFor(sign, coupling, lblr, lblrm, zero, auxf, st, trans, tag) by {
      reveal Decl.LabelerConsistency();
    }

    var xtrans := lblr(tag).decor.base(trans[tag]);
    var ytrans := lblrm.decor.base(trans);

    var meta := if ytrans.Local? && Net.Receivable(ytrans.l) && Net.Honest(Decl.StateInvert(st), ytrans.dest) then lblrm.interface(Decl.StateInvert(st).nodes[ytrans.dest].v, Net.AsReceive(sign, ytrans.l)) else Option.None;

    var xtrans' := Decl.ExpandTransition(coupling.joint.dispatch, meta, sign, tag, ytrans);

    assert Decor.Inverts(lblr(tag).decor, st[tag], xtrans') by {
      reveal Decor.Inverse();
    }
    assert Decor.Inverts(lblr(tag).decor, st[tag], xtrans) by {
      reveal Decor.Inverse();
    }
    assert Decor.Inverts(lblrm.decor, Decl.StateInvert(st), ytrans) by {
      reveal Decor.Inverse();
    }
    assert xtrans == xtrans';

    var gen := Decl.NetSpec(delay, sign, coupling.local, lblr);

    assert Decl.StateInterpVirtual(next(Decl.StateInvert(st), ytrans))[tag] == Decl.StateInterpVirtualFor(next(Decl.StateInvert(st), ytrans), tag) by {
      reveal Decl.StateInterpVirtual();
    }

    var lst := Net.Next(sign, prog.auth, prog.run)(Decl.StateInvert(st), ytrans);

    assert lhs[tag].sched == Decl.FilterSched(lst.sched, tag) by {
      reveal Decl.StateInterpVirtual();
    }
    assert st[tag].sched == Decl.FilterSched(Decl.StateInvert(st).sched, tag) by {
      reveal Decl.StateInterpVirtual();
    }

    StateInvertTag(st, ytrans.dest, tag);

    assert !ytrans.l.Fault?;
    assert !ytrans.l.Noop?;

    var recv := Net.AsReceive(sign, ytrans.l);
    var interface := lblrm.interface(Decl.StateInvert(st).nodes[ytrans.dest].v, recv);
    var dispatch := coupling.joint.dispatch;
    var run := coupling.local.run;
    var node := Decl.StateInvert(st).nodes[ytrans.dest].v;
    forall tag
      ensures tag in node
    {
      assert AllTagsPresentFor(st, tag, ytrans.dest) by {
        reveal AllTagsPresent();
      }
    }

    assert lhs[tag].sched.pendingm == rhs[tag].sched.pendingm by {
      var xnode := st[tag].nodes[xtrans.dest].v;
      var xrecv := Net.AsReceive(Decl.SignTag(sign, tag), xtrans.l);
      var xtxs := coupling.local.run(xnode, xrecv).1;
      var xmsgs := Net.TransmitsAsMessages(xtxs, Decl.SignTag(sign, tag), coupling.local.auth, st[tag].sched.pendingm, st[tag].sched.time, xtrans.dest);
      assert rhs[tag].sched.pendingm == st[tag].sched.pendingm + xmsgs by {
        reveal Decl.AInvar0();
      }

      var recv := Net.AsReceive(sign, ytrans.l);
      var dispatch := coupling.joint.dispatch;
      var run := coupling.local.run;
      var node := Decl.StateInvert(st).nodes[ytrans.dest].v;

      var txs := prog.run(node, recv).1;
      var msgs := Net.TransmitsAsMessages(txs, sign, prog.auth, Decl.StateInvert(st).sched.pendingm, Decl.StateInvert(st).sched.time, ytrans.dest);
      assert lhs[tag].sched.pendingm == Decl.FilterMessages(Decl.StateInvert(st).sched.pendingm + msgs, tag);

      reveal Virtual.DispatchReceive();
      var xsubs := Virtual.DispatchReceive(lblrm.interface, coupling.joint.dispatch, coupling.local.run, node, recv);
      assert xtxs == xsubs[tag].1 by {
        assert st[tag].nodes == Virtual.SplitNodes(tag, Decl.StateInvert(st).nodes) by {
          reveal Decl.StateInterpVirtual();
        }
        assert lhs[tag].nodes == Virtual.SplitNodes(tag, lst.nodes) by {
          reveal Decl.StateInterpVirtual();
        }

        reveal Virtual.DispatchReceive();
        reveal Virtual.SplitNodes();
      }
      var xitags := imap tag | tag in xsubs :: |xsubs[tag].1| > 0;
      assert xitags == Virtual.TransmitMap(xsubs) by {
        reveal Virtual.TransmitMap();
      }
      var xtags := InfiniteMap.FiniteKeys(xitags);
      // reveal Virtual.TransmitMap();
      assert txs == Virtual.ConcatTagSet(xtags, xsubs);

      assert Decl.FilterMessages(Decl.StateInvert(st).sched.pendingm, tag) == st[tag].sched.pendingm;
      assert xmsgs == Decl.FilterMessages(msgs, tag) by {
        forall evt | evt in xmsgs
          ensures evt in Decl.FilterMessages(msgs, tag)
        {
          reveal Physical.AuthSelf();
          var j: nat :| j < |xtxs| && Net.ValidAuth(Decl.SignTag(sign, tag), coupling.local.auth, st[tag].sched.pendingm, xtxs[j]) && Net.TransmitToMessage(xtxs, j, Decl.StateInvert(st).sched.time, evt.src) == evt;
          assert Decl.VSpecJointAuthInvar(delay, sign, coupling, lblrm, Decl.StateInvert(st), trans);

          assert exists i: nat :: i < |txs| && xtxs[j].dest == txs[i].dest && txs[i].msg.0 == tag && txs[i].msg.1 == xtxs[j].msg by {
            assert tag in xitags;
            assert xitags[tag];

            assert Extension.FiniteTimeoutReceives(coupling.local.run)(Decl.StateInvert(st));
            assert Virtual.FiniteTimeoutReceivesFor(coupling.local.run, node) by {
              reveal Extension.FiniteTimeoutReceives();
            }

            Virtual.DispatchReceiveFinite(lblrm.interface, coupling.joint.dispatch, coupling.local.run, node, recv);
            var fxitags :| InfiniteMap.FiniteRepresentation(xitags, fxitags);
            InfiniteMap.UniqueFiniteRepresentation(xitags, fxitags);

            InfiniteMap.EmbedFiniteKeys(fxitags);
            assert fxitags == xtags;

            assert tag in xtags by {
              reveal InfiniteMap.Embed();
              assert xitags == InfiniteMap.Embed(xtags);
            }

            var tx' := API.Transmit(dest := xtxs[j].dest, msg := (tag, xtxs[j].msg));
            Virtual.ConcatTagSetContainsReverse(xtags, xsubs, tx');
            assert tx' in txs;
          }

          var i: nat :| i < |txs| && xtxs[j].dest == txs[i].dest && txs[i].msg.0 == tag && txs[i].msg.1 == xtxs[j].msg;

          assert Net.ValidAuth(sign, coupling.joint.auth, Decl.StateInvert(st).sched.pendingm, API.Transmit(dest := xtxs[j].dest, msg := (tag, xtxs[j].msg)));

          ValidAuthJointImplies(sign, coupling, lblrm, tag, st, evt.dest, evt.msg);


          var yevt := Net.MessageEvent(created := evt.created, dest := evt.dest, src := evt.src, msg := (tag, evt.msg));

          assert Net.ValidAuth(sign, prog.auth, Decl.StateInvert(st).sched.pendingm, txs[i]) && Net.TransmitToMessage(txs, i, Decl.StateInvert(st).sched.time, yevt.src) == yevt;

          reveal Decl.FilterMessages();
        }

        forall evt | evt in Decl.FilterMessages(msgs, tag)
          ensures evt in xmsgs
        {
          assert exists yevt :: yevt in msgs && yevt.msg.0 == tag && evt == Net.MessageEvent(created := yevt.created, dest := yevt.dest, src := yevt.src, msg := yevt.msg.1) by {
            reveal Decl.FilterMessages();
          }
          var yevt :| yevt in msgs && yevt.msg.0 == tag && evt == Net.MessageEvent(created := yevt.created, dest := yevt.dest, src := yevt.src, msg := yevt.msg.1);

          var i: nat :| i < |txs| && Net.ValidAuth(sign, prog.auth, Decl.StateInvert(st).sched.pendingm, txs[i]) && Net.TransmitToMessage(txs, i, Decl.StateInvert(st).sched.time, yevt.src) == yevt;

          assert exists j: nat :: j < |xtxs| && xtxs[j].dest == txs[i].dest && txs[i].msg.0 == tag && txs[i].msg.1 == xtxs[j].msg by {

            assert txs[i] in txs;
            Virtual.ConcatTagSetContains(xtags, xsubs, txs[i]);
          }
          var j: nat :| j < |xtxs| && xtxs[j].dest == txs[i].dest && txs[i].msg.0 == tag && txs[i].msg.1 == xtxs[j].msg;

          ValidAuthImplies(sign, coupling, lblrm, tag, st, xtxs[j].dest, xtxs[j].msg);

          assert Net.ValidAuth(Decl.SignTag(sign, tag), coupling.local.auth, st[tag].sched.pendingm, xtxs[j]) && Net.TransmitToMessage(xtxs, j, st[tag].sched.time, evt.src) == evt;
        }
        assert xmsgs >= Decl.FilterMessages(msgs, tag);
        assert xmsgs <= Decl.FilterMessages(msgs, tag);
      }
      FilterMessagesUnion(Decl.StateInvert(st).sched.pendingm, msgs, tag);
      assert Decl.FilterMessages(Decl.StateInvert(st).sched.pendingm + msgs, tag) == Decl.FilterMessages(Decl.StateInvert(st).sched.pendingm, tag) + Decl.FilterMessages(msgs, tag);
    }
  }

  lemma MainRefinesNextTagLocalPending<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM(!new), Argument(!new), Nondet(!new), Label(!new), InterfaceM, Interface>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    tag0: Tag,
    st: AState<Tag, Node, Message>,
    trans: imap<Tag, Label>,
    tag: Tag)

    // requires Decl.DecorInverseTags(lblr)
    requires Decor.Inverse(lblr(tag).decor)
    requires Decor.Inverse(lblrm.decor)
    requires NetD.ConsistentInterface(sign, lblrm, Decl.StateInvert(st), trans)
    requires Decl.LabelerConsistency(sign, coupling, lblr, lblrm, zero, auxf)
    requires Decl.BaseLabelerComplete(lblrm)
    requires AllTagsPresent(st)

    requires MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).invar(st, trans)
    requires tag in MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).next(st, trans)
    requires tag in Decl.ASpec(delay, sign, coupling, lblr, lblrm, zero, auxf).next(st, trans)

    requires lblrm.decor.base(trans).Local?
    requires !lblrm.decor.base(trans).l.Fault?
    requires !lblrm.decor.base(trans).l.Noop?

    requires Invertibility(zero, auxf, st)
    requires Decl.AInvar0(delay, sign, coupling, lblr, lblrm, st, trans)
    ensures MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).next(st, trans)[tag].sched.pendingm == Decl.ASpec(delay, sign, coupling, lblr, lblrm, zero, auxf).next(st, trans)[tag].sched.pendingm
  {
    var lhs := MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).next(st, trans);
    var rhs := Decl.ASpec(delay, sign, coupling, lblr, lblrm, zero, auxf).next(st, trans);

    var prog := Virtual.Program(coupling, lblrm.interface);
    var next := Net.Next(sign, prog.auth, prog.run);
    assert lhs == Decl.StateInterpVirtual(next(Decl.StateInvert(st), lblrm.decor.base(trans)));

    assert Decl.StateInterpVirtual(Decl.StateInvert(st)) == st;

    assert Decl.BaseLabelerCompleteFor(lblrm, tag, st, trans) by {
      reveal Decl.BaseLabelerComplete();
    }
    assert Decl.LabelerConsistencyFor(sign, coupling, lblr, lblrm, zero, auxf, st, trans, tag) by {
      reveal Decl.LabelerConsistency();
    }

    var xtrans := lblr(tag).decor.base(trans[tag]);
    var ytrans := lblrm.decor.base(trans);
    var meta := if ytrans.Local? && Net.Receivable(ytrans.l) && Net.Honest(Decl.StateInvert(st), ytrans.dest) then lblrm.interface(Decl.StateInvert(st).nodes[ytrans.dest].v, Net.AsReceive(sign, ytrans.l)) else Option.None;
    var xtrans' := Decl.ExpandTransition(coupling.joint.dispatch, meta, sign, tag, ytrans);

    assert Decor.Inverts(lblr(tag).decor, st[tag], xtrans') by {
      reveal Decor.Inverse();
    }
    assert Decor.Inverts(lblr(tag).decor, st[tag], xtrans) by {
      reveal Decor.Inverse();
    }
    assert Decor.Inverts(lblrm.decor, Decl.StateInvert(st), ytrans) by {
      reveal Decor.Inverse();
    }
    assert xtrans == xtrans';

    var gen := Decl.NetSpec(delay, sign, coupling.local, lblr);

    assert Decl.StateInterpVirtual(next(Decl.StateInvert(st), ytrans))[tag] == Decl.StateInterpVirtualFor(next(Decl.StateInvert(st), ytrans), tag) by {
      reveal Decl.StateInterpVirtual();
    }

    var lst := Net.Next(sign, prog.auth, prog.run)(Decl.StateInvert(st), ytrans);

    assert lhs[tag].sched == Decl.FilterSched(lst.sched, tag) by {
      reveal Decl.StateInterpVirtual();
    }

    assert st[tag].sched == Decl.FilterSched(Decl.StateInvert(st).sched, tag) by {
      reveal Decl.StateInterpVirtual();
    }

    StateInvertTag(st, ytrans.dest, tag);

    if Net.Honest(st[tag], ytrans.dest) {
      assert !ytrans.l.Fault?;
      assert !ytrans.l.Noop?;

      var recv := Net.AsReceive(sign, ytrans.l);
      var interface := lblrm.interface(Decl.StateInvert(st).nodes[ytrans.dest].v, recv);
      var dispatch := coupling.joint.dispatch;
      var run := coupling.local.run;
      var node := Decl.StateInvert(st).nodes[ytrans.dest].v;
      forall tag
        ensures tag in node
      {
        assert AllTagsPresentFor(st, tag, ytrans.dest) by {
          reveal AllTagsPresent();
        }
      }

      if xtrans.l.Noop? {
        assert lhs[tag].sched.pendingm == st[tag].sched.pendingm by {
          var txs := prog.run(node, recv).1;
          var msgs := Net.TransmitsAsMessages(txs, sign, prog.auth, Decl.StateInvert(st).sched.pendingm, Decl.StateInvert(st).sched.time, ytrans.dest);

          forall tx | tx in txs
            ensures tx.msg.0 != tag
          {
            reveal Virtual.DispatchReceive();
            var subs := Virtual.DispatchReceive(lblrm.interface, dispatch, run, node, recv);
            var itags := imap tag | tag in subs :: |subs[tag].1| > 0;
            var tags := InfiniteMap.FiniteKeys(itags);
            if tx.msg.0 == tag {
              assert txs == Virtual.ConcatTagSet(tags, subs);
              Virtual.ConcatTagSetContains(tags, subs, tx);
              var txt := API.Transmit(dest := tx.dest, msg := tx.msg.1);
              assert txt in subs[tag].1;
              assert false;
            }
          }

          reveal Decl.FilterMessages();
          assert Decl.FilterMessages(Decl.StateInvert(st).sched.pendingm + msgs, tag) == st[tag].sched.pendingm;
        }
      } else {
        MainRefinesNextTagLocalPendingUpdate(delay, sign, coupling, lblr, lblrm, zero, auxf, tag0, st, trans, tag);
      }
    } else {
      MainRefinesNextTagLocalPendingNoop(delay, sign, coupling, lblr, lblrm, zero, auxf, tag0, st, trans, tag);
    }
  }

  lemma MainRefinesNextTagLocalNodes<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM(!new), Argument(!new), Nondet(!new), Label(!new), InterfaceM, Interface>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    tag0: Tag,
    st: AState<Tag, Node, Message>,
    trans: imap<Tag, Label>,
    tag: Tag)

    // requires Decl.DecorInverseTags(lblr)
    requires Decor.Inverse(lblr(tag).decor)
    requires Decor.Inverse(lblrm.decor)
    requires NetD.ConsistentInterface(sign, lblrm, Decl.StateInvert(st), trans)
    requires Decl.LabelerConsistency(sign, coupling, lblr, lblrm, zero, auxf)
    requires Decl.BaseLabelerComplete(lblrm)
    requires AllTagsPresent(st)

    requires MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).invar(st, trans)
    requires tag in MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).next(st, trans)
    requires tag in Decl.ASpec(delay, sign, coupling, lblr, lblrm, zero, auxf).next(st, trans)

    requires lblrm.decor.base(trans).Local?
    requires !lblrm.decor.base(trans).l.Fault?
    requires !lblrm.decor.base(trans).l.Noop?

    requires Invertibility(zero, auxf, st)
    requires Decl.AInvar0(delay, sign, coupling, lblr, lblrm, st, trans)
    ensures MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).next(st, trans)[tag].nodes == Decl.ASpec(delay, sign, coupling, lblr, lblrm, zero, auxf).next(st, trans)[tag].nodes
  {
    var lhs := MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).next(st, trans);
    var rhs := Decl.ASpec(delay, sign, coupling, lblr, lblrm, zero, auxf).next(st, trans);

    var prog := Virtual.Program(coupling, lblrm.interface);
    var next := Net.Next(sign, prog.auth, prog.run);
    assert lhs == Decl.StateInterpVirtual(next(Decl.StateInvert(st), lblrm.decor.base(trans)));

    assert Decl.StateInterpVirtual(Decl.StateInvert(st)) == st;

    // assert Decl.BaseLabelerCompleteFor(lblrm, tag, st, trans) by {
    //   reveal Decl.BaseLabelerComplete();
    // }
    assert Decl.LabelerConsistencyFor(sign, coupling, lblr, lblrm, zero, auxf, st, trans, tag) by {
      reveal Decl.LabelerConsistency();
    }

    var xtrans := lblr(tag).decor.base(trans[tag]);
    var ytrans := lblrm.decor.base(trans);

    var meta := if ytrans.Local? && Net.Receivable(ytrans.l) && Net.Honest(Decl.StateInvert(st), ytrans.dest) then lblrm.interface(Decl.StateInvert(st).nodes[ytrans.dest].v, Net.AsReceive(sign, ytrans.l)) else Option.None;
    var xtrans' := Decl.ExpandTransition(coupling.joint.dispatch, meta, sign, tag, ytrans);

    // var xtrans' := Decl.ExpandTransition(coupling.joint.dispatch, lblrm.localize(trans), sign, tag, ytrans);

    assert Decor.Inverts(lblr(tag).decor, st[tag], xtrans') by {
      reveal Decor.Inverse();
    }
    // assert Decor.Inverts(lblr(tag).decor, st[tag], xtrans) by {
    //   reveal Decor.Inverse();
    // }
    assert Decor.Inverts(lblrm.decor, Decl.StateInvert(st), ytrans) by {
      reveal Decor.Inverse();
    }
    assert xtrans == xtrans';

    var gen := Decl.NetSpec(delay, sign, coupling.local, lblr);

    assert Decl.StateInterpVirtual(next(Decl.StateInvert(st), ytrans))[tag] == Decl.StateInterpVirtualFor(next(Decl.StateInvert(st), ytrans), tag) by {
      reveal Decl.StateInterpVirtual();
    }

    var lst := Net.Next(sign, prog.auth, prog.run)(Decl.StateInvert(st), ytrans);

    assert lhs[tag].nodes == Virtual.SplitNodes(tag, lst.nodes) by {
      reveal Decl.StateInterpVirtual();
    }
    assert st[tag].nodes == Virtual.SplitNodes(tag, Decl.StateInvert(st).nodes) by {
      reveal Decl.StateInterpVirtual();
    }

    // MainRefinesInvar(delay, sign, coupling, lblr, lblrm, zero, auxf, tag0, st, trans);

    if ytrans.Local? {
      StateInvertTag(st, ytrans.dest, tag);
      if Net.Honest(st[tag], ytrans.dest) {
        assert !ytrans.l.Fault?;
        assert !ytrans.l.Noop?;

        var node := Decl.StateInvert(st).nodes[ytrans.dest].v;
        assert lhs[tag].nodes == rhs[tag].nodes by {
          reveal Decl.AInvar0();
          forall tag
            ensures tag in node
          {
            assert AllTagsPresentFor(st, tag, ytrans.dest) by {
              reveal AllTagsPresent();
            }
          }

          reveal NetD.ConsistentInterface();
          reveal Virtual.DispatchReceive();
          reveal Virtual.AsNode();
          reveal Virtual.SplitNodes();
        }            
      } else {
        assert lhs[tag].nodes == rhs[tag].nodes by {
          reveal Virtual.SplitNodes();
          reveal Decl.FilterMessages();
        }
      }
    }
  }

  lemma MainRefinesNextTag<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM(!new), Argument(!new), Nondet(!new), Label(!new), InterfaceM, Interface>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    tag0: Tag,
    st: AState<Tag, Node, Message>,
    trans: imap<Tag, Label>,
    tag: Tag)

    // requires Decl.DecorInverseTags(lblr)
    requires Decor.Inverse(lblr(tag).decor)
    requires Decor.Inverse(lblrm.decor)
    requires NetD.ConsistentInterface(sign, lblrm, Decl.StateInvert(st), trans)
    requires Decl.LabelerConsistency(sign, coupling, lblr, lblrm, zero, auxf)
    requires Decl.BaseLabelerComplete(lblrm)
    requires AllTagsPresent(st)

    requires Invertibility(zero, auxf, st)
    requires MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).invar(st, trans)
    requires tag in MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).next(st, trans)
    requires tag in Decl.ASpec(delay, sign, coupling, lblr, lblrm, zero, auxf).next(st, trans)
    requires Decl.AInvar0(delay, sign, coupling, lblr, lblrm, st, trans)
    ensures MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).next(st, trans)[tag] == Decl.ASpec(delay, sign, coupling, lblr, lblrm, zero, auxf).next(st, trans)[tag]
  {
    var lhs := MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).next(st, trans);
    var rhs := Decl.ASpec(delay, sign, coupling, lblr, lblrm, zero, auxf).next(st, trans);

    var prog := Virtual.Program(coupling, lblrm.interface);
    var next := Net.Next(sign, prog.auth, prog.run);
    assert lhs == Decl.StateInterpVirtual(next(Decl.StateInvert(st), lblrm.decor.base(trans)));

    assert Decl.StateInterpVirtual(Decl.StateInvert(st)) == st;

    assert Decl.BaseLabelerCompleteFor(lblrm, tag, st, trans) by {
      reveal Decl.BaseLabelerComplete();
    }
    assert Decl.LabelerConsistencyFor(sign, coupling, lblr, lblrm, zero, auxf, st, trans, tag) by {
      reveal Decl.LabelerConsistency();
    }

    var xtrans := lblr(tag).decor.base(trans[tag]);
    var ytrans := lblrm.decor.base(trans);

    var meta := if ytrans.Local? && Net.Receivable(ytrans.l) && Net.Honest(Decl.StateInvert(st), ytrans.dest) then lblrm.interface(Decl.StateInvert(st).nodes[ytrans.dest].v, Net.AsReceive(sign, ytrans.l)) else Option.None;
    var xtrans' := Decl.ExpandTransition(coupling.joint.dispatch, meta, sign, tag, ytrans);
    // var xtrans' := Decl.ExpandTransition(coupling.joint.dispatch, lblrm.localize(trans), sign, tag, ytrans);

    assert Decor.Inverts(lblr(tag).decor, st[tag], xtrans') by {
      reveal Decor.Inverse();
    }
    assert Decor.Inverts(lblr(tag).decor, st[tag], xtrans) by {
      reveal Decor.Inverse();
    }
    assert Decor.Inverts(lblrm.decor, Decl.StateInvert(st), ytrans) by {
      reveal Decor.Inverse();
    }
    assert xtrans == xtrans';

    var gen := Decl.NetSpec(delay, sign, coupling.local, lblr);

    assert Decl.StateInterpVirtual(next(Decl.StateInvert(st), ytrans))[tag] == Decl.StateInterpVirtualFor(next(Decl.StateInvert(st), ytrans), tag) by {
      reveal Decl.StateInterpVirtual();
    }

    var lst := Net.Next(sign, prog.auth, prog.run)(Decl.StateInvert(st), ytrans);

    if ytrans.Local? {
      StateInvertTag(st, ytrans.dest, tag);
      if ytrans.l.Fault? {
        MainRefinesNextTagFault(delay, sign, coupling, lblr, lblrm, zero, auxf, tag0, st, trans, tag);
        assert lhs[tag] == rhs[tag];
      } else if ytrans.l.Noop? {
        assert lhs[tag] == rhs[tag];
      } else {
        MainRefinesNextTagLocalPending(delay, sign, coupling, lblr, lblrm, zero, auxf, tag0, st, trans, tag);
        MainRefinesNextTagLocalNodes(delay, sign, coupling, lblr, lblrm, zero, auxf, tag0, st, trans, tag);

        assert lhs[tag].sched == rhs[tag].sched by {
          assert lhs[tag].sched == Decl.FilterSched(lst.sched, tag) by {
            reveal Decl.StateInterpVirtual();
          }
          assert st[tag].sched == Decl.FilterSched(Decl.StateInvert(st).sched, tag) by {
            reveal Decl.StateInterpVirtual();
          }

          assert lhs[tag].sched.donem == rhs[tag].sched.donem by {
            reveal Decl.FilterMessages();
          }
        }

        assert lhs[tag] == rhs[tag];
      }
      assert lhs[tag] == rhs[tag];
    } else {
      assert lhs[tag].nodes == rhs[tag].nodes by {
        assert lhs[tag].nodes == Virtual.SplitNodes(tag, lst.nodes) by {
          reveal Decl.StateInterpVirtual();
        }
        assert st[tag].nodes == Virtual.SplitNodes(tag, Decl.StateInvert(st).nodes) by {
          reveal Decl.StateInterpVirtual();
        }
        reveal Decl.AInvar0();
      }
      assert lhs[tag].sched == rhs[tag].sched by {
        assert lhs[tag].sched == Decl.FilterSched(lst.sched, tag) by {
          reveal Decl.StateInterpVirtual();
        }
        assert st[tag].sched == Decl.FilterSched(Decl.StateInvert(st).sched, tag) by {
          reveal Decl.StateInterpVirtual();
        }
        reveal Decl.AInvar0();
      }
      assert lhs[tag] == rhs[tag];
    }
    assert lhs[tag] == rhs[tag];
  }

  lemma MainRefinesNext<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM(!new), Argument(!new), Nondet(!new), Label(!new), InterfaceM, Interface>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    tag0: Tag,
    st: AState<Tag, Node, Message>,
    trans: imap<Tag, Label>)

    requires Decl.DecorInverseTags(lblr)
    requires Decor.Inverse(lblrm.decor)
    requires NetD.ConsistentInterface(sign, lblrm, Decl.StateInvert(st), trans)
    requires Decl.LabelerConsistency(sign, coupling, lblr, lblrm, zero, auxf)
    requires Decl.BaseLabelerComplete(lblrm)
    requires AllTagsPresent(st)

    requires Invertibility(zero, auxf, st)
    requires MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).invar(st, trans)
    requires Decl.AInvar0(delay, sign, coupling, lblr, lblrm, st, trans)
    ensures MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).next(st, trans) == Decl.ASpec(delay, sign, coupling, lblr, lblrm, zero, auxf).next(st, trans)
  {
    var lhs := MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0).next(st, trans);
    var rhs := Decl.ASpec(delay, sign, coupling, lblr, lblrm, zero, auxf).next(st, trans);

    var prog := Virtual.Program(coupling, lblrm.interface);
    var next := Net.Next(sign, prog.auth, prog.run);
    assert lhs == Decl.StateInterpVirtual(next(Decl.StateInvert(st), lblrm.decor.base(trans)));

    assert Decl.StateInterpVirtual(Decl.StateInvert(st)) == st;

    forall tag
      ensures tag in lhs <==> tag in rhs
    {
      reveal Decl.StateInterpVirtual();
      if tag in st {
        assert Decl.BaseLabelerCompleteFor(lblrm, tag, st, trans) by {
          reveal Decl.BaseLabelerComplete();
        }
        assert Map.KeyIn(st, trans, tag);
      }
    }

    forall tag | tag in lhs
      ensures lhs[tag] == rhs[tag]
    {
      assert Decor.Inverse(lblr(tag).decor) by {
        reveal Decl.DecorInverseTags();
      }
      MainRefinesNextTag(delay, sign, coupling, lblr, lblrm, zero, auxf, tag0, st, trans, tag);
    }

    assert lhs == rhs;
  }

  lemma MainRefines<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM(!new), Argument(!new), Nondet(!new), Label(!new), InterfaceM, Interface, Carrier(!new)>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    coupling: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    id: Carrier -> Carrier,
    tag0: Tag)

    requires Decl.DecorInverseTags(lblr)
    requires Decor.Inverse(lblrm.decor)
    requires Decl.LabelerConsistency(sign, coupling, lblr, lblrm, zero, auxf)
    requires Decl.BaseLabelerComplete(lblrm)
    ensures Inductive.Refines(Inductive.IdentityRefinementT(id).(invar := MainInternalInvar), MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0), Decl.ASpec(delay, sign, coupling, lblr, lblrm, zero, auxf))
  {
    var ref := Inductive.IdentityRefinementT(id).(invar := MainInternalInvar);

    var cspec := MSpec(delay, sign, coupling, lblrm, zero, auxf, tag0);
    var aspec := Decl.ASpec(delay, sign, coupling, lblr, lblrm, zero, auxf);

    assert (forall less :: Order.WellFounded(less) ==> Order.WellFounded(ref.lessf(less)));
    forall st | cspec.init(st)
      ensures ref.invar(st)
      ensures aspec.init(ref.interp.st(st))
    {
      MainRefinesInit(delay, sign, coupling, lblr, lblrm, zero, auxf, tag0, st);
      MainRefinesInternalInit(delay, sign, coupling, lblr, lblrm, zero, auxf, tag0, st);
    }
    forall st, trans | ref.invar(st) && cspec.invar(st, trans)
      ensures aspec.invar(st, trans)
      ensures ref.invar(cspec.next(st, trans))
      ensures cspec.next(st, trans) == aspec.next(st, trans)
    {
      var net := NetS.New(delay, sign, Virtual.Program(coupling, lblrm.interface));
      assert NetD.InvarHelper(sign, net, lblrm, Decl.StateInvert(st), trans);
      assert NetD.ConsistentInterface(sign, lblrm, Decl.StateInvert(st), trans);
      MainRefinesInvar0(delay, sign, coupling, lblr, lblrm, zero, auxf, tag0, st, trans);
      // assert Decl.AInvar0(delay, sign, coupling, lblr, lblrm, st, trans) by {
      //   reveal Decl.AInvar0();
      // }
      MainRefinesNext(delay, sign, coupling, lblr, lblrm, zero, auxf, tag0, st, trans);
      MainRefinesInternalNext(delay, sign, coupling, lblr, lblrm, zero, auxf, tag0, st, trans);
      MainRefinesInvar(delay, sign, coupling, lblr, lblrm, zero, auxf, tag0, st, trans);
    }
    forall less, atask, st, st', trans, trans', mu, mu'
      ensures Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu')
    {
      MainRefinesTask(delay, sign, coupling, lblr, lblrm, zero, auxf, id, tag0, less, atask, st, st', trans, trans', mu, mu');
    }

    reveal Inductive.Refines();

    assert Inductive.Refines(ref, cspec, aspec);
  }

  ////////////////

  lemma PreserveJointAuthInvar<Tag(!new), Node, Aux, Message(!new), ArgumentM, Argument, InterfaceM, Label, Nondet(!new)>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    lblrm: NetD.Labeler<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    st: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)>,
    trans: imap<Tag, Label>)

    requires Extension.TransmitsCorrespond(sign, auxf, impl, lblrm.interface, st, lblrm.decor.base(trans))
    requires Decl.JointAuthInvar(delay, sign, impl, lblrm.interface, st, lblrm.decor.base(trans))
    ensures Decl.VSpecJointAuthInvar(delay, sign, Extension.VirtualizeProgram(impl, auxf), Decl.VirtualizeLabeler(impl.joint.zero, auxf, lblrm), Extension.InterpretState(impl.joint.zero)(st), trans)
  {
    reveal Extension.TransmitsCorrespond();

    var vst := Extension.InterpretState(impl.joint.zero)(st);
    var vlblrm := Decl.VirtualizeLabeler(impl.joint.zero, auxf, lblrm);
    var prog := Physical.Program(impl, lblrm.interface);
    var vprog := Virtual.Program(Extension.VirtualizeProgram(impl, auxf), vlblrm.interface);
    if lblrm.decor.base(trans).Local? && lblrm.decor.base(trans).dest < |vst.nodes| && Net.Receivable(lblrm.decor.base(trans).l) {
      var txs := Net.NextRun(sign, prog.auth, prog.run, st, lblrm.decor.base(trans)).1;
      var vtxs := Net.NextRun(sign, vprog.auth, vprog.run, vst, vlblrm.decor.base(trans)).1;

      assert lblrm.decor.base(trans).dest == vlblrm.decor.base(trans).dest;

      assert Net.Honest(st, lblrm.decor.base(trans).dest) == Net.Honest(vst, vlblrm.decor.base(trans).dest) by {
        reveal Extension.ZeroExtend();
      }

      if Net.Honest(st, lblrm.decor.base(trans).dest) {
        var node := st.nodes[lblrm.decor.base(trans).dest].v;
        var vnode := vst.nodes[vlblrm.decor.base(trans).dest].v;
        assert vnode == Extension.ZeroExtendNode(impl.joint.zero, node) by {
          reveal Extension.ZeroExtend();
        }

        reveal Extension.ZeroExtendNode();

        assert txs == prog.run(node, Net.AsReceive(sign, lblrm.decor.base(trans).l)).1;
        assert vtxs == vprog.run(vnode, Net.AsReceive(sign, vlblrm.decor.base(trans).l)).1;

        assert lblrm.decor.base(trans) ==  vlblrm.decor.base(trans);

        assert forall msg :: msg in txs <==> msg in vtxs;
      } else {
        reveal Extension.ZeroExtend();
        assert !Net.Honest(vst, vlblrm.decor.base(trans).dest);
        assert txs == [];
        assert vtxs == [];
        assert |txs| == |vtxs|;
      }
      assert forall msg :: msg in txs <==> msg in vtxs;
      forall i: nat | i < |vtxs|
        ensures Net.ValidAuth(sign, impl.joint.auth, vst.sched.pendingm, vtxs[i])
      {
        assert |st.nodes| == |vst.nodes|;

        assert vtxs[i] in txs;
        var j: nat :| j < |txs| && txs[j] == vtxs[i];
        assert Net.ValidAuth(sign, impl.joint.auth, st.sched.pendingm, txs[j]);

        assert Net.ValidAuth(sign, impl.joint.auth, st.sched.pendingm, vtxs[i]);
      }
    }
  }

  type Refinement<!Tag, !Node, !Aux, !Message(==), !Label, !Carrier> = Inductive.Refinement<
    Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)>,
    imap<Tag, Label>,
    Net.Task<(Tag, Message)>,
    Carrier,
    Net.State<Virtual.Map<Tag, Node>, (Tag, Message)>,
    imap<Tag, Label>,
    Net.Task<(Tag, Message)>,
    Carrier>

  ghost function Measure<Tag, Node, Aux, Label, Message, Carrier>(
    less: Order.T<Carrier>,
    task: Net.Task<(Tag, Message)>,
    st: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)>,
    trans: imap<Tag, Label>,
    mu: Net.Task<(Tag, Message)> -> Carrier)
    : Carrier
  {
    mu(task)
  }

  ghost function ExtensionRefineState<Tag(!new), Node(!new), Aux, Message(!new), Label, Carrier(!new)>(
    zero: Physical.Zero<Tag, Node, Aux>,
    invar: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)> -> bool,
    id: Carrier -> Carrier)
    : Refinement<Tag, Node, Aux, Message, Label, Carrier>
  {
    Inductive.Refinement(
      lessf := Fn.Identity<Order.T<Carrier>>,
      interp := Abstraction.T(st := Extension.InterpretState(zero), trans := Fn.Identity),
      measure := Measure,
      invar := Extension.Invar(zero, invar))
  }


  lemma ExtensionRefines<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM(!new), Argument(!new), Label(!new), InterfaceM(!new), Nondet(!new), Carrier(!new)>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    invar: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)> -> bool,
    lblrm: NetD.Labeler<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    id: Carrier -> Carrier)

    requires Physical.ValidChoice(impl.joint.choice)
    requires Decl.VirtualSoundnessConditions(delay, sign, auxf, impl, lblrm.interface, invar)

    ensures Inductive.Refines(
      ExtensionRefineState(impl.joint.zero, invar, id),
      Decl.CSpec(delay, sign, impl, lblrm),
      Decl.VSpec(delay, sign, Extension.VirtualizeProgram(impl, auxf), Decl.VirtualizeLabeler(impl.joint.zero, auxf, lblrm), impl.joint.zero, auxf))
  {
    reveal Inductive.Refines();

    var ref := ExtensionRefineState<Tag, Node, Aux, Message, Label, Carrier>(impl.joint.zero, invar, id);

    var cspec := Decl.CSpec(delay, sign, impl, lblrm);
    var aspec := Decl.VSpec(delay, sign, Extension.VirtualizeProgram(impl, auxf), Decl.VirtualizeLabeler(impl.joint.zero, auxf, lblrm), impl.joint.zero, auxf);

    assert Extension.SoundnessConditions(delay, sign, auxf, impl, lblrm.interface, invar) by {
      reveal Decl.VirtualSoundnessConditionsInvar();
      reveal Decl.VirtualSoundnessConditionsInit();
      reveal Decl.VirtualSoundnessConditionsStrength();
      reveal Decl.VirtualSoundnessConditionsNodes();
      reveal Extension.SoundnessConditionsInvar();
      reveal Extension.SoundnessConditionsInit();
      reveal Extension.SoundnessConditionsStrength();
      reveal Extension.SoundnessConditionsNodes();
    }
    Extension.Soundness<Tag, Node, Aux, Message, Argument, ArgumentM, Nondet, InterfaceM, Carrier>(delay, sign, auxf, impl, lblrm.interface, invar);
    var xref := Extension.New<Tag, Node, Aux, Message, ArgumentM, Nondet, Carrier>(impl.joint.zero, invar);
    var xcspec := Extension.CSpec(delay, sign, impl, lblrm.interface);
    var xaspec := Extension.ASpec(delay, sign, auxf, impl, lblrm.interface);

    assert (forall less :: Order.WellFounded(less) ==> Order.WellFounded(ref.lessf(less)));
    forall st
      ensures Inductive.RefinesInit(Inductive.SafeCore(ref), cspec, aspec, st)
    {
      assert Inductive.RefinesInit(Inductive.SafeCore(xref), xcspec, xaspec, st);
    }
    forall st, trans
      ensures Inductive.RefinesLocal(Inductive.SafeCore(ref), cspec, aspec, st, trans)
    {
      var ast := Extension.InterpretState(impl.joint.zero)(st);
      var atrans := trans;
      assert Inductive.RefinesLocal(Inductive.SafeCore(xref), xcspec, xaspec, st, lblrm.decor.base(trans));
      if ref.invar(st) && cspec.invar(st, trans) {
        assert xref.invar(st);
        assert xcspec.invar(st, lblrm.decor.base(trans));
        assert xaspec.invar(ast, lblrm.decor.base(trans));

        assert Extension.InterpretState(impl.joint.zero)(xcspec.next(st, lblrm.decor.base(trans))) == xaspec.next(ast, lblrm.decor.base(trans));

        var prog := Physical.Program(impl, lblrm.interface);
        assert xcspec.next == Net.Next(sign, prog.auth, prog.run);
        assert cspec.next == Decor.Next(lblrm.decor.base, xcspec.next);

        assert xcspec.next(st, lblrm.decor.base(trans)) == cspec.next(st, lblrm.decor.relabel(st, lblrm.decor.base(trans)));

        assert xcspec.next(st, lblrm.decor.base(trans)) == cspec.next(st, trans);
        assert Extension.InterpretState(impl.joint.zero)(cspec.next(st, trans)) == aspec.next(ast, trans);

        assert xaspec.invar(ast, lblrm.decor.base(atrans));

        assert aspec.invar(ast, atrans) by {
          reveal Decl.VirtualSoundnessConditionsInvar();
          reveal Decl.VirtualSoundnessConditionsInit();
          reveal Decl.VirtualSoundnessConditionsStrength();
          reveal Decl.VirtualSoundnessConditionsNodes();
          reveal Extension.SoundnessConditionsInvar();
          reveal Extension.SoundnessConditionsInit();
          reveal Extension.SoundnessConditionsStrength();
          reveal Extension.SoundnessConditionsNodes();

          var st' := cspec.next(st, trans);
          Extension.SoundnessCompatible(delay, sign, auxf, impl, lblrm.interface, invar, st, st', lblrm.decor.base(trans));

          var vnet := NetS.New(delay, sign, Virtual.Program(Extension.VirtualizeProgram(impl, auxf), Decl.VirtualizeLabeler(impl.joint.zero, auxf, lblrm).interface));
          var vspec := NetD.Spec(sign, vnet, Decl.VirtualizeLabeler(impl.joint.zero, auxf, lblrm));
          assert aspec.invar == Decl.VSpecAllInvars(delay, sign, Extension.VirtualizeProgram(impl, auxf), Decl.VirtualizeLabeler(impl.joint.zero, auxf, lblrm), impl.joint.zero, auxf, vspec.invar);

          var pnet := NetS.New(delay, sign, Physical.Program(impl, lblrm.interface));
          var pspec := NetD.Spec(sign, pnet, lblrm);

          assert Extension.AInvar(impl.joint.zero, auxf, impl.local.run, vnet.next, vnet.invar)(ast, lblrm.decor.base(atrans));

          assert pspec.invar(st, trans);
          assert pnet.invar(st, lblrm.decor.base(trans));

          assert vnet.invar(ast, lblrm.decor.base(trans));

          assert Extension.NoTagsZeroAt(impl.joint.zero, st.nodes) && Extension.AuxInversionAt(impl.joint.zero, auxf, st.nodes) by {
            reveal Extension.AuxInversionAt();
          }
          Extension.ZeroTruncateInvertsExtend(impl.joint.zero, auxf, st.nodes);

          assert NetD.ConsistentInterface(sign, lblrm, st, trans);
          assert NetD.ConsistentInterface(sign, Decl.VirtualizeLabeler(impl.joint.zero, auxf, lblrm), ast, atrans) by {
            reveal Extension.ZeroExtend();
            if lblrm.decor.base(trans).Local? && Net.Honest(st, lblrm.decor.base(trans).dest) {
              reveal Extension.NoTagsZeroAt();
              Extension.ZeroTruncateInvertsExtendNode(impl.joint.zero, st.nodes[lblrm.decor.base(trans).dest].v);
            }
            reveal NetD.ConsistentInterface();
          }

          assert vspec.invar == NetD.Invar(sign, vnet, Decl.VirtualizeLabeler(impl.joint.zero, auxf, lblrm));

          var vlblrm := Decl.VirtualizeLabeler(impl.joint.zero, auxf, lblrm);
          assert Decor.Invar(lblrm.decor.relabel, lblrm.decor.base, pnet.invar)(st, trans);
          assert Decor.Invar(vlblrm.decor.relabel, vlblrm.decor.base, vnet.invar)(ast, trans);

          assert vspec.invar(ast, atrans);

          var vst := Extension.InterpretState(impl.joint.zero)(st);
          var vprog := Virtual.Program(Extension.VirtualizeProgram(impl, auxf), vlblrm.interface);

          assert Decl.JointAuthInvar(delay, sign, impl, lblrm.interface, st, lblrm.decor.base(trans));
          PreserveJointAuthInvar(delay, sign, auxf, impl, lblrm, st, trans);
          assert Decl.VSpecJointAuthInvar(delay, sign, Extension.VirtualizeProgram(impl, auxf), Decl.VirtualizeLabeler(impl.joint.zero, auxf, lblrm), ast, atrans);

          assert Decl.VSpecAllInvars(delay, sign, Extension.VirtualizeProgram(impl, auxf), Decl.VirtualizeLabeler(impl.joint.zero, auxf, lblrm), impl.joint.zero, auxf, vspec.invar)(ast, atrans);
        }
      }
    }
    assert (forall less, atask, st, st', trans, trans', mu, mu' :: Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu'));    
  }

  lemma Soundness<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM(!new), Argument(!new), Nondet(!new), Label(!new), InterfaceM(!new), Interface, Carrier(!new)>(
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    impl: Physical.Coupling<Tag, Node, Aux, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    auxf: Virtual.Map<Tag, Node> -> Aux,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    lblrm: NetD.Labeler<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    invar: Net.State<Physical.DefaultMap<Tag, Node, Aux>, (Tag, Message)> -> bool,
    tag0: Tag,
    id: Carrier -> Carrier)

    ensures Decl.VRefines(delay, sign, impl, auxf, lblr, lblrm, invar, id)
    ensures Decl.ARefines(delay, sign, impl, auxf, lblr, lblrm, invar, id)
    ensures Decl.Refines(delay, sign, impl, auxf, lblr, lblrm, invar, id)
  {
    if Decl.SoundnessConditions(delay, sign, impl, auxf, lblr, lblrm, invar) {
      var vimpl := Extension.VirtualizeProgram(impl, auxf);
      var vlblrm := Decl.VirtualizeLabeler(impl.joint.zero, auxf, lblrm);

      var cspec := Decl.CSpec(delay, sign, impl, lblrm);
      var aspec := Decl.ASpec(delay, sign, vimpl, lblr, vlblrm, impl.joint.zero, auxf);

      var ref1 := ExtensionRefineState(impl.joint.zero, invar, id);
      var spec1 := Decl.VSpec(delay, sign, vimpl, vlblrm, impl.joint.zero, auxf);

      ExtensionRefines(delay, sign, auxf, impl, invar, lblrm, id);
      assert Inductive.Refines(ref1, cspec, spec1);

      var ref2 := Reimplement.EmbedT(MSpecStateRef(), id);
      var spec2 := Reimplement.Spec(MSpecStateRef(), spec1);
      assert InfiniteMap.True(tag0);

      MSpecStateRefinement(delay, sign, vimpl, vlblrm, impl.joint.zero, auxf, id);
      assert Inductive.Refines(ref2, spec1, spec2);

      var ref3 := Retask.EmbedT(MSpecTaskRef(tag0), id);
      var spec3 := MSpec(delay, sign, vimpl, vlblrm, impl.joint.zero, auxf, tag0);

      MSpecTaskRefinement(delay, sign, vimpl, vlblrm, impl.joint.zero, auxf, id, tag0);
      assert Inductive.Refines(ref3, spec2, spec3);

      var ref4 := Inductive.IdentityRefinementT(id).(invar := MainInternalInvar);

      MainRefines(delay, sign, vimpl, lblr, vlblrm, impl.joint.zero, auxf, id, tag0);
      assert Inductive.Refines(ref4, spec3, aspec);

      var ref12 := Inductive.Compose(ref1, ref2);
      Inductive.Transitivity(ref1, ref2, cspec, spec1, spec2);
      assert Inductive.Refines(ref12, cspec, spec2);

      var ref123 := Inductive.Compose(ref12, ref3);
      Inductive.Transitivity(ref12, ref3, cspec, spec2, spec3);
      assert Inductive.Refines(ref123, cspec, spec3);

      var ref1234 := Inductive.Compose(ref123, ref4);
      Inductive.Transitivity(ref123, ref4, cspec, spec3, aspec);
      assert Inductive.Refines(ref1234, cspec, aspec);

      assert Fn.Equiv(ref1234.interp.st, Decl.InterpretState(impl.joint.zero)) by {
        reveal Fn.Equiv();
        reveal Decl.StateInterpVirtual();
        forall st
          ensures ref1234.interp.st(st) == Decl.InterpretState(impl.joint.zero)(st)
        {
        }
      }

      var ref := ref1234.(interp := ref1234.interp.(st := Decl.InterpretState(impl.joint.zero), trans := Fn.Identity));
      reveal Fn.Equiv();
      Inductive.Congruence(ref1234, ref, cspec, aspec);
      assert Inductive.Refines(ref, cspec, aspec);

      var ref23 := Inductive.Compose(ref2, ref3);
      Inductive.Transitivity(ref2, ref3, spec1, spec2, spec3);
      assert Inductive.Refines(ref23, spec1, spec3);

      var ref234 := Inductive.Compose(ref23, ref4);
      Inductive.Transitivity(ref23, ref4, spec1, spec3, aspec);
      assert Inductive.Refines(ref234, spec1, aspec);

      assert Fn.Equiv(ref234.interp.st, Decl.StateInterpVirtual) by {
        reveal Fn.Equiv();
        reveal Decl.StateInterpVirtual();
        forall st
          ensures ref234.interp.st(st) == Decl.StateInterpVirtual(st)
        {
        }
      }

      var aref := ref234.(interp := ref234.interp.(st := Decl.StateInterpVirtual, trans := Fn.Identity));
      Inductive.Congruence(ref234, aref, spec1, aspec);
      assert Inductive.Refines(aref, spec1, aspec);
    }
  }
}

module NodeInvarMap {
  import NodeInvar

  import Map = SpecMap

  import Physical = APIMap
  import Virtual = VirtualAPIMap
  import Extension = APIMapInfiniteExtension

  import Net = Network
  import NetD = DecoratedNetwork
  import Netmap = NetmapSpec

  import API
  import Option

  ghost predicate {:opaque} AllTagsIn<Tag(!new), Node, Message>(st: imap<Tag, Net.State<Node, Message>>) {
    forall tag: Tag :: tag in st
  }

  ghost predicate {:opaque} AllTagsInNode<Tag(!new), Node>(node: imap<Tag, Node>) {
    forall tag: Tag :: tag in node
  }

  ghost predicate ZeroExtendTruncateNodeInverts<Tag(!new), Node, Aux>(zero: Physical.Zero<Tag, Node, Aux>, auxf: Virtual.Map<Tag, Node> -> Aux, node: Virtual.Map<Tag, Node>) {
    node == Extension.ZeroExtendNode(zero, Physical.DefaultMap(Extension.ZeroTruncateNode(zero, auxf(node), node), auxf(node)))
  }

  ghost predicate InitAt<Tag(!new), Node, Aux>(zero: Physical.Zero<Tag, Node, Aux>, auxf: Virtual.Map<Tag, Node> -> Aux, init: API.Init<Virtual.Map<Tag, Node>>, invar: Virtual.Map<Tag, Node> -> bool, nodes: seq<Option.T<Virtual.Map<Tag, Node>>>, i: nat) {
    && init(nodes)
    && i < |nodes| && nodes[i].Some?
    && ZeroExtendTruncateNodeInverts(zero, auxf, nodes[i].v)
    && AllTagsInNode(nodes[i].v)
    ==>
    invar(nodes[i].v)
  }

  ghost predicate {:opaque} Init<Tag(!new), Node(!new), Aux(!new)>(zero: Physical.Zero<Tag, Node, Aux>, auxf: Virtual.Map<Tag, Node> -> Aux, init: API.Init<Virtual.Map<Tag, Node>>, invar: Virtual.Map<Tag, Node> -> bool) {
    forall nodes: seq<Option.T<Virtual.Map<Tag, Node>>>, i: nat :: InitAt(zero, auxf, init, invar, nodes, i)
  }

  ghost predicate NextAt<Tag(!new), Node, Aux(!new), Message, Argument, Signature>(zero: Physical.Zero<Tag, Node, Aux>, auxf: Virtual.Map<Tag, Node> -> Aux, run: API.Run<Virtual.Map<Tag, Node>, (Tag, Message), Argument, Signature>, invar: Virtual.Map<Tag, Node> -> bool, node: Virtual.Map<Tag, Node>, recv: API.Receive<(Tag, Message), Argument, Signature>) {
    var node' := run(node, recv).0;
    && invar(node)
    && ZeroExtendTruncateNodeInverts(zero, auxf, node)
    && ZeroExtendTruncateNodeInverts(zero, auxf, node')
    && AllTagsInNode(node)
    && AllTagsInNode(node')
    ==>
    invar(node')
  }

  ghost predicate {:opaque} Next<Tag(!new), Node(!new), Aux(!new), Message(!new), Argument(!new), Signature(!new)>(zero: Physical.Zero<Tag, Node, Aux>, auxf: Virtual.Map<Tag, Node> -> Aux, run: API.Run<Virtual.Map<Tag, Node>, (Tag, Message), Argument, Signature>, invar: Virtual.Map<Tag, Node> -> bool) {
    forall node: Virtual.Map<Tag, Node>, recv: API.Receive<(Tag, Message), Argument, Signature> :: NextAt(zero, auxf, run, invar, node, recv)
  }

  ghost predicate Refines<Tag(!new), Node(!new), Aux(!new), Message(!new), Argument(!new), Signature(!new)>(zero: Physical.Zero<Tag, Node, Aux>, auxf: Virtual.Map<Tag, Node> -> Aux, init: API.Init<Virtual.Map<Tag, Node>>, run: API.Run<Virtual.Map<Tag, Node>, (Tag, Message), Argument, Signature>, invar: Virtual.Map<Tag, Node> -> bool) {
    && Init(zero, auxf, init, invar)
    && Next(zero, auxf, run, invar)
  }

  // ghost function ConditionalInvar<Tag(!new), Node, Aux>(zero: Physical.Zero<Tag, Node, Aux>, auxf: Virtual.Map<Tag, Node> -> Aux, ninvar: Virtual.Map<Tag, Node> -> bool) : Virtual.Map<Tag, Node> -> bool {
  //   (node: Virtual.Map<Tag, Node>) =>
  //     && ZeroExtendTruncateNodeInverts(zero, auxf, node)
  //     && AllTagsInNode(node)
  //     ==>
  //     ninvar(node)
  // }

  ghost predicate {:opaque} SeqAt<Tag(!new), Node, Message>(ninvar: Virtual.Map<Tag, Node> -> bool, st: imap<Tag, Net.State<Node, Message>>) {
    var nodes := Netmap.StateInvertNodes(st);
    && AllTagsIn(st)
    && (forall i: nat | i < |nodes| && nodes[i].Some? :: 
      && ninvar(nodes[i].v)
      && AllTagsInNode(nodes[i].v))
  }

  lemma LiftVirtual<Tag(!new), Node(!new), Aux(!new), Message(!new), ArgumentM(!new), Argument, Nondet(!new), Label, InterfaceM, Interface>(
    progmap: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
    invar: Virtual.Map<Tag, Node> -> bool,
    delay: nat,
    sign: Net.Signer<(Tag, Message), Nondet>,
    lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
    zero: Physical.Zero<Tag, Node, Aux>,
    auxf: Virtual.Map<Tag, Node> -> Aux)

    requires
      var prog := Virtual.Program(progmap, lblrm.interface);
      // NodeInvar.Refines(prog.init, prog.run, ConditionalInvar(zero, auxf, invar))
      Refines(zero, auxf, prog.init, prog.run, invar)

    ensures
      var cspec := Netmap.ASpec(delay, sign, progmap, lblr, lblrm, zero, auxf);
      && (forall st :: cspec.init(st) ==> SeqAt(invar, st))
      && (forall st, trans :: cspec.invar(st, trans) && SeqAt(invar, st) ==> SeqAt(invar, cspec.next(st, trans)))
  {
    var prog := Virtual.Program(progmap, lblrm.interface);
    var cspec := Netmap.ASpec(delay, sign, progmap, lblr, lblrm, zero, auxf);
    forall st | cspec.init(st)
      ensures SeqAt(invar, st)
    {
      var nodes := Netmap.StateInvertNodes(st);
      forall i: nat | i < |nodes| && nodes[i].Some?
        ensures invar(nodes[i].v)
        ensures AllTagsInNode(nodes[i].v)
      {
        assert (nodes[i].v == Extension.ZeroExtendNode(zero, Physical.DefaultMap(Extension.ZeroTruncateNode(zero, auxf(nodes[i].v), nodes[i].v), auxf(nodes[i].v)))) by {
          reveal Extension.ZeroTruncate();
          reveal Extension.ZeroExtend();
        }

        assert AllTagsInNode(nodes[i].v) by {
          assert Virtual.InitAll(progmap.local.init, nodes);
          forall tag: Tag
            ensures tag in nodes[i].v
          {
            assert Virtual.TagInAll(tag, nodes) by {
              reveal Virtual.InitAll();
            }
            reveal Virtual.TagInAll();
          }
          reveal AllTagsInNode();
        }

        assert Init(zero, auxf, prog.init, invar);

        assert InitAt(zero, auxf, prog.init, invar, nodes, i) by {
          reveal Init();
        }
        assert Net.Init(delay, prog.init)(Netmap.StateInvert(st));
        assert prog.init(nodes);
        assert i < |nodes| && nodes[i].Some?;
        assert invar(nodes[i].v);
      }

      assert AllTagsIn(st) by {
        assert (st == Netmap.StateInterpVirtual(Netmap.StateInvert(st)));
        reveal Netmap.StateInterpVirtual();
        reveal AllTagsIn();
      }

      reveal SeqAt();
    }

    forall st, trans | cspec.invar(st, trans) && SeqAt(invar, st)
      ensures SeqAt(invar, cspec.next(st, trans))
    {
      assert Next(zero, auxf, prog.run, invar);

      var st' := cspec.next(st, trans);
      var nodes := Netmap.StateInvertNodes(st);
      var nodes' := Netmap.StateInvertNodes(st');
      forall i: nat | i < |nodes'| && nodes'[i].Some?
        ensures invar(nodes'[i].v)
        ensures AllTagsInNode(nodes'[i].v)
      {
        var gen := Netmap.NetSpec(delay, sign, progmap.local, lblr);
        var spec := Map.Spec(gen);

        assert (nodes'[i].v == Extension.ZeroExtendNode(zero, Physical.DefaultMap(Extension.ZeroTruncateNode(zero, auxf(nodes'[i].v), nodes'[i].v), auxf(nodes'[i].v)))) by {
          reveal Extension.ZeroTruncate();
          reveal Extension.ZeroExtend();
          reveal Netmap.AInvar();
          reveal Netmap.AInvarNext();
          assert Netmap.AInvarNext(sign, progmap, zero, auxf, lblrm.interface, lblrm.decor.base, spec.next, st, trans);
        }

        assert exists trans :: Netmap.StateInvert(st') == Net.Next(sign, prog.auth, prog.run)(Netmap.StateInvert(st), trans) by {
          reveal Netmap.AInvar();
          reveal Netmap.AInvarNext();
          assert Netmap.AInvarNext(sign, progmap, zero, auxf, lblrm.interface, lblrm.decor.base, spec.next, st, trans);
        }
        var trans :| Netmap.StateInvert(st') == Net.Next(sign, prog.auth, prog.run)(Netmap.StateInvert(st), trans);
        assert invar(nodes[i].v) by {
          reveal SeqAt();
        }

        assert (nodes[i].v == Extension.ZeroExtendNode(zero, Physical.DefaultMap(Extension.ZeroTruncateNode(zero, auxf(nodes[i].v), nodes[i].v), auxf(nodes[i].v)))) by {
          reveal Extension.ZeroTruncate();
          reveal Extension.ZeroExtend();
          reveal Netmap.AInvar();
        }

        assert (nodes'[i].v == nodes[i].v) || (exists recv :: nodes'[i].v == prog.run(nodes[i].v, recv).0);

        assert AllTagsInNode(nodes[i].v) by {
          reveal SeqAt();
        }

        assert AllTagsInNode(nodes'[i].v) by {
          reveal AllTagsInNode();
          forall tag
            ensures tag in nodes'[i].v
          {
            assert tag in nodes[i].v;
            if nodes[i].v != nodes'[i].v {
              var recv :| nodes'[i].v == prog.run(nodes[i].v, recv).0;
              reveal Virtual.AsNode();
              reveal Virtual.DispatchReceive();
            }
          }
        }

        if (exists recv :: nodes'[i].v == prog.run(nodes[i].v, recv).0) {
          var recv :| nodes'[i].v == prog.run(nodes[i].v, recv).0;
          assert NextAt(zero, auxf, prog.run, invar, nodes[i].v, recv) by {
            reveal Next();
          }
          assert invar(nodes'[i].v);
        }

      }

      assert AllTagsIn(st') by {
        assert AllTagsIn(st) by {
          reveal SeqAt();
        }
        reveal AllTagsIn();
        forall tag
          ensures tag in st'
        {
          assert tag in st;

          var cspec0 := Netmap.ASpec0(delay, sign, progmap, lblr, lblrm);
          assert cspec0.invar(st, trans) by {
            reveal Netmap.AInvar();
          }

          var gen := Netmap.NetSpec(delay, sign, progmap.local, lblr);
          var spec := Map.Spec(gen);
          Map.AndAt(gen, st, trans, tag);
          assert tag in trans;
        }
      }

      reveal SeqAt();
    }
  }
}

// module NodeInvarMap {
//   import NodeInvar

//   import Map = SpecMap

//   import Physical = APIMap
//   import Virtual = VirtualAPIMap
//   import Extension = APIMapInfiniteExtension

//   import Net = Network
//   import NetD = DecoratedNetwork
//   import Netmap = NetmapSpec

//   ghost predicate {:opaque} AllTagsIn<Tag(!new), Node, Message>(st: imap<Tag, Net.State<Node, Message>>) {
//     forall tag: Tag :: tag in st
//   }

//   ghost predicate {:opaque} AllTagsInNode<Tag(!new), Node>(node: imap<Tag, Node>) {
//     forall tag: Tag :: tag in node
//   }

//   ghost predicate ZeroExtendTruncateNodeInverts<Tag(!new), Node, Aux>(zero: Physical.Zero<Tag, Node, Aux>, auxf: Virtual.Map<Tag, Node> -> Aux, node: Virtual.Map<Tag, Node>) {
//     node == Extension.ZeroExtendNode(zero, Physical.DefaultMap(Extension.ZeroTruncateNode(zero, auxf(node), node), auxf(node)))
//   }

//   ghost function ConditionalInvar<Tag(!new), Node, Aux>(zero: Physical.Zero<Tag, Node, Aux>, auxf: Virtual.Map<Tag, Node> -> Aux, ninvar: Virtual.Map<Tag, Node> -> bool) : Virtual.Map<Tag, Node> -> bool {
//     (node: Virtual.Map<Tag, Node>) =>
//       && ZeroExtendTruncateNodeInverts(zero, auxf, node)
//       && AllTagsInNode(node)
//       ==>
//       ninvar(node)
//   }

//   ghost predicate {:opaque} SeqAt<Tag(!new), Node, Message>(ninvar: Virtual.Map<Tag, Node> -> bool, st: imap<Tag, Net.State<Node, Message>>) {
//     var nodes := Netmap.StateInvertNodes(st);
//     && AllTagsIn(st)
//     && (forall i: nat | i < |nodes| && nodes[i].Some? :: 
//       && ninvar(nodes[i].v)
//       && AllTagsInNode(nodes[i].v))
//   }

//   lemma LiftVirtual<Tag(!new), Node(!new), Aux, Message(!new), ArgumentM(!new), Argument, Nondet(!new), Label, InterfaceM, Interface>(
//     progmap: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
//     invar: Virtual.Map<Tag, Node> -> bool,
//     delay: nat,
//     sign: Net.Signer<(Tag, Message), Nondet>,
//     lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
//     lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
//     zero: Physical.Zero<Tag, Node, Aux>,
//     auxf: Virtual.Map<Tag, Node> -> Aux)

//     requires
//       var prog := Virtual.Program(progmap, lblrm.interface);
//       NodeInvar.Refines(prog.init, prog.run, ConditionalInvar(zero, auxf, invar))

//     ensures
//       var cspec := Netmap.ASpec(delay, sign, progmap, lblr, lblrm, zero, auxf);
//       && (forall st :: cspec.init(st) ==> SeqAt(invar, st))
//       && (forall st, trans :: cspec.invar(st, trans) && SeqAt(invar, st) ==> SeqAt(invar, cspec.next(st, trans)))
//   {
//     var prog := Virtual.Program(progmap, lblrm.interface);
//     var cspec := Netmap.ASpec(delay, sign, progmap, lblr, lblrm, zero, auxf);
//     forall st | cspec.init(st)
//       ensures SeqAt(invar, st)
//     {
//       var nodes := Netmap.StateInvertNodes(st);
//       forall i: nat | i < |nodes| && nodes[i].Some?
//         ensures invar(nodes[i].v)
//         ensures AllTagsInNode(nodes[i].v)
//       {
//         assert (nodes[i].v == Extension.ZeroExtendNode(zero, Physical.DefaultMap(Extension.ZeroTruncateNode(zero, auxf(nodes[i].v), nodes[i].v), auxf(nodes[i].v)))) by {
//           reveal Extension.ZeroTruncate();
//           reveal Extension.ZeroExtend();
//         }

//         assert AllTagsInNode(nodes[i].v) by {
//           assert Virtual.InitAll(progmap.local.init, nodes);
//           forall tag: Tag
//             ensures tag in nodes[i].v
//           {
//             assert Virtual.TagInAll(tag, nodes) by {
//               reveal Virtual.InitAll();
//             }
//             reveal Virtual.TagInAll();
//           }
//           reveal AllTagsInNode();
//         }

//         assert NodeInvar.Init(prog.init, ConditionalInvar(zero, auxf, invar));

//         assert NodeInvar.InitAt(prog.init, ConditionalInvar(zero, auxf, invar), nodes, i) by {
//           reveal NodeInvar.Init();
//         }
//         assert Net.Init(delay, prog.init)(Netmap.StateInvert(st));
//         assert prog.init(nodes);
//         assert i < |nodes| && nodes[i].Some?;
//         assert invar(nodes[i].v);
//       }

//       assert AllTagsIn(st) by {
//         assert (st == Netmap.StateInterpVirtual(Netmap.StateInvert(st)));
//         reveal Netmap.StateInterpVirtual();
//         reveal AllTagsIn();
//       }

//       reveal SeqAt();
//     }

//     forall st, trans | cspec.invar(st, trans) && SeqAt(invar, st)
//       ensures SeqAt(invar, cspec.next(st, trans))
//     {
//       assert NodeInvar.Next(prog.run, ConditionalInvar(zero, auxf, invar));

//       var st' := cspec.next(st, trans);
//       var nodes := Netmap.StateInvertNodes(st);
//       var nodes' := Netmap.StateInvertNodes(st');
//       forall i: nat | i < |nodes'| && nodes'[i].Some?
//         ensures invar(nodes'[i].v)
//         ensures AllTagsInNode(nodes'[i].v)
//       {
//         var gen := Netmap.NetSpec(delay, sign, progmap.local, lblr);
//         var spec := Map.Spec(gen);

//         assert (nodes'[i].v == Extension.ZeroExtendNode(zero, Physical.DefaultMap(Extension.ZeroTruncateNode(zero, auxf(nodes'[i].v), nodes'[i].v), auxf(nodes'[i].v)))) by {
//           reveal Extension.ZeroTruncate();
//           reveal Extension.ZeroExtend();
//           reveal Netmap.AInvar();
//           reveal Netmap.AInvarNext();
//           assert Netmap.AInvarNext(sign, progmap, zero, auxf, lblrm.interface, lblrm.decor.base, spec.next, st, trans);
//         }

//         assert exists trans :: Netmap.StateInvert(st') == Net.Next(sign, prog.auth, prog.run)(Netmap.StateInvert(st), trans) by {
//           reveal Netmap.AInvar();
//           reveal Netmap.AInvarNext();
//           assert Netmap.AInvarNext(sign, progmap, zero, auxf, lblrm.interface, lblrm.decor.base, spec.next, st, trans);
//         }
//         var trans :| Netmap.StateInvert(st') == Net.Next(sign, prog.auth, prog.run)(Netmap.StateInvert(st), trans);
//         assert ConditionalInvar(zero, auxf, invar)(nodes[i].v) by {
//           reveal SeqAt();
//         }

//         assert (nodes'[i].v == nodes[i].v) || (exists recv :: nodes'[i].v == prog.run(nodes[i].v, recv).0);

//         assert AllTagsInNode(nodes'[i].v) by {
//           assert AllTagsInNode(nodes[i].v) by {
//             reveal SeqAt();
//           }
//           reveal AllTagsInNode();
//           forall tag
//             ensures tag in nodes'[i].v
//           {
//             assert tag in nodes[i].v;
//             if nodes[i].v != nodes'[i].v {
//               var recv :| nodes'[i].v == prog.run(nodes[i].v, recv).0;
//               reveal Virtual.AsNode();
//               reveal Virtual.DispatchReceive();
//             }
//           }
//         }

//         if (exists recv :: nodes'[i].v == prog.run(nodes[i].v, recv).0) {
//           var recv :| nodes'[i].v == prog.run(nodes[i].v, recv).0;
//           assert NodeInvar.NextAt(prog.run, ConditionalInvar(zero, auxf, invar), nodes[i].v, recv) by {
//             reveal NodeInvar.Next();
//           }
//           assert invar(nodes'[i].v);
//         }

//       }

//       assert AllTagsIn(st') by {
//         assert AllTagsIn(st) by {
//           reveal SeqAt();
//         }
//         reveal AllTagsIn();
//         forall tag
//           ensures tag in st'
//         {
//           assert tag in st;

//           var cspec0 := Netmap.ASpec0(delay, sign, progmap, lblr, lblrm);
//           assert cspec0.invar(st, trans) by {
//             reveal Netmap.AInvar();
//           }

//           var gen := Netmap.NetSpec(delay, sign, progmap.local, lblr);
//           var spec := Map.Spec(gen);
//           Map.AndAt(gen, st, trans, tag);
//           assert tag in trans;
//         }
//       }

//       reveal SeqAt();
//     }
//   }
// }

// module NodeInvarMap {
//   import NodeInvar

//   import Map = SpecMap

//   import Physical = APIMap
//   import Virtual = VirtualAPIMap
//   import Extension = APIMapInfiniteExtension

//   import Net = Network
//   import NetD = DecoratedNetwork
//   import Netmap = NetmapSpec

//   ghost predicate {:opaque} AllTagsIn<Tag(!new), Node, Message>(st: imap<Tag, Net.State<Node, Message>>) {
//     forall tag: Tag :: tag in st
//   }

//   ghost predicate {:opaque} AllTagsInNode<Tag(!new), Node>(node: imap<Tag, Node>) {
//     forall tag: Tag :: tag in node
//   }

//   ghost function ConditionalAllTagsIn<Tag(!new), Node>(ninvar: Virtual.Map<Tag, Node> -> bool) : Virtual.Map<Tag, Node> -> bool {
//     (node: Virtual.Map<Tag, Node>) =>
//       AllTagsInNode(node) ==> ninvar(node)
//   }

//   ghost predicate {:opaque} SeqAt<Tag(!new), Node, Message>(ninvar: Virtual.Map<Tag, Node> -> bool, st: imap<Tag, Net.State<Node, Message>>) {
//     var nodes := Netmap.StateInvertNodes(st);
//     && AllTagsIn(st)
//     && (forall i: nat | i < |nodes| && nodes[i].Some? :: 
//       && ninvar(nodes[i].v)
//       && AllTagsInNode(nodes[i].v))
//   }

//   lemma LiftVirtual<Tag(!new), Node(!new), Aux, Message(!new), ArgumentM(!new), Argument, Nondet(!new), Label, InterfaceM, Interface>(
//     progmap: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
//     invar: Virtual.Map<Tag, Node> -> bool,
//     delay: nat,
//     sign: Net.Signer<(Tag, Message), Nondet>,
//     lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
//     lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
//     zero: Physical.Zero<Tag, Node, Aux>,
//     auxf: Virtual.Map<Tag, Node> -> Aux)

//     requires
//       var prog := Virtual.Program(progmap, lblrm.interface);
//       NodeInvar.Refines(prog.init, prog.run, ConditionalAllTagsIn(invar))

//     ensures
//       var cspec := Netmap.ASpec(delay, sign, progmap, lblr, lblrm, zero, auxf);
//       && (forall st :: cspec.init(st) ==> SeqAt(invar, st))
//       && (forall st, trans :: cspec.invar(st, trans) && SeqAt(invar, st) ==> SeqAt(invar, cspec.next(st, trans)))
//   {
//     var prog := Virtual.Program(progmap, lblrm.interface);
//     var cspec := Netmap.ASpec(delay, sign, progmap, lblr, lblrm, zero, auxf);
//     forall st | cspec.init(st)
//       ensures SeqAt(invar, st)
//     {
//       var nodes := Netmap.StateInvertNodes(st);
//       forall i: nat | i < |nodes| && nodes[i].Some?
//         ensures invar(nodes[i].v)
//         ensures AllTagsInNode(nodes[i].v)
//       {
//         assert AllTagsInNode(nodes[i].v) by {
//           assert Virtual.InitAll(progmap.local.init, nodes);
//           forall tag: Tag
//             ensures tag in nodes[i].v
//           {
//             assert Virtual.TagInAll(tag, nodes) by {
//               reveal Virtual.InitAll();
//             }
//             reveal Virtual.TagInAll();
//           }
//           reveal AllTagsInNode();
//         }

//         assert NodeInvar.Init(prog.init, ConditionalAllTagsIn(invar));

//         assert NodeInvar.InitAt(prog.init, ConditionalAllTagsIn(invar), nodes, i) by {
//           reveal NodeInvar.Init();
//         }
//         assert Net.Init(delay, prog.init)(Netmap.StateInvert(st));
//         assert prog.init(nodes);
//         assert i < |nodes| && nodes[i].Some?;
//         assert invar(nodes[i].v);
//       }

//       assert AllTagsIn(st) by {
//         assert (st == Netmap.StateInterpVirtual(Netmap.StateInvert(st)));
//         reveal Netmap.StateInterpVirtual();
//         reveal AllTagsIn();
//       }

//       reveal SeqAt();
//     }

//     forall st, trans | cspec.invar(st, trans) && SeqAt(invar, st)
//       ensures SeqAt(invar, cspec.next(st, trans))
//     {
//       assert NodeInvar.Next(prog.run, ConditionalAllTagsIn(invar));

//       var st' := cspec.next(st, trans);
//       var nodes := Netmap.StateInvertNodes(st);
//       var nodes' := Netmap.StateInvertNodes(st');
//       forall i: nat | i < |nodes'| && nodes'[i].Some?
//         ensures invar(nodes'[i].v)
//         ensures AllTagsInNode(nodes'[i].v)
//       {
//         var gen := Netmap.NetSpec(delay, sign, progmap.local, lblr);
//         var spec := Map.Spec(gen);

//         assert exists trans :: Netmap.StateInvert(st') == Net.Next(sign, prog.auth, prog.run)(Netmap.StateInvert(st), trans) by {
//           reveal Netmap.AInvar();
//           reveal Netmap.AInvarNext();
//           assert Netmap.AInvarNext(sign, progmap, zero, auxf, lblrm.interface, lblrm.decor.base, spec.next, st, trans);
//         }
//         var trans :| Netmap.StateInvert(st') == Net.Next(sign, prog.auth, prog.run)(Netmap.StateInvert(st), trans);
//         assert ConditionalAllTagsIn(invar)(nodes[i].v) by {
//           reveal SeqAt();
//         }

//         assert (nodes'[i].v == nodes[i].v) || (exists recv :: nodes'[i].v == prog.run(nodes[i].v, recv).0);

//         assert AllTagsInNode(nodes'[i].v) by {
//           assert AllTagsInNode(nodes[i].v) by {
//             reveal SeqAt();
//           }
//           reveal AllTagsInNode();
//           forall tag
//             ensures tag in nodes'[i].v
//           {
//             assert tag in nodes[i].v;
//             if nodes[i].v != nodes'[i].v {
//               var recv :| nodes'[i].v == prog.run(nodes[i].v, recv).0;
//               reveal Virtual.AsNode();
//               reveal Virtual.DispatchReceive();
//             }
//           }
//         }

//         if (exists recv :: nodes'[i].v == prog.run(nodes[i].v, recv).0) {
//           var recv :| nodes'[i].v == prog.run(nodes[i].v, recv).0;
//           assert NodeInvar.NextAt(prog.run, ConditionalAllTagsIn(invar), nodes[i].v, recv) by {
//             reveal NodeInvar.Next();
//           }
//           assert invar(nodes'[i].v);
//         }

//       }

//       assert AllTagsIn(st') by {
//         assert AllTagsIn(st) by {
//           reveal SeqAt();
//         }
//         reveal AllTagsIn();
//         forall tag
//           ensures tag in st'
//         {
//           assert tag in st;

//           var cspec0 := Netmap.ASpec0(delay, sign, progmap, lblr, lblrm);
//           assert cspec0.invar(st, trans) by {
//             reveal Netmap.AInvar();
//           }

//           var gen := Netmap.NetSpec(delay, sign, progmap.local, lblr);
//           var spec := Map.Spec(gen);
//           Map.AndAt(gen, st, trans, tag);
//           assert tag in trans;
//         }
//       }

//       reveal SeqAt();
//     }
//   }
// }

// module NodeInvarMap {
//   import NodeInvar

//   import Map = SpecMap

//   import Physical = APIMap
//   import Virtual = VirtualAPIMap
//   import Extension = APIMapInfiniteExtension

//   import Net = Network
//   import NetD = DecoratedNetwork
//   import Netmap = NetmapSpec

//   ghost predicate {:opaque} SeqAt<Tag(!new), Node, Message>(ninvar: Virtual.Map<Tag, Node> -> bool, st: imap<Tag, Net.State<Node, Message>>) {
//     var nodes := Netmap.StateInvertNodes(st);
//     forall i: nat | i < |nodes| && nodes[i].Some? :: ninvar(nodes[i].v)
//   }

//   lemma LiftVirtual<Tag(!new), Node(!new), Aux, Message(!new), ArgumentM(!new), Argument, Nondet(!new), Label, InterfaceM, Interface>(
//     progmap: Virtual.Coupling<Tag, Node, Message, ArgumentM, Argument, Nondet, InterfaceM>,
//     invar: Virtual.Map<Tag, Node> -> bool,
//     delay: nat,
//     sign: Net.Signer<(Tag, Message), Nondet>,
//     lblr: Tag -> NetD.Labeler<Node, Message, Argument, Nondet, Label, Interface>,
//     lblrm: NetD.Labeler<Virtual.Map<Tag, Node>, (Tag, Message), ArgumentM, Nondet, imap<Tag, Label>, InterfaceM>,
//     zero: Physical.Zero<Tag, Node, Aux>,
//     auxf: Virtual.Map<Tag, Node> -> Aux)

//     requires
//       var prog := Virtual.Program(progmap, lblrm.interface);
//       NodeInvar.Refines(prog.init, prog.run, invar)

//     ensures
//       var cspec := Netmap.ASpec(delay, sign, progmap, lblr, lblrm, zero, auxf);
//       && (forall st :: cspec.init(st) ==> SeqAt(invar, st))
//       && (forall st, trans :: cspec.invar(st, trans) && SeqAt(invar, st) ==> SeqAt(invar, cspec.next(st, trans)))
//   {
//     var prog := Virtual.Program(progmap, lblrm.interface);
//     var cspec := Netmap.ASpec(delay, sign, progmap, lblr, lblrm, zero, auxf);
//     forall st | cspec.init(st)
//       ensures SeqAt(invar, st)
//     {
//       var nodes := Netmap.StateInvertNodes(st);
//       forall i: nat | i < |nodes| && nodes[i].Some?
//         ensures invar(nodes[i].v)
//       {
//         assert NodeInvar.Init(prog.init, invar);

//         assert NodeInvar.InitAt(prog.init, invar, nodes, i) by {
//           reveal NodeInvar.Init();
//         }
//         assert Net.Init(delay, prog.init)(Netmap.StateInvert(st));
//         assert prog.init(nodes);
//         assert i < |nodes| && nodes[i].Some?;
//         assert invar(nodes[i].v);
//       }
//       reveal SeqAt();
//     }

//     forall st, trans | cspec.invar(st, trans) && SeqAt(invar, st)
//       ensures SeqAt(invar, cspec.next(st, trans))
//     {
//       assert NodeInvar.Next(prog.run, invar);

//       var st' := cspec.next(st, trans);
//       var nodes := Netmap.StateInvertNodes(st);
//       var nodes' := Netmap.StateInvertNodes(st');
//       forall i: nat | i < |nodes'| && nodes'[i].Some?
//         ensures invar(nodes'[i].v)
//       {
//         var gen := Netmap.NetSpec(delay, sign, progmap.local, lblr);
//         var spec := Map.Spec(gen);

//         assert exists trans :: Netmap.StateInvert(st') == Net.Next(sign, prog.auth, prog.run)(Netmap.StateInvert(st), trans) by {
//           reveal Netmap.AInvar();
//           reveal Netmap.AInvarNext();
//           assert Netmap.AInvarNext(sign, progmap, zero, auxf, lblrm.interface, lblrm.decor.base, spec.next, st, trans);
//         }
//         var trans :| Netmap.StateInvert(st') == Net.Next(sign, prog.auth, prog.run)(Netmap.StateInvert(st), trans);
//         assert invar(nodes[i].v) by {
//           reveal SeqAt();
//         }

//         assert (nodes'[i].v == nodes[i].v) || (exists recv :: nodes'[i].v == prog.run(nodes[i].v, recv).0);
//         if (exists recv :: nodes'[i].v == prog.run(nodes[i].v, recv).0) {
//           var recv :| nodes'[i].v == prog.run(nodes[i].v, recv).0;
//           assert NodeInvar.NextAt(prog.run, invar, nodes[i].v, recv) by {
//             reveal NodeInvar.Next();
//           }
//           assert invar(nodes'[i].v);
//         }
//       }
//       reveal SeqAt();
//     }
//   }
// }

