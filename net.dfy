include "std.dfy"
include "measure.dfy"
include "spec.dfy"
include "principle.dfy"
include "label.dfy"
include "codec.dfy"
include "api.dfy"

module Network {
  import Option
  import API
  import Spec = TerminalSpec

  // (src: nat, msg: U, nondet: W) -> W
  type Signer<!Message, !Nondet> = (nat, Message, Nondet) -> Nondet

  ghost predicate Verify<Message, Nondet(!new)>(sign: Signer, src: nat, msg: Message, sig: Nondet) {
    exists nondet :: sig == sign(src, msg, nondet)
  }

  datatype MessageEvent<Message> = MessageEvent(created: nat, dest: nat, src: nat, msg: Message)
  datatype TimeoutEvent = TimeoutEvent(created: nat, dest: nat)

  datatype Schedule<Message(==)> = Schedule(
    delay: nat,
    time: nat,
    stable: bool,
    pendingm: set<MessageEvent<Message>>,
    pendingt: set<TimeoutEvent>,
    donem: set<MessageEvent<Message>>,
    donet: set<TimeoutEvent>)
  
  datatype State<Node, Message(==)> = State(
    sched: Schedule<Message>,
    nodes: seq<Option.T<Node>>)

  predicate Honest<Node, Message>(st: State<Node, Message>, id: nat) {
    && id < |st.nodes|
    && st.nodes[id].Some?
  }

  datatype GlobalTransition =
    | Stabilize
    | Tick

  datatype LocalTransition<Message, Argument, Nondet> = 
    | Noop
    | Fault(tx: API.Transmit<Message>)
    | Call(arg: Argument)
    | Timeout(time: nat)
    | Message(created: nat, src: nat, msg: Message, presig: Nondet)

  datatype Transition<Message(==), Argument, Nondet> =
    | Global(g: GlobalTransition)
    | Local(dest: nat, l: LocalTransition<Message, Argument, Nondet>)

  ghost predicate InitSched<Message>(delay: nat, sched: Schedule<Message>) {
    && sched.delay == delay
    && sched.time == 0
    && sched.stable == false
    && |sched.pendingm| == 0
    && |sched.pendingt| == 0
    && |sched.donet| == 0
    && |sched.donem| == 0
  }

  ghost function Init<Node, Message>(delay: nat, init: API.Init<Node>) : (State<Node, Message> -> bool) {
    (st: State<Node, Message>) =>
      && InitSched(delay, st.sched)
      && init(st.nodes)
  }

  ghost predicate TimeoutDeliveryScheduled(sched: Schedule, size: nat, evt: TimeoutEvent) {
    && evt in sched.pendingt
    && evt.created + sched.delay < sched.time
    && evt.dest < size
  }

  ghost predicate TimeoutDeliveryComplete(sched: Schedule, size: nat, evt: TimeoutEvent) {
    TimeoutDeliveryScheduled(sched, size, evt) ==> evt in sched.donet
  }

  ghost predicate TimeoutDeliveriesComplete(sched: Schedule, size: nat) {
    forall evt :: TimeoutDeliveryComplete(sched, size, evt)
  }

  ghost predicate MessageDeliveryScheduled(sched: Schedule, size: nat, evt: MessageEvent) {
    && evt in sched.pendingm
    && evt.created + sched.delay < sched.time
    && evt.dest < size
  }

  ghost predicate MessageDeliveryComplete(sched: Schedule, size: nat, evt: MessageEvent) {
    MessageDeliveryScheduled(sched, size, evt) ==> evt in sched.donem
  }

  ghost predicate MessageDeliveriesComplete<Message(!new)>(sched: Schedule, size: nat) {
    forall evt :: MessageDeliveryComplete(sched, size, evt)
  }

  ghost predicate TickOk<Message(!new)>(sched: Schedule, size: nat) {
    // note: < instead of <= to avoid message spam livelock
    sched.stable ==> (MessageDeliveriesComplete(sched, size) && TimeoutDeliveriesComplete(sched, size))
  }

  ghost function BroadcastTimeout(size: nat, time: nat) : set<TimeoutEvent> {
    set i:nat | i < size :: TimeoutEvent(time, i)
  }

  ghost predicate EventWithMessageFromSource<Message>(evt: MessageEvent, pendingm: set<MessageEvent>, src: nat, msg: Message) {
    evt in pendingm && evt.src == src && evt.msg == msg
  }

  ghost predicate PendingSource<Message(!new)>(pendingm:set<MessageEvent>, src:nat, msg:Message) {
    exists evt :: EventWithMessageFromSource(evt, pendingm, src, msg)
  }

  ghost predicate ValidAuth<Message(!new), Nondet(!new)>(sign: Signer, auth: API.Auth, pendingm: set<MessageEvent>, tx: API.Transmit) {
    var subs := auth(tx.msg);
    forall i: nat | i < |subs| ::
      && Verify(sign, subs[i].0, subs[i].1, subs[i].2)
      && PendingSource(pendingm, subs[i].0, subs[i].1)
  }

  ghost function TransmitToMessage<Message(!new)>(
    txs: seq<API.Transmit>,
    // nondet: seq<Nondet>,
    k: nat,
    time: nat,
    src: nat)
    : MessageEvent

    requires k < |txs|
  {
    MessageEvent(created := time, dest := txs[k].dest, src := src, msg := txs[k].msg)
  }

  // bug found: accidentally did all-or-nothing delivery, potentially causing liveness problems
  // optimization found: with new signature scheme, do not need to check honest sends
  ghost function TransmitsAsMessages<Message(!new), Nondet(!new)>(
    txs: seq<API.Transmit>,
    sign: Signer,
    auth: API.Auth,
    pendingm: set<MessageEvent>,
    // nondet: seq<Nondet>,
    time: nat,
    src: nat)
    : set<MessageEvent>
  {
    set i: nat | i < |txs| && ValidAuth(sign, auth, pendingm, txs[i]) :: TransmitToMessage(txs, i, time, src)
  }

  ghost function AsMessageEvent<Message, Argument, Nondet>(trans: Transition) : MessageEvent<Message>
    requires trans.Local?
    requires trans.l.Message?
  {
    MessageEvent(trans.l.created, trans.dest, trans.l.src, trans.l.msg)
  }

  ghost function AsTimeoutEvent<Message, Argument, Nondet>(trans: Transition) : TimeoutEvent
    requires trans.Local?
    requires trans.l.Timeout?
  {
    TimeoutEvent(trans.l.time, trans.dest)
  }

  predicate Receivable<Message, Argument, Nondet>(l: LocalTransition) {
    && !l.Fault?
    && !l.Noop?
  }

  function AsReceive<Message, Argument, Nondet>(sign: Signer<Message, Nondet>, l: LocalTransition<Message, Argument, Nondet>) : API.Receive
    requires Receivable(l)
  {
    if l.Message? then
      API.Message(l.src, l.msg, sign(l.src, l.msg, l.presig))
    else if l.Call? then
      API.Call(l.arg)
    else 
      assert l.Timeout?;
      API.Timeout(l.time)
  }

  ghost function NextRun<Node, Message(!new), Argument, Nondet(!new)>(
    sign: Signer<Message, Nondet>,
    auth: API.Auth<Message, Nondet>,
    run: API.Run<Node, Message, Argument, Nondet>,
    st: State<Node, Message>,
    trans: Transition<Message, Argument, Nondet>)
    : (Option.T<Node>, seq<API.Transmit<Message>>)

    requires trans.Local?
    requires trans.dest < |st.nodes|
    requires trans.l.Fault? || Receivable(trans.l)
  {
    var node := st.nodes[trans.dest];
    if trans.l.Fault? then
      if Honest(st, trans.dest) then
        (node, [])
      else if ValidAuth(sign, auth, st.sched.pendingm, trans.l.tx) then
        (node, [trans.l.tx])
      else
        (node, [])
    else
      assert Receivable(trans.l);
      if !Honest(st, trans.dest) then
        (node, [])
      else
        var res := run(node.v, AsReceive(sign, trans.l));
        (Option.Some(res.0), res.1)
  }

  ghost function Next<Node, Message(!new), Argument, Nondet(!new)>(
    sign: Signer<Message, Nondet>,
    auth: API.Auth<Message, Nondet>,
    run: API.Run<Node, Message, Argument, Nondet>)
    : (State<Node, Message>, Transition<Message, Argument, Nondet>) -> State<Node, Message>
  {
    (st: State<Node, Message>, trans: Transition<Message, Argument, Nondet>) =>
      if trans.Global? then
        if trans.g.Stabilize? then
          st.(sched := st.sched.(stable := true))
        else 
          assert trans.g.Tick?;
          if TickOk(st.sched, |st.nodes|) then
            st.(sched := st.sched.(
              time := st.sched.time+1, 
              pendingt := st.sched.pendingt + BroadcastTimeout(|st.nodes|, st.sched.time)))
          else
            st
      else
        assert trans.Local?;
        if trans.dest >= |st.nodes| then
          st
        else if trans.l.Noop? then
          st
        else if trans.l.Message? && AsMessageEvent(trans) !in st.sched.pendingm then
          st
        else if trans.l.Timeout? && AsTimeoutEvent(trans) !in st.sched.pendingt then
          st
        else
          var (node, txs) := NextRun(sign, auth, run, st, trans);
          var msgs := TransmitsAsMessages(txs, sign, auth, st.sched.pendingm, st.sched.time, trans.dest);
          st.(
            nodes := st.nodes[trans.dest := node],
            sched := st.sched.(
              pendingm := st.sched.pendingm + msgs,
              donem := st.sched.donem + if trans.l.Message? then {AsMessageEvent(trans)} else {},
              donet := st.sched.donet + if trans.l.Timeout? then {AsTimeoutEvent(trans)} else {}))
  }

  datatype Task<Message> = 
  | TickF
  | StabilizeF
  | MessageF(mevt: MessageEvent<Message>)
  | TimeoutF(tevt: TimeoutEvent)

  ghost predicate FairMessage<Node, Message, Argument, Nondet>(st: State<Node, Message>, trans: Transition<Message, Argument, Nondet>, mevt: MessageEvent<Message>) {
    && trans.Local?
    && trans.l.Message?
    && trans.dest < |st.nodes|
    && mevt == AsMessageEvent(trans)
    && mevt in st.sched.pendingm
    && mevt !in st.sched.donem
  }

  ghost predicate FairTimeout<Node, Message, Argument, Nondet>(st: State<Node, Message>, trans: Transition<Message, Argument, Nondet>, tevt: TimeoutEvent) {
    && trans.Local?
    && trans.l.Timeout?
    && trans.dest < |st.nodes|
    && tevt == AsTimeoutEvent(trans)
    && tevt in st.sched.pendingt
    && tevt !in st.sched.donet
  }

  ghost predicate Fair<Node, Message(!new), Argument, Nondet(!new)>(task: Task<Message>, st: State<Node, Message>, trans: Transition<Message, Argument, Nondet>) {
    if task.MessageF? then
      FairMessage(st, trans, task.mevt)
    else if task.TimeoutF? then
      FairTimeout(st, trans, task.tevt)
    else if task.TickF? then
      trans.Global? && trans.g.Tick? && TickOk(st.sched, |st.nodes|)
    else if task.StabilizeF? then
      trans.Global? && trans.g.Stabilize? && !st.sched.stable
    else
      false
  }

  type T<!Node, !Message, !Argument, !Nondet> = Spec.T<State<Node, Message>, Transition<Message, Argument, Nondet>, Task<Message>>

  ghost function New<Node, Message(!new), Argument, Nondet(!new)>(
    delay: nat,
    sign: Signer<Message, Nondet>,
    prog: API.Program)
    : T
  {
    Spec.T(init := Init(delay, prog.init), next := Next(sign, prog.auth, prog.run), fair := Fair)
  }
}

module NetworkHelper {
  import opened Network
  import Spec = SimpleSpec

  ghost predicate {:opaque} PendingAuth<Message(!new), Nondet>(auth: API.Auth<Message, Nondet>, pendingm: set<MessageEvent<Message>>, evt: MessageEvent<Message>) {
    var subs := auth(evt.msg);
    forall i: nat | i < |subs| :: PendingSource(pendingm, subs[i].0, subs[i].1)
  }

  ghost predicate {:opaque} MessagesPendingAuth<Message(!new), Nondet(!new)>(auth: API.Auth<Message, Nondet>, pendingm: set<MessageEvent<Message>>) {
    forall evt | evt in pendingm :: PendingAuth(auth, pendingm, evt)
  }

  ghost function Invar<Node, Message(!new), Argument, Nondet(!new)>(sign: Signer<Message, Nondet>, auth: API.Auth<Message, Nondet>) : (State<Node, Message>, Transition<Message, Argument, Nondet>) -> bool {
    (st: State<Node, Message>, trans: Transition<Message, Argument, Nondet>) =>
      && MessagesPendingAuth(auth, st.sched.pendingm)

      && (
      if trans.Local? then
        && (!trans.l.Noop? ==> trans.dest < |st.nodes|)
        && (trans.l.Fault? ==> ValidAuth(sign, auth, st.sched.pendingm, trans.l.tx))
        && (trans.l.Message? ==> AsMessageEvent(trans) in st.sched.pendingm)
        && (trans.l.Timeout? ==> AsTimeoutEvent(trans) in st.sched.pendingt)
      else
        && (trans.g.Tick? ==> TickOk(st.sched, |st.nodes|)))
  }

  ghost predicate FairMessage<Node, Message, Argument, Nondet>(st: State<Node, Message>, trans: Transition<Message, Argument, Nondet>, mevt: MessageEvent<Message>) {
    && mevt in st.sched.pendingm
    && mevt !in st.sched.donem
    && mevt.dest < |st.nodes|
    ==>
    && trans.Local?
    && trans.l.Message?
    && mevt == AsMessageEvent(trans)
  }

  ghost predicate FairTimeout<Node, Message, Argument, Nondet>(st: State<Node, Message>, trans: Transition<Message, Argument, Nondet>, tevt: TimeoutEvent) {
    && tevt in st.sched.pendingt
    && tevt !in st.sched.donet
    && tevt.dest < |st.nodes|
    ==>
    && trans.Local?
    && trans.l.Timeout?
    && tevt == AsTimeoutEvent(trans)
  }

  ghost predicate Fair<Node, Message(!new), Argument, Nondet(!new)>(task: Task<Message>, st: State<Node, Message>, trans:  Transition<Message, Argument, Nondet>) {
    if task.MessageF? then
      FairMessage(st, trans, task.mevt)
    else if task.TimeoutF? then
      FairTimeout(st, trans, task.tevt)
    else if task.TickF? then
      trans.Global? && trans.g.Tick?
    else if task.StabilizeF? then
      !st.sched.stable ==> trans.Global? && trans.g.Stabilize?
    else
      false
  }

  type T<!Node, !Message, !Argument, !Nondet> = Spec.T<State<Node, Message>, Transition<Message, Argument, Nondet>, Task<Message>>

  ghost function New<Node, Message(!new), Argument, Nondet(!new)>(
    delay: nat,
    sign: Signer<Message, Nondet>,
    prog: API.Program)
    // auth: API.Auth<Message, Nondet>,
    // init: API.Init<Node>,
    // run: API.Run<Node, Message, Argument, Nondet>)
    : T
  {
    Spec.T(init := Init(delay, prog.init), next := Next(sign, prog.auth, prog.run), invar := Invar(sign, prog.auth), fair := Fair)
  }
}

module NetworkToHelper {
  import API
  import Fn = Function
  import Order
  import Orders
  import Net = Network
  import Net1 = NetworkHelper
  import Inductive = SpecInductive
  import Set
  import TerminalSpec
  import SimpleSpec

  ghost function Interpret<Node, Message(!new), Argument, Nondet(!new)>(
    sign: Net.Signer<Message, Nondet>,
    auth: API.Auth<Message, Nondet>)
    : (Net.State<Node, Message>, Net.Transition<Message, Argument, Nondet>)
    -> (Net.State<Node, Message>, Net.Transition<Message, Argument, Nondet>)
  {
    (st: Net.State<Node, Message>, trans: Net.Transition<Message, Argument, Nondet>) =>
      if !Net1.Invar(sign, auth)(st, trans) then
        (st, Net.Local(0, Net.Noop))
      else
        (st, trans)
  }

  ghost function Invar<Node, Message(!new), Argument, Nondet(!new)>(auth: API.Auth<Message, Nondet>)
    : (Net.State<Node, Message>, Net.Transition<Message, Argument, Nondet>) -> bool
  {
    (st: Net.State<Node, Message>, trans: Net.Transition<Message, Argument, Nondet>) =>
      Net1.MessagesPendingAuth(auth, st.sched.pendingm)
  }

  ghost predicate TimeoutDeliveryPending(sched: Net.Schedule, size: nat, evt: Net.TimeoutEvent)  {
    && Net.TimeoutDeliveryScheduled(sched, size, evt)
    && evt !in sched.donet
  }

  ghost function TimeoutPendingSet(sched: Net.Schedule, size: nat) : set<Net.TimeoutEvent> {
    set evt {:trigger TimeoutDeliveryPending(sched, size, evt)} | evt in sched.pendingt && TimeoutDeliveryPending(sched, size, evt)
  }

  ghost predicate MessageDeliveryPending(sched: Net.Schedule, size: nat, evt: Net.MessageEvent)  {
    && Net.MessageDeliveryScheduled(sched, size, evt)
    && evt !in sched.donem
  }

  ghost function MessagePendingSet(sched: Net.Schedule, size: nat) : set<Net.MessageEvent> {
    set evt {:trigger MessageDeliveryPending(sched, size, evt)} | evt in sched.pendingm && MessageDeliveryPending(sched, size, evt)
  }
  
  ghost function Measure<Node, Message(!new), Argument, Nondet(!new), Carrier(!new)>(
    less: Order.T<Carrier>,
    task: Net.Task<Message>,
    st: Net.State<Node, Message>,
    trans: Net.Transition<Message, Argument, Nondet>,
    mu: Net.Task<Message> -> Carrier)
    : (nat, nat, Carrier)
  {
    if task.StabilizeF? then
      (0, 0, mu(task))
    else if task.MessageF? then
      (0, 0, mu(task))
    else if task.TimeoutF? then
      (0, 0, mu(task))
    else
      assert task.TickF?;
      var tset := TimeoutPendingSet(st.sched, |st.nodes|);
      var mset := MessagePendingSet(st.sched, |st.nodes|);
      if |tset| > 0 then
        (1, |tset|, mu(Net.TimeoutF(Set.Pick(tset))))
      else if |mset| > 0 then
        (0, |mset|, mu(Net.MessageF(Set.Pick(mset))))
      else
        (0, 0, mu(Net.TickF))
  }

  type Refinement<!Node, !Message(!new), !Argument, !Nondet(!new), !Carrier(!new)> = Inductive.Refinement<
    Net.State<Node, Message>,
    Net.Transition<Message, Argument, Nondet>,
    Net.Task<Message>,
    Carrier,
    Net.State<Node, Message>,
    Net.Transition<Message, Argument, Nondet>,
    Net.Task<Message>,
    (nat, nat, Carrier)>

  ghost function New<Node, Message(!new), Argument, Nondet(!new), Carrier(!new)>(sign: Net.Signer<Message, Nondet>, auth: API.Auth<Message, Nondet>) : Refinement {
    Inductive.Refinement(lessf := Orders.NatNatThen, interp := Interpret(sign, auth), measure := Measure, invar := Invar(auth))
  }

  lemma SoundnessLocal2<Node(!new), Message(!new), Argument(!new), Nondet(!new,00), Carrier(!new)>(
    delay: nat,
    sign: Net.Signer<Message, Nondet>,
    prog: API.Program<Node, Message, Argument, Nondet>,
    st: Net.State<Node, Message>,
    st': Net.State<Node, Message>,
    trans: Net.Transition<Message, Argument, Nondet>,
    trans': Net.Transition<Message, Argument, Nondet>)

    ensures Inductive.RefinesLocal2(New<Node, Message, Argument, Nondet, Carrier>(sign, prog.auth), TerminalSpec.Embed(Net.New(delay, sign, prog)), SimpleSpec.Embed(Net1.New(delay, sign, prog)), st, st', trans, trans')
  {
    var ref := New<Node, Message, Argument, Nondet, Carrier>(sign, prog.auth);
    var cspec := TerminalSpec.Embed(Net.New(delay, sign, prog));

    if ref.invar(st, trans) && (st' == cspec.next(st, trans)) {
      assert Net1.MessagesPendingAuth(prog.auth, st.sched.pendingm);

      forall evt | evt in st'.sched.pendingm
        ensures Net1.PendingAuth(prog.auth, st'.sched.pendingm, evt)
      {
        var subs := prog.auth(evt.msg);
        if evt in st.sched.pendingm {
          assert Net1.PendingAuth(prog.auth, st.sched.pendingm, evt) by {
            reveal Net1.MessagesPendingAuth();
          }
          reveal Net1.PendingAuth();

          forall i:nat | i < |subs|
            ensures Net.PendingSource(st'.sched.pendingm, subs[i].0, subs[i].1)
          {
            assert Net.PendingSource(st.sched.pendingm, subs[i].0, subs[i].1);
            var evt :| Net.EventWithMessageFromSource(evt, st.sched.pendingm, subs[i].0, subs[i].1);
            assert Net.EventWithMessageFromSource(evt, st'.sched.pendingm, subs[i].0, subs[i].1);
            assert Net.PendingSource(st'.sched.pendingm, subs[i].0, subs[i].1);
          }

          assert Net1.PendingAuth(prog.auth, st'.sched.pendingm, evt);
        } else {
          forall i: nat | i < |subs|
            ensures Net.PendingSource(st'.sched.pendingm, subs[i].0, subs[i].1)
          {
            if Net.Receivable(trans.l) && Net.Honest(st, trans.dest) {
              var txs := prog.run(st.nodes[trans.dest].v, Net.AsReceive(sign, trans.l)).1;
              var k: nat :| k < |txs| && evt == Net.TransmitToMessage(txs, k, st.sched.time, trans.dest);
              var tx := API.Transmit(dest := txs[k].dest, msg := txs[k].msg);
              assert Net.ValidAuth(sign, prog.auth, st.sched.pendingm, tx);
              assert Net.PendingSource(st.sched.pendingm, subs[i].0, subs[i].1);
            } else {
              assert trans.l.Fault?;
              assert Net.ValidAuth(sign, prog.auth, st.sched.pendingm, trans.l.tx);
              assert Net.PendingSource(st.sched.pendingm, subs[i].0, subs[i].1);
            }
            var evt :| Net.EventWithMessageFromSource(evt, st.sched.pendingm, subs[i].0, subs[i].1);
            assert Net.EventWithMessageFromSource(evt, st'.sched.pendingm, subs[i].0, subs[i].1);
            assert Net.PendingSource(st'.sched.pendingm, subs[i].0, subs[i].1);
          }
          reveal Net1.PendingAuth();
          assert Net1.PendingAuth(prog.auth, st'.sched.pendingm, evt);
        }
      }

      reveal Net1.MessagesPendingAuth();
      assert ref.invar(st', trans');
    }
  }

  ghost function ObtainNondet<Nondet(!new,00)>() : Nondet {
    var presig: Nondet :| true;
    presig
  }

  lemma SoundnessTask<Node(!new), Message(!new), Argument(!new), Nondet(!new,00), Carrier(!new)>(
    delay: nat,
    sign: Net.Signer<Message, Nondet>,
    prog: API.Program<Node, Message, Argument, Nondet>,
    less: Order.T<Carrier>,
    atask: Net.Task<Message>,
    st: Net.State<Node, Message>,
    st': Net.State<Node, Message>,
    trans: Net.Transition<Message, Argument, Nondet>,
    trans': Net.Transition<Message, Argument, Nondet>,
    mu: Net.Task<Message> -> Carrier,
    mu': Net.Task<Message> -> Carrier)

    ensures Inductive.RefinesTask(New<Node, Message, Argument, Nondet, Carrier>(sign, prog.auth), TerminalSpec.Embed(Net.New(delay, sign, prog)), SimpleSpec.Embed(Net1.New(delay, sign, prog)), less, atask, st, st', trans, trans', mu, mu')
  {
    var ref := New<Node, Message, Argument, Nondet, Carrier>(sign, prog.auth);
    var cspec := TerminalSpec.Embed(Net.New(delay, sign, prog));
    var aspec := SimpleSpec.Embed(Net1.New(delay, sign, prog));

    var (ast, atrans) := ref.interp(st, trans);
    var amu := ref.measure(less, atask, st, trans, mu);
    var amu' := ref.measure(less, atask, st', trans', mu');

    if Inductive.LivenessAssumptions(ref, cspec, less, st, st', trans, trans', mu, mu') {
      if atask.StabilizeF? {
        if !st.sched.stable {
          assert Net.Fair<Node, Message, Argument, Nondet>(Net.StabilizeF, st, Net.Global(Net.Stabilize));
        }
      }

      if atask.MessageF? {
        if atask.mevt.dest < |st.nodes| && atask.mevt in st.sched.pendingm && atask.mevt !in st.sched.donem {
          var presig := ObtainNondet<Nondet>();
          assert Net.Fair<Node, Message, Argument, Nondet>(atask, st, Net.Local(atask.mevt.dest, Net.Message(atask.mevt.created, atask.mevt.src, atask.mevt.msg, presig)));
          // assert Net.Fair<Node, Message, Argument, Nondet>(atask, st, Net.Local([], atask.mevt.dest, Net.Message(atask.mevt.created, atask.mevt.src, atask.mevt.msg, atask.mevt.presig)));
        }
      }
      if atask.TimeoutF? {
        if atask.tevt.dest < |st.nodes| && atask.tevt in st.sched.pendingt && atask.tevt !in st.sched.donet {
          assert Net.Fair<Node, Message, Argument, Nondet>(atask, st, Net.Local(atask.tevt.dest, Net.Timeout(atask.tevt.created)));
        }
      }

      if atask.TickF? {
        var tset := TimeoutPendingSet(st.sched, |st.nodes|);
        var tset' := TimeoutPendingSet(st'.sched, |st'.nodes|);
        var mset := MessagePendingSet(st.sched, |st.nodes|);
        var mset' := MessagePendingSet(st'.sched, |st'.nodes|);

        if st.sched.stable && |tset| == 0 && |mset| == 0 {
          forall evt
            ensures Net.MessageDeliveryComplete(st.sched, |st.nodes|, evt)
          {
            if Net.MessageDeliveryScheduled(st.sched, |st.nodes|, evt) {
              if evt !in st.sched.donem {
                assert MessageDeliveryPending(st.sched, |st.nodes|, evt);
                assert evt in mset;
                assert false;
              }
              assert evt in st.sched.donem;
            }
          }
          assert Net.MessageDeliveriesComplete(st.sched, |st.nodes|);

          forall evt
            ensures Net.TimeoutDeliveryComplete(st.sched, |st.nodes|, evt)
          {
            if Net.TimeoutDeliveryScheduled(st.sched, |st.nodes|, evt) {
              if evt !in st.sched.donet {
                assert TimeoutDeliveryPending(st.sched, |st.nodes|, evt);
                assert evt in tset;
                assert false;
              }
              assert evt in st.sched.donet;
            }
          }
          assert Net.TimeoutDeliveriesComplete(st.sched, |st.nodes|);
          assert Net.TickOk(st.sched, |st.nodes|);
        }

        if Net.TickOk(st.sched, |st.nodes|) && cspec.fair(Net.TickF, st, trans) {
          assert Net.Fair<Node, Message, Argument, Nondet>(Net.TickF, st, Net.Global(Net.Tick));
        } else if |tset| > 0 {
          var evt := Set.Pick(tset);
          if tset == tset' {
            assert evt == Set.Pick(tset');

            assert Net.Fair<Node, Message, Argument, Nondet>(Net.TimeoutF(evt), st, Net.Local(evt.dest, Net.Timeout(evt.created)));
            if cspec.fair(Net.TimeoutF(evt), st, trans) {
              assert evt in tset;
              assert evt in st'.sched.donet;
              assert evt !in tset';
              assert false;
            }
          } else {
            assert (trans.Local? && trans.l.Timeout? && tset - {Net.AsTimeoutEvent(trans)} == tset');
          }

        } else if |mset| > 0 {
          var mevt := Set.Pick(mset);
          if mset == mset' {
            assert mevt == Set.Pick(mset');

            var presig := ObtainNondet<Nondet>();
            assert Net.Fair<Node, Message, Argument, Nondet>(Net.MessageF(mevt), st, Net.Local(mevt.dest, Net.Message(mevt.created, mevt.src, mevt.msg, presig)));
            // assert Net.Fair<Node, Message, Argument, Nondet>(Net.MessageF(mevt), st, Net.Local([], mevt.dest, Net.Message(mevt.created, mevt.src, mevt.msg, mevt.presig)));
            if cspec.fair(Net.MessageF(mevt), st, trans) {
              assert mevt in mset;
              assert mevt in st'.sched.donem;
              assert mevt !in mset';
              assert false;
            }

            assert less(mu'(Net.MessageF(mevt)), mu(Net.MessageF(mevt)));

            assert amu.0 == 0;
            assert amu'.0 == 0;
            assert amu.0 == amu'.0;
            assert amu.1 == amu'.1;
            assert amu.2 == mu(Net.MessageF(mevt));
            assert amu'.2 == mu'(Net.MessageF(mevt));

            assert ref.lessf(less)(amu', amu);
          } else {
            assert (trans.Local? && trans.l.Message? && mset - {Net.AsMessageEvent(trans)} == mset');
          }
        } else {
          assert Net.TickOk(st.sched, |st.nodes|);
          assert Net.Fair<Node, Message, Argument, Nondet>(Net.TickF, st, Net.Global(Net.Tick));

          if cspec.fair(Net.TickF, st, trans) {
            assert false;
          } else if less(mu'(Net.TickF), mu(Net.TickF)) {
            assert !(trans.Global? && trans.g.Tick?);
            assert st.sched.pendingt == st'.sched.pendingt;
            if tset' != {} {
              var evt :| evt in tset';
              assert false;
            }
            if mset' != {} {
              var evt :| evt in mset';
              assert false;
            }
            assert |tset'| == |tset|;
            assert |mset'| == |mset|;
            assert ref.lessf(less)(amu', amu);
          }
        }
      }
    }
  }


  lemma Soundness<Node(!new), Message(!new), Argument(!new), Nondet(!new,00), Carrier(!new)>(
    delay: nat,
    sign: Net.Signer<Message, Nondet>,
    prog: API.Program<Node, Message, Argument, Nondet>)
    // auth: API.Auth<Message, Nondet>,
    // init: API.Init<Node>,
    // run: API.Run<Node, Message, Argument, Nondet>)

    ensures Inductive.Refines(
      New<Node, Message, Argument, Nondet, Carrier>(sign, prog.auth),
      TerminalSpec.Embed(Net.New(delay, sign, prog)),
      SimpleSpec.Embed(Net1.New(delay, sign, prog)))
  {
    reveal Inductive.Refines();

    var ref := New<Node, Message, Argument, Nondet, Carrier>(sign, prog.auth);
    var cspec := TerminalSpec.Embed(Net.New(delay, sign, prog));
    var aspec := SimpleSpec.Embed(Net1.New(delay, sign, prog));

    forall st, trans
      ensures Inductive.RefinesLocal(ref, cspec, aspec, st, trans)
    {
      reveal Net1.MessagesPendingAuth();
    }

    forall st, st', trans, trans'
      ensures Inductive.RefinesLocal2(ref, cspec, aspec, st, st', trans, trans')
    {
      SoundnessLocal2<Node, Message, Argument, Nondet, Carrier>(delay, sign, prog, st, st', trans, trans');
    }

    forall less: Order.T<Carrier>, atask: Net.Task<Message>, st: Net.State<Node, Message>, st': Net.State<Node, Message>, trans: Net.Transition<Message, Argument, Nondet>, trans': Net.Transition<Message, Argument, Nondet>, mu: Net.Task<Message> -> Carrier, mu': Net.Task<Message> -> Carrier
      ensures Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu')
    {
      SoundnessTask<Node, Message, Argument, Nondet, Carrier>(delay, sign, prog, less, atask, st, st', trans, trans', mu, mu');
      // var (ast, atrans) := ref.interp(st, trans);
      // var amu := ref.measure(less, atask, st, trans, mu);
      // var amu' := ref.measure(less, atask, st', trans', mu');

      // if Inductive.LivenessAssumptions(ref, cspec, less, st, st', trans, trans', mu, mu') {
      //   if atask.StabilizeF? {
      //     if !st.sched.stable {
      //       assert Net.Fair<Node, Message, Argument, Nondet>(Net.StabilizeF, st, Net.Global(Net.Stabilize));
      //     }
      //   }

      //   if atask.MessageF? {
      //     if atask.mevt.dest < |st.nodes| && atask.mevt in st.sched.pendingm && atask.mevt !in st.sched.donem {
      //       var presig: Nondet :| true;
      //       assert Net.Fair<Node, Message, Argument, Nondet>(atask, st, Net.Local(atask.mevt.dest, Net.Message(atask.mevt.created, atask.mevt.src, atask.mevt.msg, presig)));
      //       // assert Net.Fair<Node, Message, Argument, Nondet>(atask, st, Net.Local([], atask.mevt.dest, Net.Message(atask.mevt.created, atask.mevt.src, atask.mevt.msg, atask.mevt.presig)));
      //     }
      //   }
      //   if atask.TimeoutF? {
      //     if atask.tevt.dest < |st.nodes| && atask.tevt in st.sched.pendingt && atask.tevt !in st.sched.donet {
      //       assert Net.Fair<Node, Message, Argument, Nondet>(atask, st, Net.Local(atask.tevt.dest, Net.Timeout(atask.tevt.created)));
      //     }
      //   }

      //   if atask.TickF? {
      //     var tset := TimeoutPendingSet(st.sched, |st.nodes|);
      //     var tset' := TimeoutPendingSet(st'.sched, |st'.nodes|);
      //     var mset := MessagePendingSet(st.sched, |st.nodes|);
      //     var mset' := MessagePendingSet(st'.sched, |st'.nodes|);

      //     if st.sched.stable && |tset| == 0 && |mset| == 0 {
      //       forall evt
      //         ensures Net.MessageDeliveryComplete(st.sched, |st.nodes|, evt)
      //       {
      //         if Net.MessageDeliveryScheduled(st.sched, |st.nodes|, evt) {
      //           if evt !in st.sched.donem {
      //             assert MessageDeliveryPending(st.sched, |st.nodes|, evt);
      //             assert evt in mset;
      //             assert false;
      //           }
      //           assert evt in st.sched.donem;
      //         }
      //       }
      //       assert Net.MessageDeliveriesComplete(st.sched, |st.nodes|);

      //       forall evt
      //         ensures Net.TimeoutDeliveryComplete(st.sched, |st.nodes|, evt)
      //       {
      //         if Net.TimeoutDeliveryScheduled(st.sched, |st.nodes|, evt) {
      //           if evt !in st.sched.donet {
      //             assert TimeoutDeliveryPending(st.sched, |st.nodes|, evt);
      //             assert evt in tset;
      //             assert false;
      //           }
      //           assert evt in st.sched.donet;
      //         }
      //       }
      //       assert Net.TimeoutDeliveriesComplete(st.sched, |st.nodes|);
      //       assert Net.TickOk(st.sched, |st.nodes|);
      //     }

      //     if Net.TickOk(st.sched, |st.nodes|) && cspec.fair(Net.TickF, st, trans) {
      //       assert Net.Fair<Node, Message, Argument, Nondet>(Net.TickF, st, Net.Global(Net.Tick));
      //     } else if |tset| > 0 {
      //       var evt := Set.Pick(tset);
      //       if tset == tset' {
      //         assert evt == Set.Pick(tset');

      //         assert Net.Fair<Node, Message, Argument, Nondet>(Net.TimeoutF(evt), st, Net.Local(evt.dest, Net.Timeout(evt.created)));
      //         if cspec.fair(Net.TimeoutF(evt), st, trans) {
      //           assert evt in tset;
      //           assert evt in st'.sched.donet;
      //           assert evt !in tset';
      //           assert false;
      //         }
      //       } else {
      //         assert (trans.Local? && trans.l.Timeout? && tset - {Net.AsTimeoutEvent(trans)} == tset');
      //       }

      //     } else if |mset| > 0 {
      //       var mevt := Set.Pick(mset);
      //       if mset == mset' {
      //         assert mevt == Set.Pick(mset');

      //         var presig: Nondet :| true;
      //         assert Net.Fair<Node, Message, Argument, Nondet>(Net.MessageF(mevt), st, Net.Local(mevt.dest, Net.Message(mevt.created, mevt.src, mevt.msg, presig)));
      //         // assert Net.Fair<Node, Message, Argument, Nondet>(Net.MessageF(mevt), st, Net.Local([], mevt.dest, Net.Message(mevt.created, mevt.src, mevt.msg, mevt.presig)));
      //         if cspec.fair(Net.MessageF(mevt), st, trans) {
      //           assert mevt in mset;
      //           assert mevt in st'.sched.donem;
      //           assert mevt !in mset';
      //           assert false;
      //         }

      //         assert less(mu'(Net.MessageF(mevt)), mu(Net.MessageF(mevt)));

      //         assert amu.0 == 0;
      //         assert amu'.0 == 0;
      //         assert amu.0 == amu'.0;
      //         assert amu.1 == amu'.1;
      //         assert amu.2 == mu(Net.MessageF(mevt));
      //         assert amu'.2 == mu'(Net.MessageF(mevt));
              
      //         assert ref.lessf(less)(amu', amu);
      //       } else {
      //         assert (trans.Local? && trans.l.Message? && mset - {Net.AsMessageEvent(trans)} == mset');
      //       }
      //     } else {
      //       assert Net.TickOk(st.sched, |st.nodes|);
      //       assert Net.Fair<Node, Message, Argument, Nondet>(Net.TickF, st, Net.Global(Net.Tick));

      //       if cspec.fair(Net.TickF, st, trans) {
      //         assert false;
      //       } else if less(mu'(Net.TickF), mu(Net.TickF)) {
      //         assert !(trans.Global? && trans.g.Tick?);
      //         assert st.sched.pendingt == st'.sched.pendingt;
      //         if tset' != {} {
      //           var evt :| evt in tset';
      //           assert false;
      //         }
      //         if mset' != {} {
      //           var evt :| evt in mset';
      //           assert false;
      //         }
      //         assert |tset'| == |tset|;
      //         assert |mset'| == |mset|;
      //         assert ref.lessf(less)(amu', amu);
      //       }
      //     }
      //   }
      // }
    }
  }
}

module SimpleNetwork {
  import opened Network
  import opened NetworkHelper
  import Spec = SimpleSpec

  ghost predicate FairTimeout<Node, Message, Argument, Nondet>(st: State<Node, Message>, trans: Transition<Message, Argument, Nondet>, tevt: TimeoutEvent) {
    // && tevt in st.sched.pendingt
    && tevt !in st.sched.donet
    && tevt.dest < |st.nodes|
    ==>
    && trans.Local?
    && trans.l.Timeout?
    && tevt == AsTimeoutEvent(trans)
  }
  
  ghost predicate Fair<Node, Message(!new), Argument, Nondet(!new)>(task: Task<Message>, st: State<Node, Message>, trans:  Transition<Message, Argument, Nondet>) {
    if task.MessageF? then
      NetworkHelper.FairMessage(st, trans, task.mevt)
    else if task.TimeoutF? then
      FairTimeout(st, trans, task.tevt)
    else if task.TickF? then
      trans.Global? && trans.g.Tick?
    else if task.StabilizeF? then
      !st.sched.stable ==> trans.Global? && trans.g.Stabilize?
    else
      false
  }

  type T<!Node, !Message, !Argument, !Nondet> = Spec.T<State<Node, Message>, Transition<Message, Argument, Nondet>, Task<Message>>

  ghost function New<Node, Message(!new), Argument, Nondet(!new)>(
    delay: nat,
    sign: Signer<Message, Nondet>,
    prog: API.Program)
    // auth: API.Auth<Message, Nondet>,
    // init: API.Init<Node>,
    // run: API.Run<Node, Message, Argument, Nondet>)
    : T
  {
    Spec.T(init := Init(delay, prog.init), next := Next(sign, prog.auth, prog.run), invar := Invar(sign, prog.auth), fair := Fair)
  }
}

module NetworkToSimple {
  import Fn = Function
  import API
  import Order
  import Orders
  import Net = Network
  import Net1 = NetworkHelper
  import Net2 = SimpleNetwork

  import Abstraction = SimpleSpecAbstraction
  import Inductive = SimpleInductive

  type Refinement<!Node(!new), !Message(!new), !Argument(!new), !Nondet(!new), !Carrier(!new)> = Inductive.Refinement<
    Net.State<Node, Message>,
    Net.Transition<Message, Argument, Nondet>,
    Net.Task<Message>,
    Carrier,
    Net.State<Node, Message>,
    Net.Transition<Message, Argument, Nondet>,
    Net.Task<Message>,
    (nat, Carrier)>

  ghost function Measure<Node, Message(!new), Argument, Nondet(!new), Carrier(!new)>(
    less: Order.T<Carrier>,
    task: Net.Task<Message>,
    st: Net.State<Node, Message>,
    trans: Net.Transition<Message, Argument, Nondet>,
    mu: Net.Task<Message> -> Carrier)
    : (nat, Carrier)
  {
    if task.StabilizeF? then
      (0, mu(task))
    else if task.MessageF? then
      (0, mu(task))
    else if task.TickF? then
      (0, mu(task))
    else
      assert task.TimeoutF?;
      var pending := st.sched.time < 1 + task.tevt.created;
      if pending then
        (1 + task.tevt.created - st.sched.time, mu(Net.TickF))
      else
        (0, mu(task))
  }

  ghost predicate TimeoutScheduled(st: Net.State, evt: Net.TimeoutEvent) {
    evt.dest < |st.nodes| && st.sched.time > evt.created ==> evt in st.sched.pendingt
  }

  ghost predicate Invar(st: Net.State) {
    forall evt :: TimeoutScheduled(st, evt)
  }

  ghost function New<Node(!new), Message(!new), Argument(!new), Nondet(!new), Carrier(!new)>() : Refinement {
    Inductive.Refinement(lessf := Orders.NatThen, interp := Abstraction.T(st := Fn.Identity, trans := Fn.Identity), measure := Measure, invar := Invar)
  }

  lemma Soundness<Node(!new), Message(!new), Argument(!new), Nondet(!new), Carrier(!new)>(
    delay: nat,
    sign: Net.Signer<Message, Nondet>,
    prog: API.Program<Node, Message, Argument, Nondet>)
    // auth: API.Auth<Message, Nondet>,
    // init: API.Init<Node>,
    // run: API.Run<Node, Message, Argument, Nondet>)

    ensures Inductive.Refines(
      New<Node, Message, Argument, Nondet, Carrier>(),
      Net1.New(delay, sign, prog),
      Net2.New(delay, sign, prog))
  {
    reveal Inductive.Refines();

    var ref := New<Node, Message, Argument, Nondet, Carrier>();
    var cspec := Net1.New(delay, sign, prog);
    var aspec := Net2.New(delay, sign, prog);

    assert (forall less :: Order.WellFounded(less) ==> Order.WellFounded(ref.lessf(less)));
    assert (forall st :: Inductive.RefinesInit(Inductive.SafeCore(ref), cspec, aspec, st));

    forall st, trans
      ensures Inductive.RefinesLocal(Inductive.SafeCore(ref), cspec, aspec, st, trans)
    {
      var st' := cspec.next(st, trans);
      if ref.invar(st) && cspec.invar(st, trans) {
        forall evt
          ensures TimeoutScheduled(st', evt)
        {
          assert TimeoutScheduled(st, evt);
        }
      }
    }

    forall less, atask, st, st', trans, trans', mu, mu'
      ensures Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu')
    {
      var goal := Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu');
      if Inductive.LivenessAssumptions(ref, cspec, less, st, st', trans, trans', mu, mu') {
        if atask.TimeoutF? {
          var pending := st.sched.time > atask.tevt.created;
          if pending {
            assert TimeoutScheduled(st, atask.tevt);
          }
        }
      }
    }
  }
}

module NetworkProtocolTranslation {
  import API
  import Fn = Function
  import Codec
  import Order
  import Orders
  import Reimplement
  import Set
  import Net = Network
  import NetH = NetworkHelper
  import NetS = SimpleNetwork
  import Inductive = SimpleInductive
  import Abstraction = SimpleSpecAbstraction

  // type Signer<!Message, !Nondet> = (nat, Message, Nondet) -> Nondet
  // ghost function SignerWithCodec<Message, Nondet>(codec: Codec.Codec<Message>, sign: Net.Signer<Message, Nondet>) : Net.Signer<seq<Codec.byte>, Nondet> {
  //   (src: nat, msgdata: seq<Codec.byte>, nondet: Nondet) => sign(src, codec.dec(msgdata).0, nondet)
  // }

  ghost function SignerWithCodec<Message, Nondet>(codec: Codec.Codec<Message>, sign: Net.Signer<seq<Codec.byte>, Nondet>) : Net.Signer<Message, Nondet> {
    (src: nat, msg: Message, nondet: Nondet) => sign(src, codec.enc(msg), nondet)
  }

  function EncodeMessageEvent<Message>(codec: Codec.Codec<Message>, mevt: Net.MessageEvent<Message>) : Net.MessageEvent<seq<Codec.byte>> {
    Net.MessageEvent(created := mevt.created, dest := mevt.dest, src := mevt.src, msg := codec.enc(mevt.msg))
  }

  function EncodeMessages<Message(==)>(codec: Codec.Codec<Message>, msgs: set<Net.MessageEvent<Message>>) : set<Net.MessageEvent<seq<Codec.byte>>> {
    set msg | msg in msgs :: EncodeMessageEvent(codec, msg)
  }

  function DecodeMessageEvent<Message>(codec: Codec.Codec<Message>, mevt: Net.MessageEvent<seq<Codec.byte>>) : Net.MessageEvent<Message> {
    Net.MessageEvent(created := mevt.created, dest := mevt.dest, src := mevt.src, msg := codec.dec(mevt.msg).0)
  }

  function DecodeMessages<Message(==)>(codec: Codec.Codec<Message>, msgs: set<Net.MessageEvent<seq<Codec.byte>>>) : set<Net.MessageEvent<Message>> {
    set msg | msg in msgs :: DecodeMessageEvent(codec, msg)
  }

  function DecodeCanonicalMessages<Message(==)>(codec: Codec.Codec<Message>, msgs: set<Net.MessageEvent<seq<Codec.byte>>>) : set<Net.MessageEvent<Message>> {
    set msg | msg in msgs && Codec.Canonical(codec, msg.msg) :: DecodeMessageEvent(codec, msg)
  }

  function InterpretSchedule<Message>(codec: Codec.Codec<Message>, sched: Net.Schedule<seq<Codec.byte>>) : Net.Schedule<Message> {
    Net.Schedule(
      delay := sched.delay,
      time := sched.time,
      stable := sched.stable,
      pendingm := DecodeCanonicalMessages(codec, sched.pendingm),
      pendingt := sched.pendingt,
      donem := DecodeCanonicalMessages(codec, sched.donem),
      donet := sched.donet)
  }

  function InterpretState<Node, Message>(codec: Codec.Codec<Message>) : Net.State<Node, seq<Codec.byte>> -> Net.State<Node, Message> {
    (st: Net.State<Node, seq<Codec.byte>>) => Net.State(sched := InterpretSchedule(codec, st.sched), nodes := st.nodes)
  }

  type RefinementT<!Node(!new), !Message(!new), !Argument(!new), !Nondet(!new), !Carrier(!new)> = Inductive.Refinement<
    Net.State<Node, seq<Codec.byte>>,
    Net.Transition<seq<Codec.byte>, Argument, Nondet>,
    Net.Task<seq<Codec.byte>>,
    Carrier,
    Net.State<Node, Message>,
    Net.Transition<Message, Argument, Nondet>,
    Net.Task<Message>,
    (nat, Carrier)>

  ghost function InterpretLocal<Message, Argument, Nondet>(codec: Codec.Codec<Message>, local: Net.LocalTransition<seq<Codec.byte>, Argument, Nondet>) : Net.LocalTransition<Message, Argument, Nondet> {
    if local.Noop? then
      Net.Noop
    else if local.Fault? then
      if Codec.Canonical(codec, local.tx.msg) then
        var tx := API.Transmit(local.tx.dest, codec.dec(local.tx.msg).0);
        Net.Fault(tx)
      else
        Net.Noop
    else if local.Call? then
      Net.Call(local.arg)
    else if local.Timeout? then
      Net.Timeout(local.time)
    else
      assert local.Message?;
      if Codec.Canonical(codec, local.msg) then
        Net.Message(local.created, local.src, codec.dec(local.msg).0, local.presig)
      else
        Net.Noop
  }
    
  ghost function InterpretTransition<Message, Argument, Nondet>(codec: Codec.Codec<Message>) : Net.Transition<seq<Codec.byte>, Argument, Nondet> -> Net.Transition<Message, Argument, Nondet> {
    (trans: Net.Transition<seq<Codec.byte>, Argument, Nondet>) =>
      if trans.Global? then
        Net.Global(trans.g)
      else
        assert trans.Local?;
        Net.Local(trans.dest, InterpretLocal(codec, trans.l))
  }

  ghost function Interpret<Node, Message, Argument, Nondet>(codec: Codec.Codec<Message>)
    : Abstraction.T<Net.State<Node, seq<Codec.byte>>, Net.Transition<seq<Codec.byte>, Argument, Nondet>, Net.State<Node, Message>, Net.Transition<Message, Argument, Nondet>>
  {
    Abstraction.T(st := InterpretState(codec), trans := InterpretTransition(codec))
  }

  function InterpretTask<Message>(codec: Codec.Codec<Message>, task: Net.Task<Message>) : Net.Task<seq<Codec.byte>> {
    if task.StabilizeF? then
      Net.StabilizeF
    else if task.TickF? then
      Net.TickF
    else if task.TimeoutF? then
      Net.TimeoutF(task.tevt)
    else
      // note: branch unreachable from above (must expansively look for any possible preimage encoding)
      assert task.MessageF?;
      Net.MessageF(EncodeMessageEvent(codec, task.mevt))
  }

  ghost function PreimageMessageTasks<Node, Message(!new)>(codec: Codec.Codec<Message>, st: Net.State<Node, seq<Codec.byte>>, mevt: Net.MessageEvent<Message>) : set<Net.MessageEvent<seq<Codec.byte>>> {
    set cmevt | cmevt in st.sched.pendingm && cmevt.created == mevt.created && Codec.Canonical(codec, cmevt.msg) && DecodeMessageEvent(codec, cmevt) == mevt
  }

  ghost function Measure<Node, Message(!new), Argument, Nondet(!new), Carrier(!new)>(codec: Codec.Codec<Message>) :
    (Order.T<Carrier>, Net.Task<Message>, Net.State<Node, seq<Codec.byte>>, Net.Transition<seq<Codec.byte>, Argument, Nondet>, Net.Task<seq<Codec.byte>> -> Carrier) -> (nat, Carrier)
  {
    (less: Order.T<Carrier>, task: Net.Task<Message>, st: Net.State<Node, seq<Codec.byte>>, trans: Net.Transition<seq<Codec.byte>, Argument, Nondet>, mu: Net.Task<seq<Codec.byte>> -> Carrier) =>
      if !task.MessageF? then
        (0, mu(InterpretTask(codec, task)))
      else
        var pre := PreimageMessageTasks(codec, st, task.mevt);
        if pre == {} then
          // irrelevant
          (0, mu(Net.StabilizeF))
        else
          if st.sched.time <= task.mevt.created then
            // note: will always be =; <= used to simplify proof
            (1 + task.mevt.created - st.sched.time, mu(Net.TickF))
          else
            (0, mu(Net.MessageF(Set.Pick(pre))))
          
  }

  predicate {:opaque} PendingCanonicallyEncoded<Message(==)>(codec: Codec.Codec<Message>, pendingm: set<Net.MessageEvent<seq<Codec.byte>>>) {
    forall evt | evt in pendingm :: Codec.Canonical(codec, evt.msg)
  }

  ghost function Invar<Node, Message>(codec: Codec.Codec<Message>) : Net.State<Node, seq<Codec.byte>> -> bool {
    (st: Net.State<Node, seq<Codec.byte>>) => true
      // && PendingCanonicallyEncoded(codec, st.sched.pendingm)
  }

  ghost function New<Node(!new), Message(!new), Argument(!new), Nondet(!new), Carrier(!new)>(codec: Codec.Codec<Message>) : RefinementT {
    Inductive.Refinement(lessf := Orders.NatThen, interp := Interpret(codec), measure := Measure(codec), invar := Invar(codec))
  }

  ghost predicate Refines<Node(!new), Message(!new), Argument(!new), Nondet(!new,00), Carrier(!new)>(
    delay: nat,
    sign: Net.Signer<seq<Codec.byte>, Nondet>,
    prog: API.Program<Node, Message, Argument, Nondet>,
    codec: Codec.Codec<Message>)
  {
    Inductive.Refines(
      New<Node, Message, Argument, Nondet, Carrier>(codec),
      NetS.New<Node, seq<Codec.byte>, Argument, Nondet>(delay, sign, API.ProgramWithCodec(codec, prog)),
      NetS.New<Node, Message, Argument, Nondet>(delay, SignerWithCodec(codec, sign), prog))
  }

  lemma SoundnessNext<Node(!new), Message(!new), Argument(!new), Nondet(!new), Carrier(!new)>(
    delay: nat,
    sign: Net.Signer<seq<Codec.byte>, Nondet>,
    prog: API.Program<Node, Message, Argument, Nondet>,
    codec: Codec.Codec<Message>,
    st: Net.State<Node, seq<Codec.byte>>,
    trans: Net.Transition<seq<Codec.byte>, Argument, Nondet>)

    requires New<Node, Message, Argument, Nondet, Carrier>(codec).invar(st)
    requires NetS.New(delay, sign, API.ProgramWithCodec(codec, prog)).invar(st, trans)
    ensures New<Node, Message, Argument, Nondet, Carrier>(codec).invar(NetS.New(delay, sign, API.ProgramWithCodec(codec, prog)).next(st, trans))
  {
    var ref := New<Node, Message, Argument, Nondet, Carrier>(codec);
    var cspec := NetS.New<Node, seq<Codec.byte>, Argument, Nondet>(delay, sign, API.ProgramWithCodec(codec, prog));
    var aspec := NetS.New<Node, Message, Argument, Nondet>(delay, SignerWithCodec(codec, sign), prog);

    var st' := cspec.next(st, trans);

    assert cspec.invar(st, trans);
    assert ref.invar(st);

    // assert PendingCanonicallyEncoded(codec, st.sched.pendingm);
    // forall evt | evt in st'.sched.pendingm
    //   ensures Codec.Canonical(codec, evt.msg)
    // {
    //   if evt in st.sched.pendingm {
    //     assert Codec.Canonical(codec, evt.msg) by {
    //       reveal PendingCanonicallyEncoded();
    //     }
    //   } else {
    //     if trans.Global? {
    //       assert false;
    //     } else if trans.l.Noop? {
    //       assert false;
    //     } else {
    //       if trans.l.Fault? {
    //         assert Codec.Canonical(codec, evt.msg);
    //       } else {
    //         assert Codec.Canonical(codec, evt.msg);
    //       }
    //     }
    //   }
    // }
    // assert PendingCanonicallyEncoded(codec, st'.sched.pendingm) by {
    //   reveal PendingCanonicallyEncoded();
    // }

    assert ref.invar(st');
  }


  lemma SoundnessCompat<Node(!new), Message(!new), Argument(!new), Nondet(!new), Carrier(!new)>(
    delay: nat,
    sign: Net.Signer<seq<Codec.byte>, Nondet>,
    prog: API.Program<Node, Message, Argument, Nondet>,
    codec: Codec.Codec<Message>,
    st: Net.State<Node, seq<Codec.byte>>,
    trans: Net.Transition<seq<Codec.byte>, Argument, Nondet>)

    requires Codec.Lossless(codec)
    requires New<Node, Message, Argument, Nondet, Carrier>(codec).invar(st)
    requires NetS.New(delay, sign, API.ProgramWithCodec(codec, prog)).invar(st, trans)
    requires NetS.New(delay, SignerWithCodec(codec, sign), prog).invar(InterpretState(codec)(st), InterpretTransition(codec)(trans))
    ensures InterpretState(codec)(NetS.New(delay, sign, API.ProgramWithCodec(codec, prog)).next(st, trans)) == NetS.New(delay, SignerWithCodec(codec, sign), prog).next(InterpretState(codec)(st), InterpretTransition(codec)(trans))
  {
    var ref := New<Node, Message, Argument, Nondet, Carrier>(codec);
    var cspec := NetS.New<Node, seq<Codec.byte>, Argument, Nondet>(delay, sign, API.ProgramWithCodec(codec, prog));
    var aspec := NetS.New<Node, Message, Argument, Nondet>(delay, SignerWithCodec(codec, sign), prog);

    var st' := cspec.next(st, trans);
    var ast := ref.interp.st(st);
    var ast' := ref.interp.st(st');
    var atrans := ref.interp.trans(trans);

    if trans.Global? {
      assert aspec.next(ast, atrans) == ast';
    } else {
      if trans.l.Noop? {
        assert aspec.next(ast, atrans) == ast';
      } else if trans.l.Fault? {
        if Codec.Canonical(codec, trans.l.tx.msg) && !Net.Honest(st, trans.dest) {
          assert Net.TransmitToMessage([trans.l.tx], 0, st.sched.time, trans.dest) in st'.sched.pendingm;
          assert Net.TransmitToMessage([atrans.l.tx], 0, st.sched.time, trans.dest) in aspec.next(ast, atrans).sched.pendingm;
          // assert Net.TransmitToMessage([atrans.l.tx], 0, st.sched.time, trans.dest) in ast'.sched.pendingm;
          assert aspec.next(ast, atrans).sched.pendingm == ast'.sched.pendingm;
        } else {
          assert aspec.next(ast, atrans).sched.pendingm == ast'.sched.pendingm;
        }
        assert aspec.next(ast, atrans) == ast';
      } else {
        assert Net.Receivable(trans.l);
        if Net.Honest(st, trans.dest) {
          var node := st.nodes[trans.dest].v;
          var cprog := API.ProgramWithCodec(codec, prog);
          var csign := SignerWithCodec(codec, sign);
          if !trans.l.Message? || Codec.Canonical(codec, trans.l.msg) {
            var ltxs := prog.run(node, Net.AsReceive(csign, atrans.l)).1;
            var rtxs := cprog.run(node, Net.AsReceive(sign, trans.l)).1;

            var lhs := Net.TransmitsAsMessages(ltxs, csign, prog.auth, ast.sched.pendingm, ast.sched.time, atrans.dest);
            var rhs0 := Net.TransmitsAsMessages(rtxs, sign, cprog.auth, st.sched.pendingm, st.sched.time, trans.dest);
            var rhs := DecodeCanonicalMessages(codec, rhs0);

            assert aspec.next(ast, atrans).sched.pendingm == ast.sched.pendingm + lhs;

            assert st'.sched.pendingm == st.sched.pendingm + rhs0;
            assert ast'.sched.pendingm == ast.sched.pendingm + rhs;

            forall msg | msg in rhs
              ensures msg in lhs
            {
              var msgx :| msgx in rhs0 && Codec.Canonical(codec, msgx.msg) && msg == DecodeMessageEvent(codec, msgx);
              var i: nat :| i < |rtxs| && Net.ValidAuth(sign, cprog.auth, st.sched.pendingm, rtxs[i]) && msgx == Net.TransmitToMessage(rtxs, i, st.sched.time, trans.dest);

              assert i < |ltxs|;

              assert codec.dec(msgx.msg).0 == msg.msg;
              assert codec.enc(ltxs[i].msg) == rtxs[i].msg;
              assert codec.dec(codec.enc(ltxs[i].msg)).0 == ltxs[i].msg by {
                reveal Codec.Lossless();
                assert Codec.LosslessFor(codec, ltxs[i].msg, []);
                assert rtxs[i].msg + [] == rtxs[i].msg;
              }
              assert ltxs[i].msg == codec.dec(rtxs[i].msg).0;

              WireValidAuth(sign, csign, prog, cprog, codec, st, ast, rtxs[i], ltxs[i]);
              assert Net.ValidAuth(csign, prog.auth, ast.sched.pendingm, ltxs[i]);


              assert DecodeMessageEvent(codec, msgx) == Net.TransmitToMessage(ltxs, i, ast.sched.time, atrans.dest);
            }

            forall msg | msg in lhs
              ensures msg in rhs
            {
              var i: nat :| i < |ltxs| && Net.ValidAuth(csign, prog.auth, ast.sched.pendingm, ltxs[i]) && msg == Net.TransmitToMessage(ltxs, i, ast.sched.time, atrans.dest);
              assert i < |rtxs|;

              var msgx := Net.TransmitToMessage(rtxs, i, st.sched.time, trans.dest);
              assert msgx.msg == codec.enc(msg.msg);
              assert codec.dec(msgx.msg).0 == msg.msg by {
                reveal Codec.Lossless();
                assert Codec.LosslessFor(codec, msg.msg, []);
                assert msgx.msg + [] == msgx.msg;
              }
              assert codec.enc(codec.dec(msgx.msg).0) == msgx.msg;
              assert Codec.Canonical(codec, msgx.msg);

              var subs := prog.auth(ltxs[i].msg);
              var csubs := cprog.auth(rtxs[i].msg);
              forall j:nat | j < |csubs|
                ensures Net.Verify(sign, csubs[j].0, csubs[j].1, csubs[j].2)
                ensures Net.PendingSource(st.sched.pendingm, csubs[j].0, csubs[j].1)
              {
                assert Net.Verify(csign, subs[j].0, subs[j].1, subs[j].2);
                assert Net.PendingSource(ast.sched.pendingm, subs[j].0, subs[j].1);

                var evt :| Net.EventWithMessageFromSource(evt, ast.sched.pendingm, subs[j].0, subs[j].1);
                assert Net.EventWithMessageFromSource(EncodeMessageEvent(codec, evt), st.sched.pendingm, csubs[j].0, csubs[j].1);
              }
              assert Net.ValidAuth(sign, cprog.auth, st.sched.pendingm, rtxs[i]);
              assert msgx in rhs0;
              assert msg == DecodeMessageEvent(codec, msgx);
            }

            assert lhs <= rhs;
            assert rhs <= lhs;

            assert lhs == rhs;

            assert aspec.next(ast, atrans).sched.pendingm == ast'.sched.pendingm;
          } else {
            assert aspec.next(ast, atrans).sched.pendingm == ast'.sched.pendingm;
          }


          assert aspec.next(ast, atrans).sched.pendingm == ast'.sched.pendingm;
          assert aspec.next(ast, atrans) == ast';
        } else {
          assert aspec.next(ast, atrans) == ast';
        }
      }

      if trans.l.Noop? {
        assert aspec.next(ast, atrans) == ast';
      } else if trans.l.Fault? {
        assert aspec.next(ast, atrans).sched.pendingm == ast'.sched.pendingm;
        assert aspec.next(ast, atrans) == ast';
      } else if trans.l.Call? {
        assert aspec.next(ast, atrans).sched.pendingm == ast'.sched.pendingm;
        assert aspec.next(ast, atrans) == ast';
      } else if trans.l.Timeout? {
        assert aspec.next(ast, atrans).sched.pendingm == ast'.sched.pendingm;
        assert aspec.next(ast, atrans) == ast';
      } else {
        assert trans.l.Message?;
        assert aspec.next(ast, atrans).sched.pendingm == ast'.sched.pendingm;
        assert aspec.next(ast, atrans).nodes == ast'.nodes;
        assert aspec.next(ast, atrans) == ast';
      }
    }
  }

  lemma WireValidAuth<Node(!new), Message(!new), Argument(!new), Nondet(!new)>(
    sign: Net.Signer<seq<Codec.byte>, Nondet>,
    csign: Net.Signer<Message, Nondet>,
    prog: API.Program<Node, Message, Argument, Nondet>,
    cprog: API.Program<Node, seq<Codec.byte>, Argument, Nondet>,
    codec: Codec.Codec<Message>,
    st: Net.State<Node, seq<Codec.byte>>,
    ast: Net.State<Node, Message>,
    tx: API.Transmit<seq<Codec.byte>>,
    ctx: API.Transmit<Message>)

    requires Codec.Lossless(codec)

    requires ast == InterpretState(codec)(st)

    requires cprog == API.ProgramWithCodec(codec, prog)
    requires csign == SignerWithCodec(codec, sign)

    requires tx.dest == ctx.dest
    requires tx.msg == codec.enc(ctx.msg)

    requires Net.ValidAuth(sign, cprog.auth, st.sched.pendingm, tx)
    ensures Net.ValidAuth(csign, prog.auth, ast.sched.pendingm, ctx)
  {
    var subs := prog.auth(ctx.msg);
    var csubs := cprog.auth(tx.msg);

    assert codec.dec(codec.enc(ctx.msg)).0 == ctx.msg by {
      reveal Codec.Lossless();
      assert Codec.LosslessFor(codec, ctx.msg, []);
      assert tx.msg + [] == tx.msg;
    }

    forall j: nat | j < |subs|
      ensures Net.Verify(csign, subs[j].0, subs[j].1, subs[j].2)
      ensures Net.PendingSource(ast.sched.pendingm, subs[j].0, subs[j].1)
    {
      assert Net.Verify(sign, csubs[j].0, csubs[j].1, csubs[j].2);

      var nondet :| csubs[j].2 == sign(csubs[j].0, csubs[j].1, nondet);
      assert subs[j].2 == csign(subs[j].0, subs[j].1, nondet);

      assert Net.PendingSource(st.sched.pendingm, csubs[j].0, csubs[j].1);

      var evt :| Net.EventWithMessageFromSource(evt, st.sched.pendingm, csubs[j].0, csubs[j].1);

      assert codec.dec(codec.enc(subs[j].1)).0 == subs[j].1 by {
        reveal Codec.Lossless();
        assert Codec.LosslessFor(codec, subs[j].1, []);
        assert csubs[j].1 + [] == csubs[j].1;
      }

      assert evt.msg == csubs[j].1;
      assert Codec.Canonical(codec, evt.msg);

      assert csubs[j].1 == codec.enc(subs[j].1);
      assert DecodeMessageEvent(codec, evt).msg == codec.dec(codec.enc(subs[j].1)).0;
      assert DecodeMessageEvent(codec, evt).msg == subs[j].1;
      assert Net.EventWithMessageFromSource(DecodeMessageEvent(codec, evt), ast.sched.pendingm, subs[j].0, subs[j].1);
    }
  }
  

  lemma SoundnessInvar<Node(!new), Message(!new), Argument(!new), Nondet(!new), Carrier(!new)>(
    delay: nat,
    sign: Net.Signer<seq<Codec.byte>, Nondet>,
    prog: API.Program<Node, Message, Argument, Nondet>,
    codec: Codec.Codec<Message>,
    st: Net.State<Node, seq<Codec.byte>>,
    trans: Net.Transition<seq<Codec.byte>, Argument, Nondet>)

    requires Codec.Lossless(codec)
    requires New<Node, Message, Argument, Nondet, Carrier>(codec).invar(st)
    requires NetS.New(delay, sign, API.ProgramWithCodec(codec, prog)).invar(st, trans)
    ensures NetS.New(delay, SignerWithCodec(codec, sign), prog).invar(InterpretState(codec)(st), InterpretTransition(codec)(trans))
  {
    var ref := New<Node, Message, Argument, Nondet, Carrier>(codec);
    var cspec := NetS.New<Node, seq<Codec.byte>, Argument, Nondet>(delay, sign, API.ProgramWithCodec(codec, prog));
    var aspec := NetS.New<Node, Message, Argument, Nondet>(delay, SignerWithCodec(codec, sign), prog);

    var ast := ref.interp.st(st);
    var atrans := ref.interp.trans(trans);

    var cprog := API.ProgramWithCodec(codec, prog);
    var csign := SignerWithCodec(codec, sign);

    forall evt | evt in ast.sched.pendingm
      ensures NetH.PendingAuth(prog.auth, ast.sched.pendingm, evt)
    {
      assert EncodeMessageEvent(codec, evt) in st.sched.pendingm;
      
      assert NetH.PendingAuth(cprog.auth, st.sched.pendingm, EncodeMessageEvent(codec, evt)) by {
        reveal NetH.MessagesPendingAuth();
      }
      assert EncodeMessageEvent(codec, evt).msg == codec.enc(evt.msg);

      var subs := prog.auth(evt.msg);
      var csubs := cprog.auth(codec.enc(evt.msg));
      forall i: nat | i < |subs|
        ensures Net.PendingSource(ast.sched.pendingm, subs[i].0, subs[i].1)
      {
        assert Net.PendingSource(st.sched.pendingm, csubs[i].0, csubs[i].1) by {
          reveal NetH.PendingAuth();
        }

        var evt :| Net.EventWithMessageFromSource(evt, st.sched.pendingm, csubs[i].0, csubs[i].1);

        assert codec.dec(codec.enc(subs[i].1)).0 == subs[i].1 by {
          reveal Codec.Lossless();
          assert Codec.LosslessFor(codec, subs[i].1, []);
          assert csubs[i].1 + [] == csubs[i].1;
        }

        assert evt.msg == csubs[i].1;
        assert Codec.Canonical(codec, evt.msg);

        assert csubs[i].1 == codec.enc(subs[i].1);
        assert DecodeMessageEvent(codec, evt).msg == codec.dec(codec.enc(subs[i].1)).0;
        assert DecodeMessageEvent(codec, evt).msg == subs[i].1;
        assert Net.EventWithMessageFromSource(DecodeMessageEvent(codec, evt), ast.sched.pendingm, subs[i].0, subs[i].1);
      }
      reveal NetH.PendingAuth();
    }
    assert NetH.MessagesPendingAuth(prog.auth, ast.sched.pendingm) by {
      reveal NetH.MessagesPendingAuth();
    }

    if atrans.Local? {
      if atrans.l.Fault? {
        var cprog := API.ProgramWithCodec(codec, prog);
        var csign := SignerWithCodec(codec, sign);
        assert Net.ValidAuth(sign, cprog.auth, st.sched.pendingm, trans.l.tx);
        WireValidAuth(sign, csign, prog, cprog, codec, st, ast, trans.l.tx, atrans.l.tx);
        assert Net.ValidAuth(csign, prog.auth, ast.sched.pendingm, atrans.l.tx);
        assert aspec.invar(ast, atrans);
      } else if atrans.l.Message? {
        assert aspec.invar(ast, atrans);
      } else if atrans.l.Timeout? {
        assert aspec.invar(ast, atrans);
      } else {
        assert aspec.invar(ast, atrans);
      }
    } else {
      if atrans.g.Tick? {
        assert Net.TickOk(st.sched, |st.nodes|);
        if ast.sched.stable {
          forall evt
            ensures Net.MessageDeliveryComplete(ast.sched, |ast.nodes|, evt)
          {
            assert Net.MessageDeliveryComplete(st.sched, |st.nodes|, EncodeMessageEvent(codec, evt));
          }
          assert Net.MessageDeliveriesComplete(ast.sched, |ast.nodes|);
          forall evt
            ensures Net.TimeoutDeliveryComplete(ast.sched, |ast.nodes|, evt)
          {
            assert Net.TimeoutDeliveryComplete(st.sched, |st.nodes|, evt);
          }
          assert Net.TimeoutDeliveriesComplete(ast.sched, |ast.nodes|);
          assert Net.TickOk(ast.sched, |ast.nodes|);
        }
      }
      assert aspec.invar(ast, atrans);
    }
  }

  lemma Soundness<Node(!new), Message(!new), Argument(!new), Nondet(!new,00), Carrier(!new)>(
    delay: nat,
    sign: Net.Signer<seq<Codec.byte>, Nondet>,
    prog: API.Program<Node, Message, Argument, Nondet>,
    codec: Codec.Codec<Message>)

    requires Codec.Lossless(codec)
    ensures Refines<Node, Message, Argument, Nondet, Carrier>(delay, sign, prog, codec)
  {
    reveal Inductive.Refines();

    var ref := New<Node, Message, Argument, Nondet, Carrier>(codec);
    var cspec := NetS.New<Node, seq<Codec.byte>, Argument, Nondet>(delay, sign, API.ProgramWithCodec(codec, prog));
    var aspec := NetS.New<Node, Message, Argument, Nondet>(delay, SignerWithCodec(codec, sign), prog);

    assert (forall less :: Order.WellFounded(less) ==> Order.WellFounded(ref.lessf(less)));
    assert (forall st :: Inductive.RefinesInit(Inductive.SafeCore(ref), cspec, aspec, st)) by {
      reveal PendingCanonicallyEncoded();
    }

    forall st, trans
      ensures Inductive.RefinesLocal(Inductive.SafeCore(ref), cspec, aspec, st, trans)
    {
      if cspec.invar(st, trans) && ref.invar(st) {
        SoundnessNext<Node, Message, Argument, Nondet, Carrier>(delay, sign, prog, codec, st, trans);
        SoundnessInvar<Node, Message, Argument, Nondet, Carrier>(delay, sign, prog, codec, st, trans);
        SoundnessCompat<Node, Message, Argument, Nondet, Carrier>(delay, sign, prog, codec, st, trans);
      }
    }

    forall less: Order.T<Carrier>, atask, st, st', trans, trans', mu, mu'
      ensures Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu')
    {
      if Inductive.LivenessAssumptions(ref, cspec, less, st, st', trans, trans', mu, mu') {
        var ctask := InterpretTask(codec, atask);
        assert Inductive.MeasuresFor(cspec.fair, less, ctask, st, trans, mu(ctask), mu'(ctask));

        var ast := ref.interp.st(st);
        var atrans := ref.interp.trans(trans);
        var amu := ref.measure(less, atask, st, trans, mu);
        var amu' := ref.measure(less, atask, st', trans', mu');

        var goal := Inductive.MeasuresFor(aspec.fair, ref.lessf(less), atask, ast, atrans, amu, amu');
        if atask.StabilizeF? {
          assert goal;
        } else if atask.TickF? {
          assert goal;
        } else if atask.TimeoutF? {
          assert goal;
        } else {
          assert atask.MessageF?;
          var ast := InterpretState(codec)(st);
          var atrans := InterpretTransition(codec)(trans);
          var mevt := atask.mevt;

          assert Inductive.MeasuresFor(cspec.fair, less, Net.TickF, st, trans, mu(Net.TickF), mu'(Net.TickF));

          if !aspec.fair(atask, ast, atrans) {
            assert atask.mevt in ast.sched.pendingm;
            assert atask.mevt !in ast.sched.donem;
            assert atask.mevt.dest < |ast.nodes|;

            var mevt :| mevt in st.sched.pendingm && mevt.created == atask.mevt.created && Codec.Canonical(codec, mevt.msg) && DecodeMessageEvent(codec, mevt) == atask.mevt;

            var pre := PreimageMessageTasks(codec, st, atask.mevt);
            assert mevt in pre;
            var ctask := Net.MessageF(Set.Pick(pre));

            assert DecodeMessageEvent(codec, ctask.mevt) == atask.mevt by {
              assert Codec.LosslessFor(codec, atask.mevt.msg, []) by {
                reveal Codec.Lossless();
              }
              assert codec.enc(atask.mevt.msg) + [] == codec.enc(atask.mevt.msg);
              assert atask.mevt.msg == codec.dec(codec.enc(atask.mevt.msg) + []).0;
            }

            // if ctask.mevt in st.sched.pendingm {
            //   assert Codec.Canonical(codec, ctask.mevt.msg) by { reveal PendingCanonicallyEncoded(); }
            // }

            if ctask.mevt in st.sched.donem {
              assert ctask.mevt in st.sched.pendingm;
              assert atask.mevt in ast.sched.donem;
              assert false;
            }

            assert ctask.mevt in st.sched.pendingm;
            assert ctask.mevt !in st.sched.donem;
            assert ctask.mevt.dest < |st.nodes|;

            assert !atrans.Local? || !atrans.l.Message? || (atask.mevt != Net.AsMessageEvent(atrans));
            assert !trans.Local? || !trans.l.Message? || (ctask.mevt != Net.AsMessageEvent(trans));

            if st.sched.time <= atask.mevt.created {
              assert ref.lessf(less)(amu', amu);
            } else {
              var pre' := PreimageMessageTasks(codec, st', atask.mevt);
              assert pre == pre';
              assert ref.lessf(less)(amu', amu);
            }
          }

          assert aspec.fair(atask, ast, atrans) || ref.lessf(less)(amu', amu);
          assert goal;
        }
      }
    }
  }
}

module NodeInvar {
  import Fn = Function
  import Option
  import Order

  import Inductive = SimpleInductive
  import Net = Network
  import NetS = SimpleNetwork
  import API

  predicate InitAt<Node>(init: API.Init, invar: Node -> bool, nodes: seq<Option.T<Node>>, i: nat) {
    && init(nodes)
    && i < |nodes| && nodes[i].Some?
    ==>
    invar(nodes[i].v)
  }

  ghost predicate {:opaque} Init<Node(!new)>(init: API.Init, invar: Node -> bool) {
    forall nodes: seq<Option.T<Node>>, i: nat :: InitAt(init, invar, nodes, i)
  }

  predicate NextAt<Node, Message, Argument, Signature>(run: API.Run, invar: Node -> bool, node: Node, recv: API.Receive<Message, Argument, Signature>) {
    invar(node) ==> invar(run(node, recv).0)
  }

  ghost predicate {:opaque} Next<Node(!new), Message(!new), Argument(!new), Signature(!new)>(run: API.Run, invar: Node -> bool) {
    forall node: Node, recv: API.Receive<Message, Argument, Signature> :: NextAt(run, invar, node, recv)
  }

  ghost predicate {:opaque} SeqAt<Node, Message>(ninvar: Node -> bool, st: Net.State) {
    forall i: nat | Net.Honest(st, i) :: ninvar(st.nodes[i].v)
  }

  ghost function Seq<Node, Message>(ninvar: Node -> bool) : Net.State<Node, Message> -> bool {
    (st: Net.State) => SeqAt(ninvar, st)
  }

  ghost function Attach<Node, Message, Argument, Nondet>(
    sinvar: (Net.State<Node, Message>, Net.Transition<Message, Argument, Nondet>) -> bool,
    ninvar: Node -> bool)
    : (Net.State<Node, Message>, Net.Transition<Message, Argument, Nondet>) -> bool
  {
    (st: Net.State, trans: Net.Transition) =>
      && sinvar(st, trans)
      && Seq(ninvar)(st)
  }

  ghost predicate Refines<Node(!new), Message(!new), Argument(!new), Signature(!new)>(init: API.Init<Node>, run: API.Run, invar: Node -> bool) {
    && Init(init, invar)
    && Next(run, invar)
  }

  lemma Lift<Node(!new), Message(!new), Argument(!new), Nondet(!new), Carrier(!new)>(prog: API.Program, invar: Node -> bool, delay: nat, sign: Net.Signer<Message, Nondet>)
    requires Refines(prog.init, prog.run, invar)
    ensures
      var spec := NetS.New(delay, sign, prog);
      Inductive.Refines(Inductive.IdentityRefinementT(Fn.Identity<Carrier>).(invar := Seq(invar)), spec, spec.(invar := Attach(spec.invar, invar)))
  {
    var cspec := NetS.New(delay, sign, prog);
    var aspec := cspec.(invar := Attach(cspec.invar, invar));
    var ref := Inductive.IdentityRefinementT(Fn.Identity<Carrier>).(invar := Seq(invar));

    forall st
      ensures Inductive.RefinesInit(Inductive.SafeCore(ref), cspec, aspec, st)
    {
      if cspec.init(st) {
        forall i: nat | Net.Honest(st, i)
          ensures invar(st.nodes[i].v)
        {
          reveal Init();
          assert InitAt(prog.init, invar, st.nodes, i);
        }
        reveal SeqAt();
        assert ref.invar(st);
      }
    }

    forall st, trans
      ensures Inductive.RefinesLocal(Inductive.SafeCore(ref), cspec, aspec, st, trans)
    {
      var st' := cspec.next(st, trans);

      if ref.invar(st) && cspec.invar(st, trans) {
        forall i: nat | Net.Honest(st', i)
          ensures invar(st'.nodes[i].v)
        {
          assert invar(st.nodes[i].v) by { reveal SeqAt(); }
          if trans.Local? && Net.Receivable(trans.l) {
            var recv := Net.AsReceive(sign, trans.l);
            assert NextAt(prog.run, invar, st.nodes[i].v, recv) by { reveal Next(); }
            assert invar(st'.nodes[i].v);
          } else {
            assert invar(st'.nodes[i].v);
          }
        }
        reveal SeqAt();
        assert ref.invar(st');
      }
    }

    assert (forall less :: Order.WellFounded(less) ==> Order.WellFounded(ref.lessf(less)));
    assert (forall less, atask, st, st', trans, trans', mu, mu' :: Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu'));

    reveal Inductive.Refines();
  }
}

module DecoratedNetwork {
  import Fn = Function
  import Option

  import Order
  import BaseSpec = SimpleSpec
  import Inductive = SpecInductive
  import SimpleInductive

  import Decor = Decoration

  import Net = Network
  import NetH = NetworkHelper
  import NetS = SimpleNetwork
  // import NetX = Placeholder

  import API

  datatype Labeler<!Node, !Message, !Argument, !Nondet, !Label, Interface> = Labeler(
    decor: Decor.Refinement<Net.State<Node, Message>, Net.Transition<Message, Argument, Nondet>, Label>,
    // relabel: (Net.State<Node, Message>, Net.Transition<Message, Argument, Nondet>) -> Label,
    // physical: Label -> Net.Transition<Message, Argument, Nondet>,
    interface: (Node, API.Receive<Message, Argument, Nondet>) -> Option.T<Interface>,
    localize: Label -> Option.T<Interface>)

  predicate {:opaque} ConsistentInterface<Label, Node, Interface(==), Message, Argument, Nondet>(
    sign: Net.Signer<Message, Nondet>,
    lblr: Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    st: Net.State<Node, Message>, trans: Label)
  {
    var ctrans := lblr.decor.base(trans);
    var ltrans := lblr.localize(trans);
    && (ctrans.Local? && Net.Receivable(ctrans.l) ==>
      // && (Net.Honest(st, ctrans.dest) == ltrans.Some?)
      && (Net.Honest(st, ctrans.dest) ==> 
        (ltrans == lblr.interface(st.nodes[ctrans.dest].v, Net.AsReceive(sign, ctrans.l)))))
  }

  ghost predicate InvarHelper<Label, Node, Interface, Message(!new), Argument, Nondet(!new)>(
    sign: Net.Signer<Message, Nondet>,
    net: NetS.T<Node, Message, Argument, Nondet>,
    lblr: Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    st: Net.State<Node, Message>, trans: Label)
  {
    var base := Decor.Spec(lblr.decor, net);
    && base.invar(st, trans)
    && ConsistentInterface(sign, lblr, st, trans)
    // && NetH.Invar(st, ctrans) // TODO necessary?
  }

  ghost function Invar<Label, Node, Interface, Message(!new), Argument, Nondet(!new)>(
    sign: Net.Signer<Message, Nondet>,
    net: NetS.T<Node, Message, Argument, Nondet>,
    lblr: Labeler<Node, Message, Argument, Nondet, Label, Interface>)
    : (Net.State<Node, Message>, Label) -> bool
  {
    (st: Net.State<Node, Message>, trans: Label) => InvarHelper(sign, net, lblr, st, trans)
  }

  // lemma CheckInvar<Node, Message(!new), Argument, Nondet(!new,00)>(delay: nat, sign: Net.Signer<Message, Nondet>, spec: NetX.Spec)
  // {
  //   assert NetX.Embed(delay, sign, spec).invar == NetH.Invar(sign, auth);
  // }

  type SpecT<!Label, !Node, !Message(==)> = BaseSpec.T<Net.State<Node, Message>, Label, Net.Task<Message>>

  ghost function Spec<Node, Message(!new), Argument, Nondet(!new), Label, Interface>(
    sign: Net.Signer<Message, Nondet>,
    net: NetS.T<Node, Message, Argument, Nondet>,
    lblr: Labeler<Node, Message, Argument, Nondet, Label, Interface>)
    : SpecT<Label, Node, Message>
  {
    var base := Decor.Spec(lblr.decor, net);
    base.(invar := Invar(sign, net, lblr))
  }

  function Refinement<Node, Message, Argument, Nondet, Label, Interface, Carrier>(
    lblr: Labeler<Node, Message, Argument, Nondet, Label, Interface>)
    : Inductive.Refinement<Net.State<Node, Message>, Net.Transition<Message, Argument, Nondet>, Net.Task<Message>, Carrier, Net.State<Node, Message>, Label, Net.Task<Message>, Carrier>
  {
    Decor.Embed(lblr.decor)
  }

  function RefinementT<Node, Message, Argument, Nondet, Label, Interface, Carrier>(
    lblr: Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    id: Carrier -> Carrier)
    : Inductive.Refinement<Net.State<Node, Message>, Net.Transition<Message, Argument, Nondet>, Net.Task<Message>, Carrier, Net.State<Node, Message>, Label, Net.Task<Message>, Carrier>
  {
    Refinement(lblr)
  }

  ghost predicate Consistent<Node, Message, Argument, Nondet, Label, Interface>(
    sign: Net.Signer<Message, Nondet>,
    net: NetS.T<Node, Message, Argument, Nondet>,
    lblr: Labeler,
    st: Net.State<Node, Message>,
    trans: Net.Transition<Message, Argument, Nondet>)
  {
    var lbl := lblr.decor.relabel(st, trans);
    && (Decor.Invar(lblr.decor.relabel, lblr.decor.base, BaseSpec.Embed(net).invar)(st, lbl) ==> ConsistentInterface(sign, lblr, st, lbl))
    && (lblr.decor.base(lblr.decor.relabel(st, trans)) == trans)
  }

  ghost predicate {:opaque} Refines<Node(!new), Message(!new), Argument(!new), Nondet(!new), Label, Interface>(
    sign: Net.Signer<Message, Nondet>,
    net: NetS.T<Node, Message, Argument, Nondet>,
    lblr: Labeler)
  {
    forall st, trans :: Consistent(sign, net, lblr, st, trans)
  }

  lemma DecoratesT<Node(!new), Message(!new), Argument(!new), Nondet(!new,00), Label(!new), Interface, Carrier(!new)>(
    sign: Net.Signer<Message, Nondet>,
    net: NetS.T<Node, Message, Argument, Nondet>,
    lblr: Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    idc: Carrier -> Carrier)

    requires Refines(sign, net, lblr)
    ensures Decor.RefinesT(lblr.decor, net, Fn.Identity<Carrier>)
  {
    assert Decor.Inverse(lblr.decor) by {
      reveal Refines();
      reveal Decor.Inverse();
      forall st, trans
        ensures Decor.Inverts(lblr.decor, st, trans)
      {
        assert Consistent(sign, net, lblr, st, trans);
      }
    }

    Decor.Soundness<Net.State<Node, Message>, Net.Transition<Message, Argument, Nondet>, Label, Net.Task<Message>, Carrier>(lblr.decor, net);
  }

  lemma Soundness<Node(!new), Message(!new), Argument(!new), Nondet(!new,00), Label(!new), Interface, Carrier(!new)>(
    sign: Net.Signer<Message, Nondet>,
    net: NetS.T<Node, Message, Argument, Nondet>,
    lblr: Labeler<Node, Message, Argument, Nondet, Label, Interface>)

    requires Refines(sign, net, lblr)
    ensures SimpleInductive.Refines(SimpleInductive.IdentityRefinementT(Fn.Identity<Carrier>), Decor.Spec(lblr.decor, net), Spec(sign, net, lblr))
  {
    var ref := SimpleInductive.IdentityRefinement();
    var cspec := BaseSpec.Embed(net);
    var aspec := Spec(sign, net, lblr);
    var mspec := Decor.Spec(lblr.decor, net);

    reveal SimpleInductive.Refines();

    assert (forall less: Order.T<Carrier> :: Order.WellFounded(less) ==> Order.WellFounded(ref.lessf(less)));
    forall st, trans
      ensures SimpleInductive.RefinesLocal(SimpleInductive.SafeCore(ref), mspec, aspec, st, trans)
    {
      if ref.invar(st) && mspec.invar(st, trans) {
        var xtrans := lblr.decor.base(trans);
        assert ConsistentInterface(sign, lblr, st, lblr.decor.relabel(st, xtrans)) by {
          reveal Refines();
          assert Consistent(sign, net, lblr, st, xtrans);
        }
      }
    }
    forall st
      ensures SimpleInductive.RefinesInit(SimpleInductive.SafeCore(ref), mspec, aspec, st)
    {
    }
    forall less, atask, st, st', trans, trans', mu, mu'
      ensures SimpleInductive.RefinesTask(ref, mspec, aspec, less, atask, st, st', trans, trans', mu, mu')
    {
    }

    assert SimpleInductive.Refines(ref, mspec, aspec);
  }

  lemma SoundnessT<Node(!new), Message(!new), Argument(!new), Nondet(!new,00), Label(!new), Interface, Carrier(!new)>(
    sign: Net.Signer<Message, Nondet>,
    net: NetS.T<Node, Message, Argument, Nondet>,
    lblr: Labeler<Node, Message, Argument, Nondet, Label, Interface>,
    id: Carrier -> Carrier)

    requires Refines(sign, net, lblr)
    ensures SimpleInductive.Refines(SimpleInductive.IdentityRefinementT(Fn.Identity<Carrier>), Decor.Spec(lblr.decor, net), Spec(sign, net, lblr))
  {
    Soundness<Node, Message, Argument, Nondet, Label, Interface, Carrier>(sign, net, lblr);
  }
}
