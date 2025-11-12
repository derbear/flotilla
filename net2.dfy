include "std.dfy"
include "api.dfy"
include "api2.dfy"
include "net.dfy"
include "label.dfy"
include "specop.dfy"

// module Net2Monolith {
//   import Option
//   import Copair

//   import API
//   import API2
//   import Net = Network
//   import NetS = SimpleNetwork

//   type State<Node0, Node1, Message0(==), Message1(==)> = Net.State<(Node0, Node1), Copair.T<Message0, Message1>>

//   type BaseTransition<Message0(==), Message1(==), Argument01, Nondet> = Net.Transition<Copair.T<Message0, Message1>, Argument01, Nondet>

//   type Transition<Message0(==), Message1(==), Argument01, Argument0, Argument1, Nondet> = (BaseTransition<Message0, Message1, Argument01, Nondet>, Net.Transition<Message0, Argument0, Nondet>, Net.Transition<Message1, Argument1, Nondet>)

//   type Task<Message0, Message1> = Net.Task<Copair.T<Message0, Message1>>
// }

module DecoratedNet2Monolith {
  import Fn = Function
  import Option
  import Copair

  import Order
  import SimpleInductive
  import Inductive = SpecInductive
  import BaseSpec = SimpleSpec
  import Decor = Decoration

  import API
  import API2
  import Net = Network
  import NetS = SimpleNetwork
  import NetH = NetworkHelper
  // import NetX = Placeholder
  import NetD = DecoratedNetwork

  // import Base = Net2Monolith

  ghost function {:opaque} SplitMessages0<Message0, Message1>(msgs: set<Net.MessageEvent<Copair.T<Message0, Message1>>>) : (msgs0: set<Net.MessageEvent<Message0>>) {
    set evt | evt in msgs && evt.msg.I0? ::
      Net.MessageEvent(created := evt.created, dest := evt.dest, src := evt.src, msg := evt.msg.0)
  }

  ghost function {:opaque} SplitMessages1<Message0, Message1>(msgs: set<Net.MessageEvent<Copair.T<Message0, Message1>>>) : (msgs1: set<Net.MessageEvent<Message1>>) {
    set evt | evt in msgs && evt.msg.I1? ::
      Net.MessageEvent(created := evt.created, dest := evt.dest, src := evt.src, msg := evt.msg.1)
  }

  ghost function SplitState<Node0, Node1, Message0, Message1>(st: Net.State<(Node0, Node1), Copair.T<Message0, Message1>>) : (Net.State<Node0, Message0>, Net.State<Node1, Message1>) {
    var sched0 := Net.Schedule(st.sched.delay, st.sched.time, st.sched.stable, SplitMessages0(st.sched.pendingm), st.sched.pendingt, SplitMessages0(st.sched.donem), st.sched.donet);
    var nodes0 := API2.SplitNodes0(st.nodes);
    var st0 := Net.State(sched0, nodes0);
    var sched1 := Net.Schedule(st.sched.delay, st.sched.time, st.sched.stable, SplitMessages1(st.sched.pendingm), st.sched.pendingt, SplitMessages1(st.sched.donem), st.sched.donet);
    var nodes1 := API2.SplitNodes1(st.nodes);
    var st1 := Net.State(sched1, nodes1);
    (st0, st1)
  }

  ghost function SplitLocal0<Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>(
    dispatch: API2.Dispatch<Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
    l: Net.LocalTransition<Copair.T<Message0, Message1>, Argument01, Nondet>,
    meta: Option.T<Interface01>)
    : Net.LocalTransition<Message0, Argument0, Nondet>
  {
    if l.Noop? then
      Net.Noop
    else if l.Fault? then
      if l.tx.msg.I0? then
        Net.Fault(API.Transmit(dest := l.tx.dest, msg := l.tx.msg.0))
      else
        assert l.tx.msg.I1?;
        Net.Noop
    else
      assert Net.Receivable(l);
      var recv := Net.AsReceive(sign, l);
      if recv.Timeout? then
        Net.Timeout(recv.time)
      else if recv.Call? then
        // if !meta.Some? then
        //   Net.Noop
        // else
          var (recv0, recv1) := dispatch(recv, meta);
          if recv0.Some? then
            Net.Call(recv0.v)
          else
            Net.Noop
      else 
        assert recv.Message?;
        if recv.msg.I0? then
          Net.Message(l.created, recv.src, recv.msg.0, l.presig)
        // else if !meta.Some? then
        //   Net.Noop
        else
          var (recv0, recv1) := dispatch(recv, meta);
          if recv0.Some? then
            Net.Call(recv0.v)
          else
            Net.Noop
  }

  ghost function SplitLocal1<Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>(
    dispatch: API2.Dispatch<Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
    l: Net.LocalTransition<Copair.T<Message0, Message1>, Argument01, Nondet>,
    meta: Option.T<Interface01>)
    : Net.LocalTransition<Message1, Argument1, Nondet>
  {
    if l.Noop? then
      Net.Noop
    else if l.Fault? then
      if l.tx.msg.I1? then
        Net.Fault(API.Transmit(dest := l.tx.dest, msg := l.tx.msg.1))
      else
        assert l.tx.msg.I0?;
        Net.Noop
    else
      assert Net.Receivable(l);
      var recv := Net.AsReceive(sign, l);
      if recv.Timeout? then
        Net.Timeout(recv.time)
      else if recv.Call? then
        // if !meta.Some? then
        //   Net.Noop
        // else
          var (recv0, recv1) := dispatch(recv, meta);
          if recv1.Some? then
            Net.Call(recv1.v)
          else
            Net.Noop
      else 
        assert recv.Message?;
        if recv.msg.I1? then
          Net.Message(l.created, recv.src, recv.msg.1, l.presig)
        // else if !meta.Some? then
        //   Net.Noop
        else
          var (recv0, recv1) := dispatch(recv, meta);
          if recv1.Some? then
            Net.Call(recv1.v)
          else
            Net.Noop
  }
  
  ghost function SplitTransition<Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>(
    dispatch: API2.Dispatch<Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
    trans: Net.Transition<Copair.T<Message0, Message1>, Argument01, Nondet>,
    meta: Option.T<Interface01>)
    : (Net.Transition<Message0, Argument0, Nondet>, Net.Transition<Message1, Argument1, Nondet>) {
    if trans.Global? then
      if trans.g.Stabilize? then
        (Net.Global(Net.Stabilize), Net.Global(Net.Stabilize))
      else
        assert trans.g.Tick?;
        (Net.Global(Net.Tick), Net.Global(Net.Tick))
    else
      assert trans.Local?;
      var local0 := SplitLocal0(dispatch, sign, trans.l, meta);
      var local1 := SplitLocal1(dispatch, sign, trans.l, meta);
      (Net.Local(trans.dest, local0), Net.Local(trans.dest, local1))
  }

  type State<Node0, Node1, Message0(==), Message1(==)> = Net.State<(Node0, Node1), Copair.T<Message0, Message1>>
  // type State<Node0, Node1, Message0(==), Message1(==)> = Base.State<Node0, Node1, Message0, Message1>
  type Task<Message0, Message1> = Net.Task<Copair.T<Message0, Message1>>

  type SpecT<!Label01, !Label0, !Label1, !Node0, !Node1, !Message0(==), !Message1(==)> =
    NetD.SpecT<(Label01, (Label0, Label1)), (Node0, Node1), Copair.T<Message0, Message1>>

  ghost predicate InvarHelper<Node0, Node1, Message0(!new), Message1(!new), Argument01, Argument0, Argument1, Nondet(!new), Label01, Label0, Label1, Interface01>(
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
    authj: API.Auth<Copair.T<Message0, Message1>, Nondet>,
    auth0: API.Auth<Message0, Nondet>,
    auth1: API.Auth<Message1, Nondet>,
    run: API.Run<(Node0, Node1), Copair.T<Message0, Message1>, Argument01, Nondet>,
    dispatch: API2.Dispatch<Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    interface: API2.Interface<Node0, Node1, Message0, Message1, Argument01, Nondet, Interface01>,
    localize: Label01 -> Option.T<Interface01>,
    physical: Label01 -> Net.Transition<Copair.T<Message0, Message1>, Argument01, Nondet>,
    physical0: Label0 -> Net.Transition<Message0, Argument0, Nondet>,
    physical1: Label1 -> Net.Transition<Message1, Argument1, Nondet>,
    st: Net.State<(Node0, Node1), Copair.T<Message0, Message1>>,
    trans: (Label01, (Label0, Label1)))
  {
    var strans := SplitTransition(dispatch, sign, physical(trans.0), localize(trans.0));
    var ptrans := physical(trans.0);
    var ltrans := localize(trans.0);
    // && NetX.Embed(delay, sign0, spec.0).invar(st.0, lblr.0.physical(trans.0))
    && ((physical0(trans.1.0), physical1(trans.1.1)) == strans)

    && (ptrans.Local? && Net.Receivable(ptrans.l) && Net.Honest(st, ptrans.dest) ==>
      var res := Net.NextRun(sign, API2.AuthProduct(authj, auth0, auth1), run, st, ptrans);
      && (ltrans == interface(st.nodes[ptrans.dest].v, Net.AsReceive(sign, ptrans.l)))
      && (forall i: nat | i < |res.1| :: Net.ValidAuth(sign, authj, st.sched.pendingm, res.1[i])))
  }

  ghost function Invar<Node0, Node1, Message0(!new), Message1(!new), Argument01, Argument0, Argument1, Nondet(!new), Label01, Label0, Label1, Interface01>(
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
    authj: API.Auth<Copair.T<Message0, Message1>, Nondet>,
    auth0: API.Auth<Message0, Nondet>,
    auth1: API.Auth<Message1, Nondet>,
    run: API.Run<(Node0, Node1), Copair.T<Message0, Message1>, Argument01, Nondet>,
    dispatch: API2.Dispatch<Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    interface: API2.Interface<Node0, Node1, Message0, Message1, Argument01, Nondet, Interface01>,
    localize: Label01 -> Option.T<Interface01>,
    physical: Label01 -> Net.Transition<Copair.T<Message0, Message1>, Argument01, Nondet>,
    physical0: Label0 -> Net.Transition<Message0, Argument0, Nondet>,
    physical1: Label1 -> Net.Transition<Message1, Argument1, Nondet>)
    : (Net.State<(Node0, Node1), Copair.T<Message0, Message1>>, (Label01, (Label0, Label1))) -> bool
  {
    (st: Net.State<(Node0, Node1), Copair.T<Message0, Message1>>, trans: (Label01, (Label0, Label1))) =>
      InvarHelper(sign, authj, auth0, auth1, run, dispatch, interface, localize, physical, physical0, physical1, st, trans)
      // var strans := SplitTransition(dispatch, sign, physical(trans.0), localize(trans.0));
      // var ptrans := physical(trans.0);
      // var ltrans := localize(trans.0);
      // // && NetX.Embed(delay, sign0, spec.0).invar(st.0, lblr.0.physical(trans.0))
      // && ((physical0(trans.1.0), physical1(trans.1.1)) == strans)

      // && (ptrans.Local? && Net.Receivable(ptrans.l) && Net.Honest(st, ptrans.dest) ==>
      //   var res := Net.NextRun(sign, API2.AuthProduct(authj, auth0, auth1), run, st, ptrans);
      //   && (ltrans == Option.Some(interface(st.nodes[ptrans.dest].v, Net.AsReceive(sign, ptrans.l))))
      //   && (forall i: nat | i < |res.1| :: Net.ValidAuthHonest(sign, authj, res.1[i])))
  }

  ghost function Relabel<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01>(
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
    dispatch: API2.Dispatch<Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    localize: Label01 -> Option.T<Interface01>,
    relabel: (Net.State<(Node0, Node1), Copair.T<Message0, Message1>>, Net.Transition<Copair.T<Message0, Message1>, Argument01, Nondet>) -> Label01,
    relabel0: (Net.State<Node0, Message0>, Net.Transition<Message0, Argument0, Nondet>) -> Label0,
    relabel1: (Net.State<Node1, Message1>, Net.Transition<Message1, Argument1, Nondet>) -> Label1)
    : (Net.State<(Node0, Node1), Copair.T<Message0, Message1>>, Net.Transition<Copair.T<Message0, Message1>, Argument01, Nondet>) -> (Label01, (Label0, Label1))
  {
    (st: Net.State<(Node0, Node1), Copair.T<Message0, Message1>>, trans: Net.Transition<Copair.T<Message0, Message1>, Argument01, Nondet>) =>
      var vtrans := relabel(st, trans);
      var strans := SplitTransition(dispatch, sign, trans, localize(vtrans));
      (relabel(st, trans), (relabel0(SplitState(st).0, strans.0), relabel1(SplitState(st).1, strans.1)))
  }

  ghost function Physical<Message0, Message1, Argument01, Nondet, Label01, Label0, Label1>(
    invert: Label01 -> Net.Transition<Copair.T<Message0, Message1>, Argument01, Nondet>)
    : ((Label01, (Label0, Label1))) -> Net.Transition<Copair.T<Message0, Message1>, Argument01, Nondet>
  {
    (trans: (Label01, (Label0, Label1))) => invert(trans.0)
  }

  ghost function Localize<Label01, Label0, Label1, Interface>(
    meta: Label01 -> Option.T<Interface>)
    : ((Label01, (Label0, Label1))) -> Option.T<Interface>
  {
    (trans: (Label01, (Label0, Label1))) => meta(trans.0)
  }

  datatype Labeler<!Node0, !Node1, !Message0, !Message1, !Argument01, !Argument0, !Argument1, !Nondet, !Label01, !Label0, !Label1, Interface01, Interface0, Interface1> = Labeler(
    0: NetD.Labeler<Node0, Message0, Argument0, Nondet, Label0, Interface0>,
    1: NetD.Labeler<Node1, Message1, Argument1, Nondet, Label1, Interface1>,
    v: NetD.Labeler<(Node0, Node1), Copair.T<Message0, Message1>, Argument01, Nondet, Label01, Interface01>)
    
  function And<T0, T1>(invar0: (T0, T1) -> bool, invar1: (T0, T1) -> bool) : (T0, T1) -> bool {
    (st: T0, lbl: T1) => invar0(st, lbl) && invar1(st, lbl)
  }

  function Sign0<Message0, Message1, Nondet>(sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>) : Net.Signer<Message0, Nondet> {
    (src: nat, msg0: Message0, nondet: Nondet) => sign(src, Copair.I0(msg0), nondet)
  }

  function Sign1<Message0, Message1, Nondet>(sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>) : Net.Signer<Message1, Nondet> {
    (src: nat, msg1: Message1, nondet: Nondet) => sign(src, Copair.I1(msg1), nondet)
  }

  ghost function Invar0<Node0, Node1, Message0(!new), Message1(!new), Argument01, Argument0, Argument1, Nondet(!new,00), Label01, Label0, Label1, Interface01, Interface0, Interface1>(
    delay: nat,
    sign0: Net.Signer<Message0, Nondet>,
    spec0: API.Program<Node0, Message0, Argument0, Nondet>,
    lblr: Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>)
    : (Net.State<(Node0, Node1), Copair.T<Message0, Message1>>, (Label01, (Label0, Label1))) -> bool {
    (st: Net.State<(Node0, Node1), Copair.T<Message0, Message1>>, lbl: (Label01, (Label0, Label1))) =>
      NetD.Invar(sign0, NetS.New(delay, sign0, spec0), lblr.0)(SplitState(st).0, lbl.1.0)
  }

  ghost function Invar1<Node0, Node1, Message0(!new), Message1(!new), Argument01, Argument0, Argument1, Nondet(!new,00), Label01, Label0, Label1, Interface01, Interface0, Interface1>(
    delay: nat,
    sign1: Net.Signer<Message1, Nondet>,
    spec1: API.Program<Node1, Message1, Argument1, Nondet>,
    lblr: Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>)
    : (Net.State<(Node0, Node1), Copair.T<Message0, Message1>>, (Label01, (Label0, Label1))) -> bool {
    (st: Net.State<(Node0, Node1), Copair.T<Message0, Message1>>, lbl: (Label01, (Label0, Label1))) =>
      NetD.Invar(sign1, NetS.New(delay, sign1, spec1), lblr.1)(SplitState(st).1, lbl.1.1)
  }

  ghost function Decoration<Node0, Node1, Message0(!new), Message1(!new), Argument01, Argument0, Argument1, Nondet(!new,00), Label01, Label0, Label1, Interface01, Interface0, Interface1>(
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
    spec: API2.Coupling<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    lblr: Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>)
    : Decor.Refinement<Net.State<(Node0, Node1), Copair.T<Message0, Message1>>, Net.Transition<Copair.T<Message0, Message1>, Argument01, Nondet>, (Label01, (Label0, Label1))>
  {
    var relabel := Relabel(
      sign, spec.joint.dispatch,
      lblr.v.localize,
      lblr.v.decor.relabel, lblr.0.decor.relabel, lblr.1.decor.relabel);

    Decor.Refinement(
      relabel := relabel,
      base := Physical(lblr.v.decor.base))
  }

// <Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, duration: nat) : Decor.Refinement<Base.State, Base.Transition, Transition> {

  ghost function Embed<Node0, Node1, Message0(!new), Message1(!new), Argument01, Argument0, Argument1, Nondet(!new,00), Label01, Label0, Label1, Interface01, Interface0, Interface1>(
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
    spec: API2.Coupling<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    lblr: Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>)
    : NetD.Labeler<(Node0, Node1), Copair.T<Message0, Message1>, Argument01, Nondet, (Label01, (Label0, Label1)), Interface01>
  {
    // var relabel := Relabel(
    //   sign, spec.joint.dispatch,
    //   lblr.v.localize,
    //   lblr.v.decor.relabel, lblr.0.decor.relabel, lblr.1.decor.relabel);

    NetD.Labeler(
      decor := Decoration(sign, spec, lblr),
      // decor := Decor.Refinement(
      //   relabel := relabel,
      //   base := Physical(lblr.v.decor.base)),
      interface := lblr.v.interface,
      localize := Localize(lblr.v.localize))
  }

  lemma ValidAuth0<Message0(!new), Message1(!new), Nondet(!new)>(
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
    auth0: API.Auth<Message0, Nondet>,
    auth1: API.Auth<Message1, Nondet>,
    authj: API.Auth<Copair.T<Message0, Message1>, Nondet>,
    pendingm: set<Net.MessageEvent<Copair.T<Message0, Message1>>>,
    // pendingm0: set<Net.MessageEvent<Message0>>,
    // pendingm1: set<Net.MessageEvent<Message1>>,
    tx0: API.Transmit<Message0>)

    requires Net.ValidAuth(sign, API2.AuthProduct(authj, auth0, auth1), pendingm, API.Transmit(dest := tx0.dest, msg := Copair.I0(tx0.msg)))
    ensures Net.ValidAuth(Sign0(sign), auth0, SplitMessages0(pendingm), tx0)
  {
    var auth := API2.AuthProduct(authj, auth0, auth1);
    var tx := API.Transmit(dest := tx0.dest, msg := Copair.I0(tx0.msg));
    var pendingm0 := SplitMessages0(pendingm);
    // var pendingm := Base1.MergeMessages(pendingm0, pendingm1);
    var subs0 := auth0(tx0.msg);

    reveal SplitMessages0();
    reveal API2.AuthProductSelf();
    // reveal Base1.MergeMessages0();
    // reveal Base1.MergeMessages1();
    // reveal Monolith.AuthProductSelf();

    forall i: nat | i < |subs0|
      ensures Net.Verify(Sign0(sign), subs0[i].0, subs0[i].1, subs0[i].2)
      ensures Net.PendingSource(pendingm0, subs0[i].0, subs0[i].1)
    {
      var subs := auth(tx.msg);

      assert Net.Verify(sign, subs[i].0, subs[i].1, subs[i].2);
      var nondet :| subs[i].2 == sign(subs[i].0, subs[i].1, nondet);
      assert subs0[i].2 == Sign0(sign)(subs0[i].0, subs0[i].1, nondet);

      assert Net.PendingSource(pendingm, subs[i].0, subs[i].1);
      var evt :| Net.EventWithMessageFromSource(evt, pendingm, subs[i].0, subs[i].1);
      var evt0 := Net.MessageEvent(created := evt.created, dest := evt.dest, src := evt.src, msg := evt.msg.0);
      assert Net.EventWithMessageFromSource(evt0, pendingm0, subs0[i].0, subs0[i].1);
    }
  }

  lemma ValidAuth1<Message0(!new), Message1(!new), Nondet(!new)>(
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
    auth0: API.Auth<Message0, Nondet>,
    auth1: API.Auth<Message1, Nondet>,
    authj: API.Auth<Copair.T<Message0, Message1>, Nondet>,
    pendingm: set<Net.MessageEvent<Copair.T<Message0, Message1>>>,
    // pendingm0: set<Net.MessageEvent<Message0>>,
    // pendingm1: set<Net.MessageEvent<Message1>>,
    tx1: API.Transmit<Message1>)

    requires Net.ValidAuth(sign, API2.AuthProduct(authj, auth0, auth1), pendingm, API.Transmit(dest := tx1.dest, msg := Copair.I1(tx1.msg)))
    ensures Net.ValidAuth(Sign1(sign), auth1, SplitMessages1(pendingm), tx1)
  {
    var auth := API2.AuthProduct(authj, auth0, auth1);
    var tx := API.Transmit(dest := tx1.dest, msg := Copair.I1(tx1.msg));
    var pendingm1 := SplitMessages1(pendingm);
    // var pendingm := Base1.MergeMessages(pendingm0, pendingm1);
    var subs1 := auth1(tx1.msg);

    reveal SplitMessages1();
    reveal API2.AuthProductSelf();
    // reveal Base1.MergeMessages0();
    // reveal Base1.MergeMessages1();
    // reveal Monolith.AuthProductSelf();

    forall i: nat | i < |subs1|
      ensures Net.Verify(Sign1(sign), subs1[i].0, subs1[i].1, subs1[i].2)
      ensures Net.PendingSource(pendingm1, subs1[i].0, subs1[i].1)
    {
      var subs := auth(tx.msg);

      assert Net.Verify(sign, subs[i].0, subs[i].1, subs[i].2);
      var nondet :| subs[i].2 == sign(subs[i].0, subs[i].1, nondet);
      assert subs1[i].2 == Sign1(sign)(subs1[i].0, subs1[i].1, nondet);

      assert Net.PendingSource(pendingm, subs[i].0, subs[i].1);
      var evt :| Net.EventWithMessageFromSource(evt, pendingm, subs[i].0, subs[i].1);
      var evt1 := Net.MessageEvent(created := evt.created, dest := evt.dest, src := evt.src, msg := evt.msg.1);
      assert Net.EventWithMessageFromSource(evt1, pendingm1, subs1[i].0, subs1[i].1);
    }
  }

  ghost function Decorated<Node0, Node1, Message0(!new), Message1(!new), Argument01, Argument0, Argument1, Nondet(!new,00), Label01, Label0, Label1, Interface01, Interface0, Interface1>(
    delay: nat,
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,

    spec: API2.Coupling<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    lblr: Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>)
    : SpecT<Label01, Label0, Label1, Node0, Node1, Message0, Message1>
  {
    Decor.Spec(Embed(sign, spec, lblr).decor, NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)))
  }

  ghost function Spec<Node0, Node1, Message0(!new), Message1(!new), Argument01, Argument0, Argument1, Nondet(!new,00), Label01, Label0, Label1, Interface01, Interface0, Interface1>(
    delay: nat,
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,

    spec: API2.Coupling<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    lblr: Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>)
    : SpecT<Label01, Label0, Label1, Node0, Node1, Message0, Message1>
  {
    var parent := NetD.Spec(
      sign := sign,
      net := NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)),
      lblr := Embed(sign, spec, lblr));

    var invar := Invar(
      sign,
      spec.joint.auth, spec.0.auth, spec.1.auth,
      API2.Program(spec, lblr.v.interface).run,
      spec.joint.dispatch,
      // spec.joint.interface,
      lblr.v.interface,
      lblr.v.localize,
      lblr.v.decor.base, lblr.0.decor.base, lblr.1.decor.base);

    // var sign0 := Sign0(sign);
    var invar0 := Invar0(delay, Sign0(sign), spec.0, lblr);
    // var invar0 := (st: Net.State<(Node0, Node1), Copair.T<Message0, Message1>>, lbl: (Label01, (Label0, Label1))) => NetD.Invar(sign0, NetS.New(delay, sign0, spec.0), lblr.0)(SplitState(st).0, lbl.1.0);

    // var sign1 := Sign1(sign);
    var invar1 := Invar1(delay, Sign1(sign), spec.1, lblr);
    // var invar1 := (st: Net.State<(Node0, Node1), Copair.T<Message0, Message1>>, lbl: (Label01, (Label0, Label1))) => NetD.Invar(sign1, NetS.New(delay, sign1, spec.1), lblr.1)(SplitState(st).1, lbl.1.1);

    parent.(invar := And(And(invar, parent.invar), And(invar0, invar1)))
  }

  ghost function RefInvar<Node0(!new), Node1(!new), Message0(!new), Message1(!new), Argument01(!new), Argument0(!new), Argument1(!new), Nondet(!new,00), Label01(!new), Label0(!new), Label1(!new), Interface01, Interface0, Interface1>(
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,

    spec: API2.Coupling<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    lblr: Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>)
    : (Net.State<(Node0, Node1), Copair.T<Message0, Message1>>, Net.Transition<Copair.T<Message0, Message1>, Argument01, Nondet>) -> bool
  {
    (st: Net.State<(Node0, Node1), Copair.T<Message0, Message1>>, trans: Net.Transition<Copair.T<Message0, Message1>, Argument01, Nondet>) =>
      (trans.Local? && Net.Receivable(trans.l) && Net.Honest(st, trans.dest)) ==>
        var node := st.nodes[trans.dest].v;
        var recv := Net.AsReceive(sign, trans.l);
        var txs := API2.Program(spec, lblr.v.interface).run(node, recv).1;
        (forall i: nat | i < |txs| :: Net.ValidAuth(sign, spec.joint.auth, st.sched.pendingm, txs[i]))
  }

  ghost function RefinementT<Node0(!new), Node1(!new), Message0(!new), Message1(!new), Argument01(!new), Argument0(!new), Argument1(!new), Nondet(!new,00), Label01(!new), Label0(!new), Label1(!new), Interface01, Interface0, Interface1, Carrier(!new)>(
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,

    spec: API2.Coupling<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    lblr: Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>,
    id: Carrier -> Carrier)
    : Inductive.Refinement<Net.State<(Node0, Node1), Copair.T<Message0, Message1>>, Net.Transition<Copair.T<Message0, Message1>, Argument01, Nondet>, Net.Task<Copair.T<Message0, Message1>>, Carrier, Net.State<(Node0, Node1), Copair.T<Message0, Message1>>, (Label01, (Label0, Label1)), Net.Task<Copair.T<Message0, Message1>>, Carrier>
  {
    var ref := NetD.RefinementT(Embed(sign, spec, lblr), id);
    ref.(invar := And(ref.invar, RefInvar(sign, spec, lblr)))
  }

  ghost predicate {:opaque} StateInvarRefines<CS(!new), CT(!new), CF(!new)>(minvar: CS -> bool, invar: (CS, CT) -> bool, cspec: BaseSpec.T<CS, CT, CF>) {
    var cspec' := BaseSpec.Embed(cspec);
    && (forall st :: (cspec.init(st) ==> minvar(st)))
    && (forall st, trans ::
        // && (cspec'.init(st, trans) ==> minvar(st))
        && (minvar(st) ==> invar(st, trans))
        && (minvar(st) ==> minvar(cspec'.next(st, trans))))
  }

  // lemma AndInvarWeaken<CS(!new), CT(!new), CF(!new), CC(!new), AS(!new), AT(!new), AF(!new), AC(!new)>(ref: Inductive.Refinement, minvar: CS -> bool, invar: (CS, CT) -> bool, cspec: BaseSpec.T<CS, CT, CF>, aspec: BaseSpec.T<AS, AT, AF>)
  //   requires StateInvarRefines(minvar, invar, cspec)
  //   requires Inductive.Refines(ref, BaseSpec.Embed(cspec), BaseSpec.Embed(aspec))
  //   ensures Inductive.Refines(ref.(invar := And(ref.invar, invar)), BaseSpec.Embed(cspec), BaseSpec.Embed(aspec))
  // {
  //   var ref' := ref.(invar := And(ref.invar, invar));
  //   var cspec' := BaseSpec.Embed(cspec);
  //   var aspec' := BaseSpec.Embed(aspec);
  //   reveal Inductive.Refines();
  //   forall st, trans
  //     ensures Inductive.RefinesLocal(ref', cspec', aspec', st, trans)
  //   {
  //     reveal StateInvarRefines();
  //     assert cspec'.init(st, trans) && cspec'.invar(st, trans) ==> minvar(st);
  //     assert minvar(st) ==> invar(st, trans);
  //     assert cspec'.init(st, trans) && cspec'.invar(st, trans) ==> invar(st, trans);
  //     assert Inductive.RefinesLocal(ref, cspec', aspec', st, trans);
  //   }

  //   forall st, st', trans, trans'
  //     ensures Inductive.RefinesLocal2(ref', cspec', aspec', st, st', trans, trans')
  //   {
  //     reveal StateInvarRefines();
  //     assert cspec'.invar(st, trans) ==> minvar(st);
  //     assert minvar(st) ==> minvar(cspec.next(st, trans));
  //     assert minvar(cspec.next(st, trans)) ==> invar(cspec.next(st, trans), trans');
  //     assert Inductive.RefinesLocal2(ref, cspec', aspec', st, st', trans, trans');
  //   }

  //   forall less, atask, st, st', trans, trans', mu, mu'
  //     ensures Inductive.RefinesTask(ref', cspec', aspec', less, atask, st, st', trans, trans', mu, mu')
  //   {
  //     assert Inductive.RefinesTask(ref, cspec', aspec', less, atask, st, st', trans, trans', mu, mu');
  //   }
  // }

  lemma Decorates<Node0(!new), Node1(!new), Message0(!new), Message1(!new), Argument01(!new), Argument0(!new), Argument1(!new), Nondet(!new,00), Label01(!new), Label0(!new), Label1(!new), Interface01, Interface0, Interface1, Carrier(!new)>(
    delay: nat,
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,

    siginvar: Net.State<(Node0, Node1), Copair.T<Message0, Message1>> -> bool,
    spec: API2.Coupling<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    lblr: Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>)

    requires NetD.Refines(sign, NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)), lblr.v)
    ensures Decor.RefinesT(Decoration(sign, spec, lblr), NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)), Fn.Identity<Carrier>)
  {
    var net := NetS.New(delay, sign, API2.Program(spec, lblr.v.interface));
    var rlblr := Embed(sign, spec, lblr);

    reveal NetD.Refines();
    forall st, trans
      ensures NetD.Consistent(sign, net, rlblr, st, trans)
    {
      reveal NetD.ConsistentInterface();
      assert NetD.Consistent(sign, net, lblr.v, st, trans);
    }
    NetD.DecoratesT(sign, net, rlblr, Fn.Identity<Carrier>);
  }

  lemma SoundnessT<Node0(!new), Node1(!new), Message0(!new), Message1(!new), Argument01(!new), Argument0(!new), Argument1(!new), Nondet(!new,00), Label01(!new), Label0(!new), Label1(!new), Interface01, Interface0, Interface1, Carrier(!new)>(
    delay: nat,
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
    siginvar: Net.State<(Node0, Node1), Copair.T<Message0, Message1>> -> bool,
    spec: API2.Coupling<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    lblr: Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>,
    id: Carrier -> Carrier)

    requires StateInvarRefines(siginvar, RefInvar(sign, spec, lblr), NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)))
    requires NetD.Refines(sign, NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)), lblr.v)
    requires NetD.Refines(Sign0(sign), NetS.New(delay, Sign0(sign), spec.0), lblr.0)
    requires NetD.Refines(Sign1(sign), NetS.New(delay, Sign1(sign), spec.1), lblr.1)
    ensures SimpleInductive.Refines(
      SimpleInductive.IdentityRefinementT(Fn.Identity<Carrier>).(invar := siginvar),
      Decorated(delay, sign, spec, lblr),
      Spec(delay, sign, spec, lblr))
  {
    Soundness<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1, Carrier>(delay, sign, siginvar, spec, lblr);
  }

  lemma Soundness<Node0(!new), Node1(!new), Message0(!new), Message1(!new), Argument01(!new), Argument0(!new), Argument1(!new), Nondet(!new,00), Label01(!new), Label0(!new), Label1(!new), Interface01, Interface0, Interface1, Carrier(!new)>(
    delay: nat,
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
    siginvar: Net.State<(Node0, Node1), Copair.T<Message0, Message1>> -> bool,
    spec: API2.Coupling<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    lblr: Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>)

    requires StateInvarRefines(siginvar, RefInvar(sign, spec, lblr), NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)))
    requires NetD.Refines(sign, NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)), lblr.v)
    requires NetD.Refines(Sign0(sign), NetS.New(delay, Sign0(sign), spec.0), lblr.0)
    requires NetD.Refines(Sign1(sign), NetS.New(delay, Sign1(sign), spec.1), lblr.1)

    ensures SimpleInductive.Refines(
      SimpleInductive.IdentityRefinementT(Fn.Identity<Carrier>).(invar := siginvar),
      Decorated(delay, sign, spec, lblr),
      Spec(delay, sign, spec, lblr))
  {
    var net := NetS.New(delay, sign, API2.Program(spec, lblr.v.interface));
    var rlblr := Embed(sign, spec, lblr);

    var cspec := Decorated(delay, sign, spec, lblr);
    var mspec := NetD.Spec(sign := sign, net := net, lblr := rlblr);
    var aspec := Spec(delay, sign, spec, lblr);

    forall st, trans
      ensures NetD.Consistent(sign, net, rlblr, st, trans)
    {
      reveal NetD.Refines();
      reveal NetD.ConsistentInterface();
      assert NetD.Consistent(sign, net, lblr.v, st, trans);
    }
    assert NetD.Refines(sign, net, rlblr) by {
      reveal NetD.Refines();
    }
    NetD.SoundnessT(sign, net, rlblr, Fn.Identity<Carrier>);

    var ref0 := SimpleInductive.IdentityRefinementT(Fn.Identity<Carrier>);
    var ref := ref0.(invar := siginvar);
    assert SimpleInductive.Refines(ref0, cspec, mspec);

    reveal SimpleInductive.Refines();
    
    forall st
      ensures SimpleInductive.RefinesInit(SimpleInductive.SafeCore(ref), cspec, aspec, st)
    {
      assert SimpleInductive.RefinesInit(SimpleInductive.SafeCore(ref0), cspec, mspec, st);
      reveal StateInvarRefines();
    }
    forall st, trans: (Label01, (Label0, Label1))
      ensures SimpleInductive.RefinesLocal(SimpleInductive.SafeCore(ref), cspec, aspec, st, trans)
    {
      var ast := ref.interp.st(st);
      var atrans := ref.interp.trans(trans);

      assert SimpleInductive.RefinesLocal(SimpleInductive.SafeCore(ref0), cspec, mspec, st, trans);

      if ref.invar(st) && cspec.invar(st, trans) {
        var xtrans := rlblr.decor.base(trans);

        var invar := Invar(
          sign,
          spec.joint.auth, spec.0.auth, spec.1.auth,
          API2.Program(spec, lblr.v.interface).run,
          spec.joint.dispatch,
          lblr.v.interface,
          lblr.v.localize,
          lblr.v.decor.base, lblr.0.decor.base, lblr.1.decor.base);

        var invar0 := Invar0(delay, Sign0(sign), spec.0, lblr);
        var invar1 := Invar1(delay, Sign1(sign), spec.1, lblr);

        var vtrans := atrans.0;
        var strans := SplitTransition(spec.joint.dispatch, sign, xtrans, lblr.v.localize(vtrans));

        assert NetD.Consistent(Sign0(sign), NetS.New(delay, Sign0(sign), spec.0), lblr.0, SplitState(st).0, strans.0) by {
          reveal NetD.Refines();
        }
        assert NetD.Consistent(Sign1(sign), NetS.New(delay, Sign1(sign), spec.1), lblr.1, SplitState(st).1, strans.1) by {
          reveal NetD.Refines();
        }
        assert NetD.Consistent(sign, NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)), lblr.v, st, xtrans) by {
          reveal NetD.Refines();
        }
        assert NetD.Consistent(sign, NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)), Embed(sign, spec, lblr), st, xtrans) by {
          reveal NetD.Refines();
        }

        assert vtrans == atrans.0;
        // assert atrans == ref.interp(st, trans).1;
        // assert vtrans == ref.interp(st, trans).1.0;

        // assert ref.interp(st, trans).1.0 == lblr.v.decor.relabel(st, trans);

        var ptrans := lblr.v.decor.base(vtrans);
        var ltrans := lblr.v.localize(vtrans);

        // assert vtrans == lblr.v.decor.relabel(st, trans);
        // assert ptrans == trans;

        if xtrans.Local? && Net.Receivable(xtrans.l) && Net.Honest(st, xtrans.dest) {
          var node := st.nodes[xtrans.dest].v;
          var recv := Net.AsReceive(sign, xtrans.l);

          assert ltrans == lblr.v.interface(node, recv) by {
            reveal NetD.ConsistentInterface();
          }

          // assert lblr.v.interface(node, recv) == spec.joint.interface(node, recv);

          // assert (ltrans == Option.Some(spec.joint.interface(node, recv)));
          // var res := Net.NextRun(sign, Base.AuthProduct(spec.joint.auth, spec.0.auth, spec.1.auth), API2.Program(spec, lblr.v.interface).run, st, trans);
          // assert res.1 == API2.Program(spec, lblr.v.interface).run(node, recv).1;
          // assert (forall i: nat | i < |res.1| :: Net.ValidAuthHonest(sign, spec.joint.auth, res.1[i]));
          reveal StateInvarRefines();
          var txs := API2.Program(spec, lblr.v.interface).run(node, recv).1;
          assert (forall i: nat | i < |txs| :: Net.ValidAuth(sign, spec.joint.auth, st.sched.pendingm, txs[i]));
        }

        assert InvarHelper(
          sign,
          spec.joint.auth, spec.0.auth, spec.1.auth,
          API2.Program(spec, lblr.v.interface).run,
          spec.joint.dispatch,
          // spec.joint.interface,
          lblr.v.interface,
          lblr.v.localize,
          lblr.v.decor.base, lblr.0.decor.base, lblr.1.decor.base,
          ast, atrans);

        assert invar(ast, atrans);

        assert mspec.invar(ast, atrans);

        reveal API2.SplitNodes0();
        reveal API2.SplitNodes1();
        reveal SplitMessages0();
        reveal SplitMessages1();

        // var vtrans := atrans.0;
        // var strans := SplitTransition(spec.joint.split, sign, trans, lblr.v.localize(vtrans));

        var ptrans0 := lblr.0.decor.base(atrans.1.0);
        assert NetD.Consistent(Sign0(sign), NetS.New(delay, Sign0(sign), spec.0), lblr.0, SplitState(st).0, strans.0) by {
          reveal NetD.Refines();
        }
        if ptrans0.Local? {
          if ptrans0.l.Fault? {
            assert NetD.Consistent(Sign0(sign), NetS.New(delay, Sign0(sign), spec.0), lblr.0, SplitState(st).0, strans.0) by {
              reveal NetD.Refines();
            }
            ValidAuth0(sign, spec.0.auth, spec.1.auth, spec.joint.auth, st.sched.pendingm, ptrans0.l.tx);
          }
        } else {
          if ptrans0.g.Tick? {
            if st.sched.stable {
              forall evt0
                ensures Net.MessageDeliveryComplete(SplitState(st).0.sched, |st.nodes|, evt0)
              {
                var evt := Net.MessageEvent(created := evt0.created, dest := evt0.dest, src := evt0.src, msg := Copair.I0(evt0.msg));
                assert Net.MessageDeliveryComplete(st.sched, |st.nodes|, evt);
              }
              forall evt
                ensures Net.TimeoutDeliveryComplete(SplitState(st).0.sched, |st.nodes|, evt)
              {
                assert Net.TimeoutDeliveryComplete(st.sched, |st.nodes|, evt);
              }
            }
          }
        }

        assert NetH.MessagesPendingAuth(API2.Program(spec, lblr.v.interface).auth, st.sched.pendingm);
        forall evt0 | evt0 in SplitState(ast).0.sched.pendingm
          ensures NetH.PendingAuth(spec.0.auth, SplitState(ast).0.sched.pendingm, evt0)
        {
          var evt := Net.MessageEvent(created := evt0.created, dest := evt0.dest, src := evt0.src, msg := Copair.I0(evt0.msg));
          assert NetH.PendingAuth(API2.Program(spec, lblr.v.interface).auth, st.sched.pendingm, evt) by { reveal NetH.MessagesPendingAuth(); }
          var auth := API2.Program(spec, lblr.v.interface).auth;
          var subs := auth(evt.msg);

          var subs0 := spec.0.auth(evt0.msg);
          forall i:nat | i < |subs0|
            ensures Net.PendingSource(SplitState(ast).0.sched.pendingm, subs0[i].0, subs0[i].1)
          {
            reveal API2.AuthProductSelf();
            assert subs0[i].0 == subs[i].0;
            assert Copair.I0(subs0[i].1) == subs[i].1;
            reveal NetH.PendingAuth();
            assert Net.PendingSource(st.sched.pendingm, subs[i].0, subs[i].1);

            var mevt :| Net.EventWithMessageFromSource(mevt, st.sched.pendingm, subs[i].0, subs[i].1);

            reveal SplitMessages0();
            reveal SplitMessages1();

            var mevt0 := Net.MessageEvent(created := mevt.created, dest := mevt.dest, src := mevt.src, msg := mevt.msg.0);
            assert Net.EventWithMessageFromSource(mevt0, SplitState(ast).0.sched.pendingm, subs0[i].0, subs0[i].1);
          }
          reveal NetH.PendingAuth();
        }
        assert NetH.MessagesPendingAuth(spec.0.auth, SplitState(ast).0.sched.pendingm) by {
          reveal NetH.MessagesPendingAuth();
        }
        assert NetD.Invar(Sign0(sign), NetS.New(delay, Sign0(sign), spec.0), lblr.0)(SplitState(ast).0, atrans.1.0);

        assert Invar0(delay, Sign0(sign), spec.0, lblr)(ast, atrans);
        assert invar0(ast, atrans);

        var ptrans1 := lblr.1.decor.base(atrans.1.1);
        assert NetD.Consistent(Sign1(sign), NetS.New(delay, Sign1(sign), spec.1), lblr.1, SplitState(st).1, strans.1) by {
          reveal NetD.Refines();
        }
        if ptrans1.Local? {
          if ptrans1.l.Fault? {
            assert NetD.Consistent(Sign1(sign), NetS.New(delay, Sign1(sign), spec.1), lblr.1, SplitState(st).1, strans.1) by {
              reveal NetD.Refines();
            }
            ValidAuth1(sign, spec.0.auth, spec.1.auth, spec.joint.auth, st.sched.pendingm, ptrans1.l.tx);
          }
        } else {
          if ptrans1.g.Tick? {
            if st.sched.stable {
              forall evt1
                ensures Net.MessageDeliveryComplete(SplitState(st).1.sched, |st.nodes|, evt1)
              {
                var evt := Net.MessageEvent(created := evt1.created, dest := evt1.dest, src := evt1.src, msg := Copair.I1(evt1.msg));
                assert Net.MessageDeliveryComplete(st.sched, |st.nodes|, evt);
              }
              forall evt
                ensures Net.TimeoutDeliveryComplete(SplitState(st).1.sched, |st.nodes|, evt)
              {
                assert Net.TimeoutDeliveryComplete(st.sched, |st.nodes|, evt);
              }
            }
          }
        }

        assert NetH.MessagesPendingAuth(API2.Program(spec, lblr.v.interface).auth, st.sched.pendingm);
        forall evt1 | evt1 in SplitState(ast).1.sched.pendingm
          ensures NetH.PendingAuth(spec.1.auth, SplitState(ast).1.sched.pendingm, evt1)
        {
          var evt := Net.MessageEvent(created := evt1.created, dest := evt1.dest, src := evt1.src, msg := Copair.I1(evt1.msg));
          assert NetH.PendingAuth(API2.Program(spec, lblr.v.interface).auth, st.sched.pendingm, evt) by { reveal NetH.MessagesPendingAuth(); }
          var auth := API2.Program(spec, lblr.v.interface).auth;
          var subs := auth(evt.msg);

          var subs1 := spec.1.auth(evt1.msg);
          forall i:nat | i < |subs1|
            ensures Net.PendingSource(SplitState(ast).1.sched.pendingm, subs1[i].0, subs1[i].1)
          {
            reveal API2.AuthProductSelf();
            assert subs1[i].0 == subs[i].0;
            assert Copair.I1(subs1[i].1) == subs[i].1;
            reveal NetH.PendingAuth();
            assert Net.PendingSource(st.sched.pendingm, subs[i].0, subs[i].1);

            var mevt :| Net.EventWithMessageFromSource(mevt, st.sched.pendingm, subs[i].0, subs[i].1);

            reveal SplitMessages0();
            reveal SplitMessages1();

            var mevt1 := Net.MessageEvent(created := mevt.created, dest := mevt.dest, src := mevt.src, msg := mevt.msg.1);
            assert Net.EventWithMessageFromSource(mevt1, SplitState(ast).1.sched.pendingm, subs1[i].0, subs1[i].1);
          }
          reveal NetH.PendingAuth();
        }
        assert NetH.MessagesPendingAuth(spec.1.auth, SplitState(ast).1.sched.pendingm) by {
          reveal NetH.MessagesPendingAuth();
        }
        // assert NetD.Invar(Sign1(sign), NetS.New(delay, Sign1(sign), spec.1), lblr.0)(SplitState(ast).1, atrans.1.1);

        assert Invar1(delay, Sign1(sign), spec.1, lblr)(ast, atrans);
        assert invar1(ast, atrans);

        assert aspec.invar(ast, atrans);
        reveal StateInvarRefines();
      }
    }
    forall less, atask, st, st', trans, trans', mu, mu'
      ensures SimpleInductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu')
    {
      assert SimpleInductive.RefinesTask(ref0, cspec, mspec, less, atask, st, st', trans, trans', mu, mu');
    }
  }

  // // TODO split this into Soundness and Decorates
  // lemma Soundness<Node0(!new), Node1(!new), Message0(!new), Message1(!new), Argument01(!new), Argument0(!new), Argument1(!new), Nondet(!new,00), Label01(!new), Label0(!new), Label1(!new), Interface01, Interface0, Interface1, Carrier(!new)>(
  //   delay: nat,
  //   sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,

  //   siginvar: Net.State<(Node0, Node1), Copair.T<Message0, Message1>> -> bool,
  //   spec: API2.Coupling<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
  //   lblr: Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>)

  //   requires StateInvarRefines(siginvar, RefInvar(sign, spec, lblr), NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)))
  //   requires NetD.Refines(sign, NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)), lblr.v)
  //   requires NetD.Refines(Sign0(sign), NetS.New(delay, Sign0(sign), spec.0), lblr.0)
  //   requires NetD.Refines(Sign1(sign), NetS.New(delay, Sign1(sign), spec.1), lblr.1)

  //   // ensures Inductive.Refines(NetD.RefinementT(Embed(sign, spec, lblr), Fn.Identity<Carrier>), BaseSpec.Embed(NetS.New(delay, sign, API2.Program(spec, lblr.v.interface))), BaseSpec.Embed(Spec(delay, sign, spec, lblr)))
  //   ensures Inductive.Refines(RefinementT(sign, spec, lblr, Fn.Identity<Carrier>), BaseSpec.Embed(NetS.New(delay, sign, API2.Program(spec, lblr.v.interface))), BaseSpec.Embed(Spec(delay, sign, spec, lblr)))
  // {
  //   NetD.SoundnessT(sign, NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)), lblr.v, Fn.Identity<Carrier>);
  //   NetD.SoundnessT(Sign0(sign), NetS.New(delay, Sign0(sign), spec.0), lblr.0, Fn.Identity<Carrier>);
  //   NetD.SoundnessT(Sign1(sign), NetS.New(delay, Sign1(sign), spec.1), lblr.1, Fn.Identity<Carrier>);

  //   forall st, trans
  //     ensures NetD.Consistent(sign, NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)), Embed(sign, spec, lblr), st, trans)
  //   {
  //     reveal NetD.Refines();
  //     assert NetD.Consistent(sign, NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)), lblr.v, st, trans);
  //   }
  //   assert NetD.Refines(sign, NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)), Embed(sign, spec, lblr)) by {
  //     reveal NetD.Refines();
  //   }
  //   NetD.SoundnessT(sign, NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)), Embed(sign, spec, lblr), Fn.Identity<Carrier>);

  //   assert Inductive.Refines(NetD.RefinementT(lblr.v, Fn.Identity<Carrier>), BaseSpec.Embed(NetS.New(delay, sign, API2.Program(spec, lblr.v.interface))), BaseSpec.Embed(NetD.Spec(sign, NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)), lblr.v)));

  //   var parent := NetD.Spec(
  //     sign := sign,
  //     net := NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)),
  //     lblr := Embed(sign, spec, lblr));

  //   // var ref := NetD.RefinementT(Embed(sign, spec, lblr), Fn.Identity<Carrier>);
  //   var ref := RefinementT(sign, spec, lblr, Fn.Identity<Carrier>);
  //   var cspec := BaseSpec.Embed(NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)));
  //   var aspec := BaseSpec.Embed(Spec(delay, sign, spec, lblr));
  //   var mspec := BaseSpec.Embed(parent);
  //   var mspec0 := BaseSpec.Embed(NetD.Spec(Sign0(sign), NetS.New(delay, Sign0(sign), spec.0), lblr.0));
  //   var mspec1 := BaseSpec.Embed(NetD.Spec(Sign1(sign), NetS.New(delay, Sign1(sign), spec.1), lblr.1));

  //   assert Inductive.Refines(NetD.RefinementT(lblr.0, Fn.Identity<Carrier>), BaseSpec.Embed(NetS.New(delay, Sign0(sign), spec.0)), mspec0);

  //   // assert ref == NetD.Refinement(Embed(sign, spec, lblr));
  //   // assert Inductive.Refines(NetD.RefinementT(Embed(sign, spec, lblr), Fn.Identity<Carrier>), cspec, mspec);
  //   reveal Inductive.Refines();

  //   assert Inductive.Refines(NetD.RefinementT(Embed(sign, spec, lblr), Fn.Identity<Carrier>), cspec, mspec);
  //   AndInvarWeaken(NetD.RefinementT(Embed(sign, spec, lblr), Fn.Identity<Carrier>), siginvar, RefInvar(sign, spec, lblr), NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)), parent);
  //   assert Inductive.Refines(ref, cspec, mspec);

  //   assert (forall less :: Order.WellFounded(less) ==> Order.WellFounded(ref.lessf(less)));
  //   forall st, trans
  //     ensures Inductive.RefinesLocal(ref, cspec, aspec, st, trans)
  //   {
  //     var (ast, atrans) := ref.interp(st, trans);

  //     assert Inductive.RefinesLocal(ref, cspec, mspec, st, trans);
  //     assert Inductive.RefinesLocal(NetD.RefinementT(lblr.0, Fn.Identity<Carrier>), BaseSpec.Embed(NetS.New(delay, Sign0(sign), spec.0)), mspec0, SplitState(ast).0, lblr.0.decor.base(atrans.1.0));
  //     // assert Inductive.RefinesLocal(ref, cspec, mspec1, st, trans);

  //     if ref.invar(st, trans) && cspec.invar(st, trans) {
  //       var invar := Invar(
  //         sign,
  //         spec.joint.auth, spec.0.auth, spec.1.auth,
  //         API2.Program(spec, lblr.v.interface).run,
  //         spec.joint.dispatch,
  //         // spec.joint.interface,
  //         lblr.v.interface,
  //         lblr.v.localize,
  //         lblr.v.decor.base, lblr.0.decor.base, lblr.1.decor.base);

  //       var invar0 := Invar0(delay, Sign0(sign), spec.0, lblr);
  //       var invar1 := Invar1(delay, Sign1(sign), spec.1, lblr);

  //       var vtrans := atrans.0;
  //       var strans := SplitTransition(spec.joint.dispatch, sign, trans, lblr.v.localize(vtrans));

  //       assert NetD.Consistent(Sign0(sign), NetS.New(delay, Sign0(sign), spec.0), lblr.0, SplitState(st).0, strans.0) by {
  //         reveal NetD.Refines();
  //       }
  //       assert NetD.Consistent(Sign1(sign), NetS.New(delay, Sign1(sign), spec.1), lblr.1, SplitState(st).1, strans.1) by {
  //         reveal NetD.Refines();
  //       }
  //       assert NetD.Consistent(sign, NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)), lblr.v, st, trans) by {
  //         reveal NetD.Refines();
  //       }
  //       assert NetD.Consistent(sign, NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)), Embed(sign, spec, lblr), st, trans) by {
  //         reveal NetD.Refines();
  //       }

  //       assert vtrans == atrans.0;
  //       assert atrans == ref.interp(st, trans).1;
  //       assert vtrans == ref.interp(st, trans).1.0;

  //       assert ref.interp(st, trans).1.0 == lblr.v.decor.relabel(st, trans);

  //       var ptrans := lblr.v.decor.base(vtrans);
  //       var ltrans := lblr.v.localize(vtrans);

  //       assert vtrans == lblr.v.decor.relabel(st, trans);
  //       assert ptrans == trans;

  //       if trans.Local? && Net.Receivable(trans.l) && Net.Honest(st, trans.dest) {
  //         var node := st.nodes[trans.dest].v;
  //         var recv := Net.AsReceive(sign, trans.l);

  //         assert ltrans == Option.Some(lblr.v.interface(node, recv));

  //         // assert lblr.v.interface(node, recv) == spec.joint.interface(node, recv);

  //         // assert (ltrans == Option.Some(spec.joint.interface(node, recv)));
  //         // var res := Net.NextRun(sign, Base.AuthProduct(spec.joint.auth, spec.0.auth, spec.1.auth), API2.Program(spec, lblr.v.interface).run, st, trans);
  //         // assert res.1 == API2.Program(spec, lblr.v.interface).run(node, recv).1;
  //         // assert (forall i: nat | i < |res.1| :: Net.ValidAuthHonest(sign, spec.joint.auth, res.1[i]));
  //         var txs := API2.Program(spec, lblr.v.interface).run(node, recv).1;
  //         assert (forall i: nat | i < |txs| :: Net.ValidAuth(sign, spec.joint.auth, st.sched.pendingm, txs[i]));
  //       }

  //       assert InvarHelper(
  //         sign,
  //         spec.joint.auth, spec.0.auth, spec.1.auth,
  //         API2.Program(spec, lblr.v.interface).run,
  //         spec.joint.dispatch,
  //         // spec.joint.interface,
  //         lblr.v.interface,
  //         lblr.v.localize,
  //         lblr.v.decor.base, lblr.0.decor.base, lblr.1.decor.base,
  //         ast, atrans);

  //       assert invar(ast, atrans);

  //       assert parent.invar(ast, atrans);

  //       reveal API2.SplitNodes0();
  //       reveal API2.SplitNodes1();
  //       reveal SplitMessages0();
  //       reveal SplitMessages1();

  //       // var vtrans := atrans.0;
  //       // var strans := SplitTransition(spec.joint.split, sign, trans, lblr.v.localize(vtrans));

  //       var ptrans0 := lblr.0.decor.base(atrans.1.0);
  //       assert NetD.Consistent(Sign0(sign), NetS.New(delay, Sign0(sign), spec.0), lblr.0, SplitState(st).0, strans.0) by {
  //         reveal NetD.Refines();
  //       }
  //       if ptrans0.Local? {
  //         if ptrans0.l.Fault? {
  //           assert NetD.Consistent(Sign0(sign), NetS.New(delay, Sign0(sign), spec.0), lblr.0, SplitState(st).0, strans.0) by {
  //             reveal NetD.Refines();
  //           }
  //           ValidAuth0(sign, spec.0.auth, spec.1.auth, spec.joint.auth, st.sched.pendingm, ptrans0.l.tx);
  //         }
  //       } else {
  //         if ptrans0.g.Tick? {
  //           if st.sched.stable {
  //             forall evt0
  //               ensures Net.MessageDeliveryComplete(SplitState(st).0.sched, |st.nodes|, evt0)
  //             {
  //               var evt := Net.MessageEvent(created := evt0.created, dest := evt0.dest, src := evt0.src, msg := Copair.I0(evt0.msg));
  //               assert Net.MessageDeliveryComplete(st.sched, |st.nodes|, evt);
  //             }
  //             forall evt
  //               ensures Net.TimeoutDeliveryComplete(SplitState(st).0.sched, |st.nodes|, evt)
  //             {
  //               assert Net.TimeoutDeliveryComplete(st.sched, |st.nodes|, evt);
  //             }
  //           }
  //         }
  //       }

  //       assert invar0(ast, atrans);

  //       var ptrans1 := lblr.1.decor.base(atrans.1.1);
  //       assert NetD.Consistent(Sign1(sign), NetS.New(delay, Sign1(sign), spec.1), lblr.1, SplitState(st).1, strans.1) by {
  //         reveal NetD.Refines();
  //       }
  //       if ptrans1.Local? {
  //         if ptrans1.l.Fault? {
  //           assert NetD.Consistent(Sign1(sign), NetS.New(delay, Sign1(sign), spec.1), lblr.1, SplitState(st).1, strans.1) by {
  //             reveal NetD.Refines();
  //           }
  //           ValidAuth1(sign, spec.0.auth, spec.1.auth, spec.joint.auth, st.sched.pendingm, ptrans1.l.tx);
  //         }
  //       } else {
  //         if ptrans1.g.Tick? {
  //           if st.sched.stable {
  //             forall evt1
  //               ensures Net.MessageDeliveryComplete(SplitState(st).1.sched, |st.nodes|, evt1)
  //             {
  //               var evt := Net.MessageEvent(created := evt1.created, dest := evt1.dest, src := evt1.src, msg := Copair.I1(evt1.msg));
  //               assert Net.MessageDeliveryComplete(st.sched, |st.nodes|, evt);
  //             }
  //             forall evt
  //               ensures Net.TimeoutDeliveryComplete(SplitState(st).1.sched, |st.nodes|, evt)
  //             {
  //               assert Net.TimeoutDeliveryComplete(st.sched, |st.nodes|, evt);
  //             }
  //           }
  //         }
  //       }

  //       assert invar1(ast, atrans);

  //       assert aspec.invar(ast, atrans);
  //     }
  //   }
  //   forall st, st', trans, trans'
  //     ensures Inductive.RefinesLocal2(ref, cspec, aspec, st, st', trans, trans')
  //   {
  //     assert Inductive.RefinesLocal2(ref, cspec, mspec, st, st', trans, trans');
  //   }
  //   forall less, atask, st, st', trans, trans', mu, mu'
  //     ensures Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu')
  //   {
  //     assert Inductive.RefinesTask(ref, cspec, mspec, less, atask, st, st', trans, trans', mu, mu');
  //   }
  //   assert Inductive.Refines(ref, cspec, aspec);
  // }

}

module HelperNet2ProductReimplement {
  import Fn = Function
  import Copair
  import Option

  import Inductive = SimpleInductive

  // import Monolith = Net2Monolith
  import Base = DecoratedNet2Monolith

  import API2
  import Net = Network
  import NetD = DecoratedNetwork

  import Reimplement

  import BaseSpec = SimpleSpec

  type State<Node0, Node1, Message0(==), Message1(==)> =
    (Net.State<Node0, Message0>, Net.State<Node1, Message1>)
  type Task<Message0, Message1> = Base.Task<Message0, Message1>

  // ghost function Interpret(st: Base.State) : State {
  //   Base.SplitState(st)
  // }

  ghost function {:opaque} MergeNodesHelper<Node0, Node1>(nodes0: seq<Option.T<Node0>>, nodes1: seq<Option.T<Node1>>) : seq<Option.T<(Node0, Node1)>> {
    if |nodes0| == |nodes1| then
      seq(|nodes0|, (i: nat) requires i < |nodes0| => if nodes0[i].Some? && nodes1[i].Some? then Option.Some((nodes0[i].v, nodes1[i].v)) else Option.None)
    else
      []
  }

  ghost function MergeNodes<Node0, Node1>(nodes0: seq<Option.T<Node0>>, nodes1: seq<Option.T<Node1>>) : seq<Option.T<(Node0, Node1)>> {
    if |nodes0| == |nodes1| then
      MergeNodesHelper(nodes0, nodes1)
    else
      []
  }

  ghost function {:opaque} MergeMessages0<Message0, Message1>(msgs0: set<Net.MessageEvent<Message0>>) : set<Net.MessageEvent<Copair.T<Message0, Message1>>> {
    set evt | evt in msgs0 :: Net.MessageEvent(created := evt.created, dest := evt.dest, src := evt.src, msg := Copair.I0(evt.msg))
  }

  ghost function {:opaque} MergeMessages1<Message0, Message1>(msgs1: set<Net.MessageEvent<Message1>>) : set<Net.MessageEvent<Copair.T<Message0, Message1>>> {
    set evt | evt in msgs1 :: Net.MessageEvent(created := evt.created, dest := evt.dest, src := evt.src, msg := Copair.I1(evt.msg))
  }

  ghost function MergeMessages<Message0, Message1>(
    msgs0: set<Net.MessageEvent<Message0>>,
    msgs1: set<Net.MessageEvent<Message1>>)
    : set<Net.MessageEvent<Copair.T<Message0, Message1>>>
  {
    MergeMessages0(msgs0) + MergeMessages1(msgs1)
  }

  ghost function Invert(st: State) : Base.State {
    var pendingm := MergeMessages(st.0.sched.pendingm, st.1.sched.pendingm);
    var donem := MergeMessages(st.0.sched.donem, st.1.sched.donem);
    var sched := Net.Schedule(st.0.sched.delay, st.0.sched.time, st.0.sched.stable, pendingm, st.0.sched.pendingt, donem, st.0.sched.donet);
    Net.State(sched := sched, nodes := MergeNodes(st.0.nodes, st.1.nodes))
  }

  ghost function Refinement() : Reimplement.Refinement<Base.State, State> {
    Reimplement.Refinement(interp := Base.SplitState, invert := Invert)
  }

  type Spec<!Label01, !Label0, !Label1, !Node0, !Node1, !Message0, !Message1> =
    BaseSpec.T<State<Node0, Node1, Message0, Message1>, (Label01, (Label0, Label1)), Net.Task<Copair.T<Message0, Message1>>>

  ghost function Split<Label01(!new), Label0(!new), Label1(!new), Node0(!new), Node1(!new), Message0(!new), Message1(!new)>(spec: Base.SpecT) : Spec {
    Reimplement.Spec(Refinement(), spec)
  }

  lemma RefinesHelper(st: Base.State)
    ensures Invert(Base.SplitState(st)).sched == st.sched
  {
    reveal Base.SplitMessages0();
    reveal Base.SplitMessages1();
    reveal MergeMessages0();
    reveal MergeMessages1();

    forall evt | evt in st.sched.pendingm
      ensures evt in Invert(Base.SplitState(st)).sched.pendingm
    {
      if evt.msg.I0? {
        assert Net.MessageEvent(created := evt.created, dest := evt.dest, src := evt.src, msg := evt.msg.0) in Base.SplitState(st).0.sched.pendingm;
      } else {
        assert Net.MessageEvent(created := evt.created, dest := evt.dest, src := evt.src, msg := evt.msg.1) in Base.SplitState(st).1.sched.pendingm;
      }
    }

    forall evt | evt in st.sched.donem
      ensures evt in Invert(Base.SplitState(st)).sched.donem
    {
      if evt.msg.I0? {
        assert Net.MessageEvent(created := evt.created, dest := evt.dest, src := evt.src, msg := evt.msg.0) in Base.SplitState(st).0.sched.donem;
      } else {
        assert Net.MessageEvent(created := evt.created, dest := evt.dest, src := evt.src, msg := evt.msg.1) in Base.SplitState(st).1.sched.donem;
      }
    }
  }

  lemma Refines<Label01(!new), Label0(!new), Label1(!new), Node0(!new), Node1(!new), Message0(!new), Message1(!new), Carrier(!new)>(spec: Base.SpecT, id: Carrier -> Carrier)
    ensures Inductive.Refines(Reimplement.EmbedT(Refinement(), Fn.Identity<Carrier>), spec, Split(spec))
    // delay: nat,
    // sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,

    // spec: Monolith.T<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    // lblr: Base.Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>)

    // ensures var spec := Base.Embed(delay, sign, spec, lblr);
    //   Inductive.Refines(Reimplement.EmbedT(Refinement(), Fn.Identity<Carrier>), spec, Spec(spec))
  {
    // var spec := Base.Embed(delay, sign, spec, lblr);
    // var id: Carrier -> Carrier := Fn.Identity;
    var ref := Refinement();
    reveal Reimplement.Inverse();
    assert ref.interp == Base.SplitState;
    forall st
      ensures Invert(ref.interp(st)) == st
    {
      assert Invert(ref.interp(st)).nodes == st.nodes by {
        reveal API2.SplitNodes0();
        reveal API2.SplitNodes1();
        reveal MergeNodesHelper();
      }

      RefinesHelper(st);
    }
    Reimplement.RefinesT(ref, spec, id);
  }
}

module HelperNet2ProductRetask {
  import Fn = Function
  import Copair
  import Option

  import Inductive = SimpleInductive

  // import Monolith = Net2Monolith
  import Base = HelperNet2ProductReimplement

  import Net = Network
  import NetD = HelperNet2ProductReimplement

  import Retask

  import BaseSpec = SimpleSpec

  type State<Node0, Node1, Message0(==), Message1(==)> = Base.State
  type Task<Message0, Message1> = Copair.T<Net.Task<Message0>, Net.Task<Message1>>

  ghost function Interpret(task: Base.Task) : Task {
    if task.TickF? then
      Copair.I0(Net.TickF)
    else if task.StabilizeF? then
      Copair.I0(Net.StabilizeF)
    else if task.TimeoutF? then
      var evt := Net.TimeoutEvent(created := task.tevt.created, dest := task.tevt.dest);
      Copair.I0(Net.TimeoutF(evt))
    else
      assert task.MessageF?;
      if task.mevt.msg.I0? then
        var evt := Net.MessageEvent(created := task.mevt.created, dest := task.mevt.dest, src := task.mevt.src, msg := task.mevt.msg.0);
        Copair.I0(Net.MessageF(evt))
      else
        var evt := Net.MessageEvent(created := task.mevt.created, dest := task.mevt.dest, src := task.mevt.src, msg := task.mevt.msg.1);
        Copair.I1(Net.MessageF(evt))
  }

  ghost function Invert(task: Task) : Base.Task {
    if (task.I0? && task.0.TickF?) || (task.I1? && task.1.TickF?) then
      Net.TickF
    else if (task.I0? && task.0.StabilizeF?) || (task.I1? && task.1.StabilizeF?) then
      Net.StabilizeF
    else if (task.I0? && task.0.TimeoutF?) || (task.I1? && task.1.TimeoutF?) then
      var created := if task.I0? then task.0.tevt.created else task.1.tevt.created;
      var dest := if task.I0? then task.0.tevt.dest else task.1.tevt.dest;
      var evt := Net.TimeoutEvent(created := created, dest := dest);
      Net.TimeoutF(evt)
    else
      if task.I0? then
        var evt := Net.MessageEvent(created := task.0.mevt.created, dest := task.0.mevt.dest, src := task.0.mevt.src, msg := Copair.I0(task.0.mevt.msg));
        Net.MessageF(evt)
      else
        var evt := Net.MessageEvent(created := task.1.mevt.created, dest := task.1.mevt.dest, src := task.1.mevt.src, msg := Copair.I1(task.1.mevt.msg));
        Net.MessageF(evt)
  }

  ghost function Refinement<Message0, Message1>() : Retask.Refinement<Base.Task, Task> {
    Retask.Refinement(interp := Interpret, invert := Invert)
  }

  type Spec<!Label01, !Label0, !Label1, !Node0, !Node1, !Message0, !Message1> =
    BaseSpec.T<State<Node0, Node1, Message0, Message1>, (Label01, (Label0, Label1)), Task<Message0, Message1>>

  ghost function Split<Label01(!new), Label0(!new), Label1(!new), Node0(!new), Node1(!new), Message0(!new), Message1(!new)>(spec: Base.Spec) : Spec {
    Retask.Spec(Invert<Message0, Message1>, spec)
  }

  lemma Refines<Label01(!new), Label0(!new), Label1(!new), Node0(!new), Node1(!new), Message0(!new), Message1(!new), Carrier(!new)>(spec: Base.Spec, id: Carrier -> Carrier)
    ensures Inductive.Refines(Retask.EmbedT(Refinement(), Fn.Identity<Carrier>), spec, Split(spec))
  {
    var ref := Refinement();
    reveal Retask.Inverse();
    assert ref.interp == Interpret;
    forall task
      ensures Invert(ref.interp(task)) == task
    {
    }
    Retask.RefinesT(ref, spec, id);
  }
}

module HelperNet2ProductRefit {
  import Copair
  import Fn = Function

  import Inductive = SimpleInductive
  import Refit
  import Reimplement
  import Retask
  import BaseSpec = SimpleSpec

  import API2
  import Net = Network
  
  // import Monolith = Net2Monolith
  import MonolithD = DecoratedNet2Monolith
  import Base1 = HelperNet2ProductReimplement
  import Base2 = HelperNet2ProductRetask

  type State<Node0, Node1, Message0(==), Message1(==)> = Base1.State<Node0, Node1, Message0, Message1>
  type Task<Message0, Message1> = Base2.Task<Message0, Message1>

  function Interpret<Label01, Label0, Label1>(trans: (Label01, (Label0, Label1))) : (Label0, Label1) {
    trans.1
  }

  function Invert<Label01, Label0, Label1>(
    merge: ((Label0, Label1)) -> Label01)
    : ((Label0, Label1)) -> (Label01, (Label0, Label1))
  {
    (trans: (Label0, Label1)) => (merge(trans), trans)
  }

  type Spec<!Label01, !Label0, !Label1, !Node0, !Node1, !Message0, !Message1> =
    BaseSpec.T<State<Node0, Node1, Message0, Message1>, (Label0, Label1), Task<Message0, Message1>>

  ghost function RefinementHelper<Label01, Label0, Label1>(
    merge: ((Label0, Label1)) -> Label01)
    : Refit.Refinement<(Label01, (Label0, Label1)), (Label0, Label1)>
  {
    Refit.Refinement(interp := Interpret, invert := Invert(merge))
  }

  ghost function SplitHelper<Label01(!new), Label0(!new), Label1(!new), Node0(!new), Node1(!new), Message0(!new), Message1(!new)>(
    merge: ((Label0, Label1)) -> Label01,
    spec: Base2.Spec)
    : Spec
  {
    Refit.Spec(RefinementHelper(merge), spec)
  }

  // ghost predicate {:opaque} MergeSplit<Node0, Node1, Message0(!new), Message1(!new), Label01(!new), Argument01, Argument0, Argument1, Nondet(!new,00), Interface01, Interface0, Interface1, Label0(!new), Label1(!new)>(
  //   sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
  //   split: API2.Dispatch<Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
  //   lblr: MonolithD.Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>,
  //   merge: ((Label0, Label1)) -> Label01)
  // {
  //   forall trans01, trans0, trans1 | SplitTransition(sign, split, lblr)((trans01, (trans0, trans1))) :: trans01 == merge((trans0, trans1))
  // }
    
  // ghost function SplitTransition<Node0, Node1, Message0(!new), Message1(!new), Label01(!new), Argument01, Argument0, Argument1, Nondet(!new,00), Interface01, Interface0, Interface1, Label0(!new), Label1(!new)>(
  //   sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
  //   split: API2.Dispatch<Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
  //   lblr: MonolithD.Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>)
  //   : ((Label01, (Label0, Label1))) -> bool
  // {
  //   (trans: (Label01, (Label0, Label1))) =>
  //     var strans := MonolithD.SplitTransition(split, sign, lblr.v.decor.base(trans.0), lblr.v.localize(trans.0)); 
  //     (lblr.0.decor.base(trans.1.0), lblr.1.decor.base(trans.1.1)) == strans
  // }

  ghost function Split<Label01(!new), Label0(!new), Label1(!new), Node0(!new), Node1(!new), Message0(!new), Message1(!new)>(
    spec: MonolithD.SpecT,
    merge: ((Label0, Label1)) -> Label01)
    : Spec
  {
    SplitHelper(merge, Base2.Split(Base1.Split(spec)))
  }

  // lemma Temp3<Node0, Node1, Message0(!new), Message1(!new), Label01(!new), Argument01, Argument0, Argument1, Nondet(!new,00), Interface01, Interface0, Interface1, Label0(!new), Label1(!new)>(
  //   delay: nat,
  //   sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
  //   spec: API2.Coupling<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
  //   // split: API2.Dispatch<Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
  //   lblr: MonolithD.Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>,

  //   st: Net.State<(Node0, Node1), Copair.T<Message0, Message1>>,
  //   trans01: Label01,
  //   trans0: Label0,
  //   trans1: Label1)

  //   requires MonolithD.Spec(delay, sign, spec, lblr).invar(st, (trans01, (trans0, trans1)))
  //   ensures Temp2(sign, spec.joint.dispatch, lblr, st, trans01, trans0, trans1)
  // {
  // }

  ghost predicate ValidTransition<Node0, Node1, Message0(!new), Message1(!new), Label01(!new), Argument01, Argument0, Argument1, Nondet(!new,00), Interface01, Interface0, Interface1, Label0(!new), Label1(!new)>(
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
    split: API2.Dispatch<Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    lblr: MonolithD.Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>,

    st: Net.State<(Node0, Node1), Copair.T<Message0, Message1>>,
    trans01: Label01,
    trans0: Label0,
    trans1: Label1)
  {
    var strans := MonolithD.SplitTransition(split, sign, lblr.v.decor.base(trans01), lblr.v.localize(trans01));
    var stx := MonolithD.SplitState(st);
    && ((lblr.0.decor.base(trans0), lblr.1.decor.base(trans1)) == strans)
    && (trans01 == lblr.v.decor.relabel(st, lblr.v.decor.base(trans01)))
    && (trans0 == lblr.0.decor.relabel(stx.0, lblr.0.decor.base(trans0)))
    && (trans1 == lblr.1.decor.relabel(stx.1, lblr.1.decor.base(trans1)))
  }

  ghost predicate {:opaque} MergeInverts<Node0(!new), Node1(!new), Message0(!new), Message1(!new), Label01(!new), Argument01, Argument0, Argument1, Nondet(!new,00), Interface01, Interface0, Interface1, Label0(!new), Label1(!new)>(
    delay: nat,
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
    spec: API2.Coupling<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    // split: API2.Dispatch<Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    lblr: MonolithD.Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>,
    merge: ((Label0, Label1)) -> Label01)
  {
    var cspec := MonolithD.Spec(delay, sign, spec, lblr);
    forall st, trans | cspec.invar(st, trans) :: trans.0 == merge(trans.1)
    // forall st, trans01, trans0, trans1 | ValidTransition(sign, split, lblr, st, trans01, trans0, trans1) :: trans01 == merge((trans0, trans1))
  }

  lemma RefinesT<Node0(!new), Node1(!new), Message0(!new), Message1(!new), Argument01, Argument0, Argument1, Nondet(!new,00), Label01(!new), Label0(!new), Label1(!new), Interface01, Interface0, Interface1, Carrier(!new)>(
    delay: nat,
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
    spec: API2.Coupling<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    lblr: MonolithD.Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>,
    merge: ((Label0, Label1)) -> Label01,
    id: Carrier -> Carrier)

    requires MergeInverts(delay, sign, spec, lblr, merge)
    // requires MergeSplit(sign, spec.joint.dispatch, lblr, merge)
    ensures var cspec := MonolithD.Spec(delay, sign, spec, lblr);
      var refst := Reimplement.EmbedT(Base1.Refinement(), Fn.Identity<Carrier>);
      var reftask := Retask.EmbedT(Base2.Refinement(), Fn.Identity<Carrier>);
      var reftrans := Refit.EmbedT(RefinementHelper(merge), Fn.Identity<Carrier>);
      var ref := Inductive.Compose(Inductive.Compose(refst, reftask), reftrans);
      Inductive.Refines(ref, cspec, Split(cspec, merge))
  {
    var cspec := MonolithD.Spec(delay, sign, spec, lblr);
    var refst := Reimplement.EmbedT(Base1.Refinement(), Fn.Identity<Carrier>);
    Base1.Refines(cspec, Fn.Identity<Carrier>);
    assert Inductive.Refines(refst, cspec, Base1.Split(cspec));

    var reftask := Retask.EmbedT(Base2.Refinement(), Fn.Identity<Carrier>);
    Base2.Refines(Base1.Split(cspec), Fn.Identity<Carrier>);
    assert Inductive.Refines(reftask, Base1.Split(cspec), Base2.Split(Base1.Split(cspec)));
    Inductive.Transitivity(refst, reftask, cspec, Base1.Split(cspec), Base2.Split(Base1.Split(cspec)));
    assert Inductive.Refines(Inductive.Compose(refst, reftask), cspec, Base2.Split(Base1.Split(cspec)));

    var reftrans := Refit.EmbedT(RefinementHelper(merge), Fn.Identity<Carrier>);

    // forall trans: (Label01, (Label0, Label1)) | SplitTransition(sign, spec.joint.dispatch, lblr)(trans)
    //   ensures Refit.Inverts(RefinementHelper(merge), trans)
    // {
    //   reveal MergeSplit();
    //   assert trans.0 == merge((trans.1.0, trans.1.1));
    // }

    reveal MergeInverts();
    // forall st, trans | cspec.invar(st, trans)
    //   ensures Refit.Inverts(RefinementHelper(merge), trans)
    // {
    //   // Temp3(delay, sign, spec, lblr, st, trans.0, trans.1.0, trans.1.1);
    //   assert ValidTransition(sign, spec.joint.dispatch, lblr, st, trans.0, trans.1.0, trans.1.1);
    // }

    reveal Refit.Inverse();
    // reveal Refit.TransInvar();
    Refit.RefinesT(RefinementHelper(merge), Base2.Split(Base1.Split(cspec)), Fn.Identity<Carrier>);
    assert Inductive.Refines(reftrans, Base2.Split(Base1.Split(cspec)), SplitHelper(merge, Base2.Split(Base1.Split(cspec))));
    Inductive.Transitivity(Inductive.Compose(refst, reftask), reftrans, cspec, Base2.Split(Base1.Split(cspec)), SplitHelper(merge, Base2.Split(Base1.Split(cspec))));
  }
}

// module HelperNet2ProductRefit {
//   import Copair
//   import Fn = Function

//   import Inductive = SimpleInductive
//   import Refit
//   import Reimplement
//   import Retask
//   import BaseSpec = SimpleSpec

//   import API2
//   import Net = Network
  
//   // import Monolith = Net2Monolith
//   import MonolithD = DecoratedNet2Monolith
//   import Base1 = HelperNet2ProductReimplement
//   import Base2 = HelperNet2ProductRetask

//   type State<Node0, Node1, Message0(==), Message1(==)> = Base1.State<Node0, Node1, Message0, Message1>
//   type Task<Message0, Message1> = Base2.Task<Message0, Message1>

//   function Interpret<Label01, Label0, Label1>(trans: (Label01, (Label0, Label1))) : (Label0, Label1) {
//     trans.1
//   }

//   function Invert<Label01, Label0, Label1>(
//     merge: ((Label0, Label1)) -> Label01)
//     : ((Label0, Label1)) -> (Label01, (Label0, Label1))
//   {
//     (trans: (Label0, Label1)) => (merge(trans), trans)
//   }

//   type Spec<!Label01, !Label0, !Label1, !Node0, !Node1, !Message0, !Message1> =
//     BaseSpec.T<State<Node0, Node1, Message0, Message1>, (Label0, Label1), Task<Message0, Message1>>

//   ghost function RefinementHelper<Label01, Label0, Label1>(
//     merge: ((Label0, Label1)) -> Label01)
//     : Refit.Refinement<(Label01, (Label0, Label1)), (Label0, Label1)>
//   {
//     Refit.Refinement(interp := Interpret, invert := Invert(merge))
//   }

//   ghost function SplitHelper<Label01(!new), Label0(!new), Label1(!new), Node0(!new), Node1(!new), Message0(!new), Message1(!new)>(
//     merge: ((Label0, Label1)) -> Label01,
//     spec: Base2.Spec)
//     : Spec
//   {
//     Refit.Spec(RefinementHelper(merge), spec)
//   }

//   ghost predicate {:opaque} MergeSplit<Node0, Node1, Message0(!new), Message1(!new), Label01(!new), Argument01, Argument0, Argument1, Nondet(!new,00), Interface01, Interface0, Interface1, Label0(!new), Label1(!new)>(
//     sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
//     split: API2.Dispatch<Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
//     lblr: MonolithD.Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>,
//     merge: ((Label0, Label1)) -> Label01)
//   {
//     forall trans01, trans0, trans1 | SplitTransition(sign, split, lblr)((trans01, (trans0, trans1))) :: trans01 == merge((trans0, trans1))
//   }
    
//   ghost function SplitTransition<Node0, Node1, Message0(!new), Message1(!new), Label01(!new), Argument01, Argument0, Argument1, Nondet(!new,00), Interface01, Interface0, Interface1, Label0(!new), Label1(!new)>(
//     sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
//     split: API2.Dispatch<Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
//     lblr: MonolithD.Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>)
//     : ((Label01, (Label0, Label1))) -> bool
//   {
//     (trans: (Label01, (Label0, Label1))) =>
//       var strans := MonolithD.SplitTransition(split, sign, lblr.v.decor.base(trans.0), lblr.v.localize(trans.0)); 
//       (lblr.0.decor.base(trans.1.0), lblr.1.decor.base(trans.1.1)) == strans
//   }

//   ghost function Split<Label01(!new), Label0(!new), Label1(!new), Node0(!new), Node1(!new), Message0(!new), Message1(!new)>(
//     spec: MonolithD.SpecT,
//     merge: ((Label0, Label1)) -> Label01)
//     : Spec
//   {
//     SplitHelper(merge, Base2.Split(Base1.Split(spec)))
//   }

//   lemma RefinesT<Node0(!new), Node1(!new), Message0(!new), Message1(!new), Argument01, Argument0, Argument1, Nondet(!new,00), Label01(!new), Label0(!new), Label1(!new), Interface01, Interface0, Interface1, Carrier(!new)>(
//     delay: nat,
//     sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
//     spec: API2.Coupling<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
//     lblr: MonolithD.Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>,
//     merge: ((Label0, Label1)) -> Label01,
//     id: Carrier -> Carrier)

//     requires MergeSplit(sign, spec.joint.dispatch, lblr, merge)
//     ensures var cspec := MonolithD.Spec(delay, sign, spec, lblr);
//       var refst := Reimplement.EmbedT(Base1.Refinement(), Fn.Identity<Carrier>);
//       var reftask := Retask.EmbedT(Base2.Refinement(), Fn.Identity<Carrier>);
//       var reftrans := Refit.EmbedT(RefinementHelper(merge), Fn.Identity<Carrier>);
//       var ref := Inductive.Compose(Inductive.Compose(refst, reftask), reftrans);
//       Inductive.Refines(ref, cspec, Split(cspec, merge))
//   {
//     var cspec := MonolithD.Spec(delay, sign, spec, lblr);
//     var refst := Reimplement.EmbedT(Base1.Refinement(), Fn.Identity<Carrier>);
//     Base1.Refines(cspec, Fn.Identity<Carrier>);
//     assert Inductive.Refines(refst, cspec, Base1.Split(cspec));

//     var reftask := Retask.EmbedT(Base2.Refinement(), Fn.Identity<Carrier>);
//     Base2.Refines(Base1.Split(cspec), Fn.Identity<Carrier>);
//     assert Inductive.Refines(reftask, Base1.Split(cspec), Base2.Split(Base1.Split(cspec)));
//     Inductive.Transitivity(refst, reftask, cspec, Base1.Split(cspec), Base2.Split(Base1.Split(cspec)));
//     assert Inductive.Refines(Inductive.Compose(refst, reftask), cspec, Base2.Split(Base1.Split(cspec)));

//     var reftrans := Refit.EmbedT(RefinementHelper(merge), Fn.Identity<Carrier>);

//     forall trans: (Label01, (Label0, Label1)) | SplitTransition(sign, spec.joint.dispatch, lblr)(trans)
//       ensures Refit.Inverts(RefinementHelper(merge), trans)
//     {
//       reveal MergeSplit();
//       assert trans.0 == merge((trans.1.0, trans.1.1));
//     }
//     reveal Refit.Inverse();
//     reveal Refit.TransInvar();
//     Refit.RefinesT(RefinementHelper(merge), Base2.Split(Base1.Split(cspec)), SplitTransition(sign, spec.joint.dispatch, lblr), Fn.Identity<Carrier>);
//     assert Inductive.Refines(reftrans, Base2.Split(Base1.Split(cspec)), SplitHelper(merge, Base2.Split(Base1.Split(cspec))));
//     Inductive.Transitivity(Inductive.Compose(refst, reftask), reftrans, cspec, Base2.Split(Base1.Split(cspec)), SplitHelper(merge, Base2.Split(Base1.Split(cspec))));
//   }
// }

module DecoratedNet2Parallel {
  import Fn = Function
  import Copair
  import Option

  import API
  import API2
  import Net = Network
  import BaseSpec = SimpleSpec
  import NetS = SimpleNetwork
  import NetD = DecoratedNetwork
  // import NetX = Placeholder
  import NetH = NetworkHelper

  import Order
  import Abstraction = SimpleSpecAbstraction
  import Inductive = SimpleInductive
  import Decor = Decoration
  import Pair = SpecPair
  import Refit
  import Reimplement
  import Retask

  // import Monolith = Net2Monolith
  import MonolithD = DecoratedNet2Monolith
  import Base1 = HelperNet2ProductReimplement
  import Base2 = HelperNet2ProductRetask
  import Base = HelperNet2ProductRefit

  type SpecT<!Label0, !Label1, !Node0, !Node1, !Message0, !Message1> =
    BaseSpec.T<(Net.State<Node0, Message0>, Net.State<Node1, Message1>), (Label0, Label1), Copair.T<Net.Task<Message0>, Net.Task<Message1>>>

  ghost predicate MessagesPendingAuth<Node0, Node1, Message0(!new), Message1(!new), Nondet(!new)>(
    auth: API.Auth<Copair.T<Message0, Message1>, Nondet>, 
    st: (Net.State<Node0, Message0>, Net.State<Node1, Message1>))
  {
    var pendingm := Base1.MergeMessages(st.0.sched.pendingm, st.1.sched.pendingm);
    NetH.MessagesPendingAuth(auth, pendingm)
  }

  ghost function Invar<Node0, Node1, Message0(!new), Message1(!new), Argument01, Argument0, Argument1, Nondet(!new,00), Label01, Label0, Label1, Interface01>(
    prev: ((Net.State<Node0, Message0>, Net.State<Node1, Message1>), (Label0, Label1)) -> bool,

    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,

    run0: API.Run<Node0, Message0, Argument0, Nondet>,
    run1: API.Run<Node1, Message1, Argument1, Nondet>,

    physical0: Label0 -> Net.Transition<Message0, Argument0, Nondet>,
    physical1: Label1 -> Net.Transition<Message1, Argument1, Nondet>,

    physical: Label01 -> Net.Transition<Copair.T<Message0, Message1>, Argument01, Nondet>,
    localize: Label01 -> Option.T<Interface01>,

    joint: API2.Sync<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,

    merge: ((Label0, Label1)) -> Label01)
    : ((Net.State<Node0, Message0>, Net.State<Node1, Message1>), (Label0, Label1)) -> bool
  {
    (st: (Net.State<Node0, Message0>, Net.State<Node1, Message1>), lbl: (Label0, Label1)) =>
      && prev(st, lbl)
      && MessagesPendingAuth(joint.auth, st)
      && MergeSplit(sign, physical0, physical1, physical, localize, joint.dispatch, merge, lbl)
      && Auth(sign, joint.auth, run0, run1, physical0, physical1, st, lbl)
  }

  ghost predicate Auth<Node0, Node1, Message0(!new), Message1(!new), Argument0, Argument1, Nondet(!new,00), Label0, Label1>(
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
    auth: API.Auth<Copair.T<Message0, Message1>, Nondet>,

    run0: API.Run<Node0, Message0, Argument0, Nondet>,
    run1: API.Run<Node1, Message1, Argument1, Nondet>,

    physical0: Label0 -> Net.Transition<Message0, Argument0, Nondet>,
    physical1: Label1 -> Net.Transition<Message1, Argument1, Nondet>,

    st: (Net.State<Node0, Message0>, Net.State<Node1, Message1>),
    lbl: (Label0, Label1))
  {

    var sign1 := MonolithD.Sign1(sign);

    && Auth0(sign, auth, run0, st, physical0(lbl.0))
    && Auth1(sign, auth, run1, st, physical1(lbl.1))
  }

  ghost predicate {:opaque} Auth0<Node0, Node1, Message0(!new), Message1(!new), Argument0, Nondet(!new,00)>(
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
    auth: API.Auth<Copair.T<Message0, Message1>, Nondet>,
    run0: API.Run<Node0, Message0, Argument0, Nondet>,
    st: (Net.State<Node0, Message0>, Net.State<Node1, Message1>),
    trans0: Net.Transition<Message0, Argument0, Nondet>)
  {
    (
      && trans0.Local?
      && trans0.dest < |st.0.nodes|
      && (trans0.l.Fault? || Net.Receivable(trans0.l))
      && (trans0.l.Fault? != Net.Honest(st.0, trans0.dest))
    )
    ==>
    if trans0.l.Fault? then
      Net.ValidAuth(sign, auth, Base1.MergeMessages(st.0.sched.pendingm, st.1.sched.pendingm), API.Transmit(dest := trans0.l.tx.dest, msg := Copair.I0(trans0.l.tx.msg)))
    else
      var txs := run0(st.0.nodes[trans0.dest].v, Net.AsReceive(MonolithD.Sign0(sign), trans0.l)).1;
      forall i: nat | i < |txs| :: Net.ValidAuth(sign, auth, Base1.MergeMessages(st.0.sched.pendingm, st.1.sched.pendingm), API.Transmit(dest := txs[i].dest, msg := Copair.I0(txs[i].msg)))
  }

  ghost predicate {:opaque} Auth1<Node0, Node1, Message0(!new), Message1(!new), Argument1, Nondet(!new,00)>(
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
    auth: API.Auth<Copair.T<Message0, Message1>, Nondet>,
    run1: API.Run<Node1, Message1, Argument1, Nondet>,
    st: (Net.State<Node0, Message0>, Net.State<Node1, Message1>),
    trans1: Net.Transition<Message1, Argument1, Nondet>)
  {
    (
      && trans1.Local?
      && trans1.dest < |st.1.nodes|
      && (trans1.l.Fault? || Net.Receivable(trans1.l))
      && (trans1.l.Fault? != Net.Honest(st.1, trans1.dest))
    )
    ==>
    if trans1.l.Fault? then
      Net.ValidAuth(sign, auth, Base1.MergeMessages(st.0.sched.pendingm, st.1.sched.pendingm), API.Transmit(dest := trans1.l.tx.dest, msg := Copair.I1(trans1.l.tx.msg)))
    else
      var txs := run1(st.1.nodes[trans1.dest].v, Net.AsReceive(MonolithD.Sign1(sign), trans1.l)).1;
      forall i: nat | i < |txs| :: Net.ValidAuth(sign, auth, Base1.MergeMessages(st.0.sched.pendingm, st.1.sched.pendingm), API.Transmit(dest := txs[i].dest, msg := Copair.I1(txs[i].msg)))
  }

  ghost predicate MergeSplit<Message0(!new), Message1(!new), Argument01, Argument0, Argument1, Nondet(!new,00), Label01, Label0, Label1, Interface01>(
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,

    physical0: Label0 -> Net.Transition<Message0, Argument0, Nondet>,
    physical1: Label1 -> Net.Transition<Message1, Argument1, Nondet>,
    physical: Label01 -> Net.Transition<Copair.T<Message0, Message1>, Argument01, Nondet>,
    localize: Label01 -> Option.T<Interface01>,

    split: API2.Dispatch<Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    merge: ((Label0, Label1)) -> Label01,

    // st: (Net.State<Node0, Message0>, Net.State<Node1, Message1>),
    lbl: (Label0, Label1))
  {
    var trans0 := physical0(lbl.0);
    var trans1 := physical1(lbl.1);
    var trans := physical(merge(lbl));
    var meta := localize(merge(lbl));
    (trans0, trans1) == MonolithD.SplitTransition(split, sign, trans, meta)
  }

  ghost function {:opaque} MergeNodesHelper<Node0, Node1>(nodes0: seq<Option.T<Node0>>, nodes1: seq<Option.T<Node1>>) : seq<Option.T<(Node0, Node1)>> {
    if |nodes0| == |nodes1| then
      seq(|nodes0|, (i: nat) requires i < |nodes0| => if nodes0[i].Some? && nodes1[i].Some? then Option.Some((nodes0[i].v, nodes1[i].v)) else Option.None)
    else
      []
  }

  ghost function MergeNodes<Node0, Node1>(nodes0: seq<Option.T<Node0>>, nodes1: seq<Option.T<Node1>>) : seq<Option.T<(Node0, Node1)>> {
    if |nodes0| == |nodes1| then
      MergeNodesHelper(nodes0, nodes1)
    else
      []
  }

  ghost predicate {:opaque} HonestNodesMatch<Node0, Node1>(nodes0: seq<Option.T<Node0>>, nodes1: seq<Option.T<Node1>>) {
    && |nodes0| == |nodes1|
    && (forall i: nat | i < |nodes0| :: nodes0[i].Some? == nodes1[i].Some?)
  }

  ghost function Init<Node0, Node1, Message0(!new), Message1(!new), Argument01, Argument0, Argument1, Nondet(!new,00), Interface01>(
    prev: ((Net.State<Node0, Message0>, Net.State<Node1, Message1>)) -> bool,
    spec: API2.Coupling<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>)
    : ((Net.State<Node0, Message0>, Net.State<Node1, Message1>)) -> bool
  {
    (st: (Net.State<Node0, Message0>, Net.State<Node1, Message1>)) =>
      && prev(st)
      && spec.0.init(st.0.nodes)
      && spec.1.init(st.1.nodes)
      && spec.joint.init(MergeNodes(st.0.nodes, st.1.nodes))
      && |st.0.nodes| == |st.1.nodes|
      && HonestNodesMatch(st.0.nodes, st.1.nodes)
  }
    
  ghost function Spec<Node0, Node1, Message0(!new), Message1(!new), Argument01, Argument0, Argument1, Nondet(!new,00), Label01, Label0, Label1, Interface01, Interface0, Interface1>(
    delay: nat,

    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,

    // TODO refactor?
    spec: API2.Coupling<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,

    lblr0: NetD.Labeler<Node0, Message0, Argument0, Nondet, Label0, Interface0>,
    lblr1: NetD.Labeler<Node1, Message1, Argument1, Nondet, Label1, Interface1>,

    physical: Label01 -> Net.Transition<Copair.T<Message0, Message1>, Argument01, Nondet>,
    localize: Label01 -> Option.T<Interface01>,

    merge: ((Label0, Label1)) -> Label01)
    : SpecT<Label0, Label1, Node0, Node1, Message0, Message1>
  {
    var sign0 := MonolithD.Sign0(sign);
    var sign1 := MonolithD.Sign1(sign);
    var spec0 := NetD.Spec(sign0, NetS.New(delay, sign0, spec.0), lblr0);
    var spec1 := NetD.Spec(sign1, NetS.New(delay, sign1, spec.1), lblr1);
    var pspec := Pair.Spec(spec0, spec1);
    pspec.(init := Init(pspec.init, spec), invar := Invar(pspec.invar, sign, spec.0.run, spec.1.run, lblr0.decor.base, lblr1.decor.base, physical, localize, spec.joint, merge))
  }

  function Sign0<Message0, Message1, Nondet>(sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>) : Net.Signer<Message0, Nondet> {
    (src: nat, msg0: Message0, nondet: Nondet) => sign(src, Copair.I0(msg0), nondet)
  }

  function Sign1<Message0, Message1, Nondet>(sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>) : Net.Signer<Message1, Nondet> {
    (src: nat, msg1: Message1, nondet: Nondet) => sign(src, Copair.I1(msg1), nondet)
  }

  type State<Node0, Node1, Message0, Message1> =
    (Net.State<Node0, Message0>, Net.State<Node1, Message1>)
  type Task<Message0, Message1> = 
    Copair.T<Net.Task<Message0>, Net.Task<Message1>>

  type Refinement<!Node0, !Node1, !Message0, !Message1, !Label0, !Label1, !Carrier> =
    Inductive.Refinement<
      Base.State<Node0, Node1, Message0, Message1>,
      (Label0, Label1),
      Base.Task<Message0, Message1>,
      Carrier,
      State<Node0, Node1, Message0, Message1>,
      (Label0, Label1),
      Task<Message0, Message1>,
      Carrier>
  
  function Measure<Node0, Node1, Message0, Message1, Label0, Label1, Carrier>(
    less: Order.T<Carrier>,
    task: Task<Message0, Message1>,
    st: State,
    trans: (Label0, Label1),
    mu: Task<Message0, Message1> -> Carrier)
    : Carrier
  {
    mu(task)
  }

  function New<Node0, Node1, Message0, Message1, Label0, Label1, Carrier>(id: Carrier -> Carrier) : Refinement
  {
    Inductive.Refinement(
      lessf := Fn.Identity,
      interp := Abstraction.T(st := Fn.Identity, trans := Fn.Identity),
      measure := Measure,
      invar := Fn.Constant(true))
  }

  lemma RefinesNextEq<Node0(!new), Node1(!new), Message0(!new), Message1(!new), Argument01, Argument0, Argument1, Nondet(!new,00), Label01(!new), Label0(!new), Label1(!new), Interface01, Interface0, Interface1>(
    delay: nat,
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,

    spec: API2.Coupling<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    lblr: MonolithD.Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>,
    merge: ((Label0, Label1)) -> Label01,
    st: State<Node0, Node1, Message0, Message1>,
    trans: (Label0, Label1))

    ensures var cspec := MonolithD.Spec(delay, sign, spec, lblr);
      // var sign0 := Sign0(sign);
      // var sign1 := Sign1(sign);
      var pspec := Spec(
        delay, sign, spec,
        lblr.0, lblr.1,
        lblr.v.decor.base, lblr.v.localize,
        // sign0, NetS.New(delay, sign0, spec.0), lblr.0,
        // sign1, NetS.New(delay, sign1, spec.1), lblr.1,
        merge);
      var xspec := Base.Split(cspec, merge);
      (xspec.invar(st, trans) && Fn.Constant(true)(st)) ==> (xspec.next(st, trans) == pspec.next(st, trans))
  {
    var cspec := MonolithD.Spec(delay, sign, spec, lblr);
    var sign0 := Sign0(sign);
    var sign1 := Sign1(sign);
    var pspec := Spec(
      // delay,
      // sign0, NetS.New(delay, sign0, spec.0), lblr.0,
      // sign1, NetS.New(delay, sign1, spec.1), lblr.1,
      delay, sign, spec,
      lblr.0, lblr.1,
      lblr.v.decor.base, lblr.v.localize,
      merge);
    var xspec := Base.Split(cspec, merge);
    var pendingm := Base1.MergeMessages(st.0.sched.pendingm, st.1.sched.pendingm);

    if xspec.invar(st, trans) && Fn.Constant(true)(st) {
      var auth := API2.AuthProduct(spec.joint.auth, spec.0.auth, spec.1.auth);
      var run := API2.RunProduct(lblr.v.interface, spec.joint.dispatch, spec.0.run, spec.1.run);
      var ptrans := lblr.v.decor.base(merge(trans));
      var ptrans0 := lblr.0.decor.base(trans.0);
      var ptrans1 := lblr.1.decor.base(trans.1);

      reveal Base1.MergeMessages0();
      reveal Base1.MergeMessages1();
      reveal Base1.MergeNodesHelper();
      reveal API2.SplitNodes0();
      reveal API2.SplitNodes1();

      var lhs := Net.Next(sign0, spec.0.auth, spec.0.run)(st.0, lblr.0.decor.base(trans.0));
      var rhs := MonolithD.SplitState(Net.Next(sign, API2.AuthProduct(spec.joint.auth, spec.0.auth, spec.1.auth), API2.RunProduct(lblr.v.interface, spec.joint.dispatch, spec.0.run, spec.1.run))(Base1.Invert(st), lblr.v.decor.base(merge(trans)))).0;

      if ptrans.Local? && Net.Receivable(ptrans.l) {
        reveal MonolithD.SplitMessages0();
        reveal MonolithD.SplitMessages1();

        if Net.Honest(st.0, ptrans.dest) {
          var node := (st.0.nodes[ptrans.dest].v, st.1.nodes[ptrans.dest].v);
          assert MonolithD.Invar(sign, spec.joint.auth, spec.0.auth, spec.1.auth, API2.Program(spec, lblr.v.interface).run, spec.joint.dispatch, lblr.v.interface, lblr.v.localize, lblr.v.decor.base, lblr.0.decor.base, lblr.1.decor.base)(Base1.Invert(st), (merge(trans), trans));
          assert lblr.v.interface(node, Net.AsReceive(sign, lblr.v.decor.base(merge(trans)).l)) == lblr.v.localize(merge(trans));

          var res := Net.NextRun(sign, auth, run, Base1.Invert(st), ptrans);
          var evts := Net.TransmitsAsMessages(res.1, sign, auth, pendingm, st.0.sched.time, ptrans.dest);

          if !ptrans1.l.Noop? {
            var res1 := Net.NextRun(sign1, spec.1.auth, spec.1.run, st.1, ptrans1);
            var evts1 := Net.TransmitsAsMessages(res1.1, sign1, spec.1.auth, st.1.sched.pendingm, st.0.sched.time, ptrans1.dest);

            var offset := if Net.Receivable(ptrans0.l) then |Net.NextRun(sign0, spec.0.auth, spec.0.run, st.0, ptrans0).1| else 0;

            forall evt | evt in evts1
              ensures evt in MonolithD.SplitMessages1(evts)
            {
              var i: nat :| i < |res1.1| && Net.ValidAuth(sign1, spec.1.auth, st.1.sched.pendingm, res1.1[i]) && evt == Net.TransmitToMessage(res1.1, i, st.0.sched.time, ptrans1.dest);
              assert i + offset < |res.1|;

              assert Net.ValidAuth(sign, spec.joint.auth, pendingm, res.1[i + offset]);
              assert res.1[i + offset] == API.Transmit(dest := res1.1[i].dest, msg := Copair.I1(res1.1[i].msg));
              ValidAuth1J(sign, spec.0.auth, spec.1.auth, spec.joint.auth, st.0.sched.pendingm, st.1.sched.pendingm, res1.1[i]);

              assert Net.ValidAuth(sign, auth, pendingm, res.1[i + offset]);
              assert Net.MessageEvent(created := evt.created, dest := evt.dest, src := evt.src, msg := Copair.I1(evt.msg)) in evts;
            }


            forall evt | evt in MonolithD.SplitMessages1(evts)
              ensures evt in evts1
            {
              var evtx :| evtx in evts && evtx == Net.MessageEvent(created := evt.created, dest := evt.dest, src := evt.src, msg := Copair.I1(evt.msg));
              var i: nat :| i < |res.1| && Net.ValidAuth(sign, auth, pendingm, res.1[i]) && evtx == Net.TransmitToMessage(res.1, i, st.0.sched.time, ptrans.dest);

              assert i >= offset;

              ValidAuth1(sign, spec.0.auth, spec.1.auth, spec.joint.auth, st.0.sched.pendingm, st.1.sched.pendingm, res1.1[i - offset]);

              assert Net.ValidAuth(Sign1(sign), spec.1.auth, st.1.sched.pendingm, res1.1[i - offset]);
            }

            assert evts1 == MonolithD.SplitMessages1(evts);
          }

          if ptrans0.l.Noop? {
            assert lhs.sched == rhs.sched;
            assert lhs.nodes == rhs.nodes;
          } else {
            var res0 := Net.NextRun(sign0, spec.0.auth, spec.0.run, st.0, ptrans0);
            var evts0 := Net.TransmitsAsMessages(res0.1, sign0, spec.0.auth, st.0.sched.pendingm, st.0.sched.time, ptrans0.dest);

            forall evt | evt in evts0
              ensures evt in MonolithD.SplitMessages0(evts)
            {
              var i: nat :| i < |res0.1| && Net.ValidAuth(sign0, spec.0.auth, st.0.sched.pendingm, res0.1[i]) && evt == Net.TransmitToMessage(res0.1, i, st.0.sched.time, ptrans0.dest);
              assert i < |res.1|;

              assert Net.ValidAuth(sign, spec.joint.auth, pendingm, res.1[i]);
              ValidAuth0J(sign, spec.0.auth, spec.1.auth, spec.joint.auth, st.0.sched.pendingm, st.1.sched.pendingm, res0.1[i]);

              assert Net.ValidAuth(sign, auth, pendingm, res.1[i]);
              assert Net.MessageEvent(created := evt.created, dest := evt.dest, src := evt.src, msg := Copair.I0(evt.msg)) in evts;
            }


            forall evt | evt in MonolithD.SplitMessages0(evts)
              ensures evt in evts0
            {
              var evtx :| evtx in evts && evtx == Net.MessageEvent(created := evt.created, dest := evt.dest, src := evt.src, msg := Copair.I0(evt.msg));
              var i: nat :| i < |res.1| && Net.ValidAuth(sign, auth, pendingm, res.1[i]) && evtx == Net.TransmitToMessage(res.1, i, st.0.sched.time, ptrans.dest);

              ValidAuth0(sign, spec.0.auth, spec.1.auth, spec.joint.auth, st.0.sched.pendingm, st.1.sched.pendingm, res0.1[i]);

              assert Net.ValidAuth(Sign0(sign), spec.0.auth, st.0.sched.pendingm, res0.1[i]);
            }

            assert evts0 == MonolithD.SplitMessages0(evts);
            assert lhs.sched == rhs.sched;
            assert lhs.nodes == rhs.nodes;
          }              
          assert lhs.sched == rhs.sched;
          assert lhs.nodes == rhs.nodes;
        } else {
          assert Net.Next(sign, auth, run)(Base1.Invert(st), ptrans).sched.pendingm == Base1.Invert(st).sched.pendingm; // !
          assert lhs.sched == rhs.sched;
          assert lhs.nodes == rhs.nodes;
        }
      }

      if ptrans.Local? && ptrans.l.Fault? {
        if Net.Honest(st.0, ptrans.dest) {
          assert Net.Next(sign, auth, run)(Base1.Invert(st), ptrans) == Base1.Invert(st); // !
          assert lhs.sched == rhs.sched;
        } else {
          var res := Net.NextRun(sign, auth, run, Base1.Invert(st), ptrans);
          var evt := Net.MessageEvent(created := st.0.sched.time, dest := ptrans.l.tx.dest, src := ptrans.dest, msg := ptrans.l.tx.msg);

          assert Net.ValidAuth(sign, auth, pendingm, res.1[0]); // !

          if ptrans.l.tx.msg.I0? {
            var subs0 := spec.0.auth(ptrans0.l.tx.msg);
            ValidAuth0(sign, spec.0.auth, spec.1.auth, spec.joint.auth, st.0.sched.pendingm, st.1.sched.pendingm, ptrans0.l.tx);

            assert Net.ValidAuth(sign0, spec.0.auth, st.0.sched.pendingm, Net.NextRun(sign0, spec.0.auth, spec.0.run, st.0, ptrans0).1[0]); // !
          } else {
            var subs1 := spec.1.auth(ptrans1.l.tx.msg);
            ValidAuth1(sign, spec.0.auth, spec.1.auth, spec.joint.auth, st.0.sched.pendingm, st.1.sched.pendingm, ptrans1.l.tx);

            assert Net.ValidAuth(sign1, spec.1.auth, st.1.sched.pendingm, Net.NextRun(sign1, spec.1.auth, spec.1.run, st.1, ptrans1).1[0]); // !
          }

          reveal MonolithD.SplitMessages0();
          reveal MonolithD.SplitMessages1();

          assert lhs.sched == rhs.sched;            
          assert lhs.nodes == rhs.nodes;
        }
        assert lhs.sched == rhs.sched;          
        assert lhs.nodes == rhs.nodes;
      }

      assert lhs == rhs;

      assert Net.Next(sign0, spec.0.auth, spec.0.run)(st.0, lblr.0.decor.base(trans.0)) == MonolithD.SplitState(Net.Next(sign, API2.AuthProduct(spec.joint.auth, spec.0.auth, spec.1.auth), API2.RunProduct(lblr.v.interface, spec.joint.dispatch, spec.0.run, spec.1.run))(Base1.Invert(st), lblr.v.decor.base(merge(trans)))).0;

      assert MonolithD.SplitState(NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)).next(Base1.Invert(st), lblr.v.decor.base(merge(trans)))).0 == NetS.New(delay, sign0, spec.0).next(st.0, lblr.0.decor.base(trans.0));

      assert MonolithD.SplitState(NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)).next(Base1.Invert(st), lblr.v.decor.base(merge(trans)))).1 == NetS.New(delay, sign1, spec.1).next(st.1, lblr.1.decor.base(trans.1));

      assert xspec.next(st, trans) == pspec.next(st, trans);
    }
  }

  lemma RefinesTask<Node0(!new), Node1(!new), Message0(!new), Message1(!new), Argument01, Argument0, Argument1, Nondet(!new,00), Label01(!new), Label0(!new), Label1(!new), Interface01, Interface0, Interface1, Carrier(!new)>(
    delay: nat,
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,

    spec: API2.Coupling<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    lblr: MonolithD.Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>,
    merge: ((Label0, Label1)) -> Label01,

    less: Order.T<Carrier>,
    atask: Task<Message0, Message1>,
    st: State<Node0, Node1, Message0, Message1>, st': State<Node0, Node1, Message0, Message1>,
    trans: (Label0, Label1), trans': (Label0, Label1),
    mu: Task<Message0, Message1> -> Carrier, mu': Task<Message0, Message1> -> Carrier)

    ensures var cspec := MonolithD.Spec(delay, sign, spec, lblr);
      var sign0 := Sign0(sign);
      var sign1 := Sign1(sign);
      var pspec := Spec(
        // delay,
        // sign0, NetS.New(delay, sign0, spec.0), lblr.0,
        // sign1, NetS.New(delay, sign1, spec.1), lblr.1,
        delay, sign, spec,
        lblr.0, lblr.1,
        lblr.v.decor.base, lblr.v.localize,
        merge);
      Inductive.RefinesTask(New(Fn.Identity<Carrier>), Base.Split(cspec, merge), pspec, less, atask, st, st', trans, trans', mu, mu')
  {
    var ref := New(Fn.Identity<Carrier>);

    var cspec := MonolithD.Spec(delay, sign, spec, lblr);
    var xspec := Base.Split(cspec, merge);
    var sign0 := Sign0(sign);
    var sign1 := Sign1(sign);
    var pspec := Spec(
      // delay,
      // sign0, NetS.New(delay, sign0, spec.0), lblr.0,
      // sign1, NetS.New(delay, sign1, spec.1), lblr.1,
      delay, sign, spec,
      lblr.0, lblr.1,
      lblr.v.decor.base, lblr.v.localize,
      merge);

    var amu := ref.measure(less, atask, st, trans, mu);
    var amu' := ref.measure(less, atask, st', trans', mu');
    if Inductive.LivenessAssumptions(ref, xspec, less, st, st', trans, trans', mu, mu') {
      if (atask.I0? && atask.0.StabilizeF?) || (atask.I1? && atask.1.StabilizeF?) {
        assert Inductive.MeasuresFor(pspec.fair, less, atask, st, trans, amu, amu');
      } else if (atask.I0? && atask.0.TickF?) || (atask.I1? && atask.1.TickF?) {
        assert Inductive.MeasuresFor(pspec.fair, less, atask, st, trans, amu, amu');
      } else if (atask.I0? && atask.0.TimeoutF?) {
        assert Inductive.MeasuresFor(pspec.fair, less, atask, st, trans, amu, amu');
      } else if (atask.I1? && atask.1.TimeoutF?) {
        assert Inductive.MeasuresFor(pspec.fair, less, atask, st, trans, amu, amu');
      } else if (atask.I0? && atask.0.MessageF?) {
        reveal Base1.MergeMessages0();
        reveal Base1.MergeMessages1();
        assert Inductive.MeasuresFor(pspec.fair, less, atask, st, trans, amu, amu');
      } else {
        assert (atask.I1? && atask.1.MessageF?);
        reveal Base1.MergeMessages0();
        reveal Base1.MergeMessages1();
        assert Inductive.MeasuresFor(pspec.fair, less, atask, st, trans, amu, amu');
      }
    }
  }

  lemma ValidAuth0<Message0(!new), Message1(!new), Nondet(!new)>(
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
    auth0: API.Auth<Message0, Nondet>,
    auth1: API.Auth<Message1, Nondet>,
    authj: API.Auth<Copair.T<Message0, Message1>, Nondet>,
    pendingm0: set<Net.MessageEvent<Message0>>,
    pendingm1: set<Net.MessageEvent<Message1>>,
    tx0: API.Transmit<Message0>)

    requires Net.ValidAuth(sign, API2.AuthProduct(authj, auth0, auth1), Base1.MergeMessages(pendingm0, pendingm1), API.Transmit(dest := tx0.dest, msg := Copair.I0(tx0.msg)))
    ensures Net.ValidAuth(Sign0(sign), auth0, pendingm0, tx0)
  {
    var auth := API2.AuthProduct(authj, auth0, auth1);
    var tx := API.Transmit(dest := tx0.dest, msg := Copair.I0(tx0.msg));
    var pendingm := Base1.MergeMessages(pendingm0, pendingm1);
    var subs0 := auth0(tx0.msg);

    reveal Base1.MergeMessages0();
    reveal Base1.MergeMessages1();
    reveal API2.AuthProductSelf();

    forall i: nat | i < |subs0|
      ensures Net.Verify(Sign0(sign), subs0[i].0, subs0[i].1, subs0[i].2)
      ensures Net.PendingSource(pendingm0, subs0[i].0, subs0[i].1)
    {
      var subs := auth(tx.msg);

      assert Net.Verify(sign, subs[i].0, subs[i].1, subs[i].2);
      var nondet :| subs[i].2 == sign(subs[i].0, subs[i].1, nondet);
      assert subs0[i].2 == Sign0(sign)(subs0[i].0, subs0[i].1, nondet);

      assert Net.PendingSource(pendingm, subs[i].0, subs[i].1);
      var evt :| Net.EventWithMessageFromSource(evt, pendingm, subs[i].0, subs[i].1);
      var evt0 := Net.MessageEvent(created := evt.created, dest := evt.dest, src := evt.src, msg := evt.msg.0);
      assert Net.EventWithMessageFromSource(evt0, pendingm0, subs0[i].0, subs0[i].1);
    }
  }

  // lemma ValidAuthHonest0<Message0(!new), Message1(!new), Nondet(!new)>(
  //   sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
  //   auth0: API.Auth<Message0, Nondet>,
  //   auth1: API.Auth<Message1, Nondet>,
  //   authj: API.Auth<Copair.T<Message0, Message1>, Nondet>,
  //   tx0: API.Transmit<Message0>)

  //   requires Net.ValidAuthHonest(sign, API2.AuthProduct(authj, auth0, auth1), API.Transmit(dest := tx0.dest, msg := Copair.I0(tx0.msg)))
  //   ensures Net.ValidAuthHonest(Sign0(sign), auth0, tx0)
  // {
  //   var auth := API2.AuthProduct(authj, auth0, auth1);
  //   var tx := API.Transmit(dest := tx0.dest, msg := Copair.I0(tx0.msg));
  //   var subs0 := auth0(tx0.msg);

  //   reveal Base1.MergeMessages0();
  //   reveal Base1.MergeMessages1();
  //   reveal API2.AuthProductSelf();

  //   forall i: nat | i < |subs0|
  //     ensures Net.Verify(Sign0(sign), subs0[i].0, subs0[i].1, subs0[i].2)
  //   {
  //     var subs := auth(tx.msg);

  //     assert Net.Verify(sign, subs[i].0, subs[i].1, subs[i].2);
  //     var nondet :| subs[i].2 == sign(subs[i].0, subs[i].1, nondet);
  //     assert subs0[i].2 == Sign0(sign)(subs0[i].0, subs0[i].1, nondet);
  //   }
  // }

  lemma ValidAuth0J<Message0(!new), Message1(!new), Nondet(!new)>(
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
    auth0: API.Auth<Message0, Nondet>,
    auth1: API.Auth<Message1, Nondet>,
    authj: API.Auth<Copair.T<Message0, Message1>, Nondet>,
    pendingm0: set<Net.MessageEvent<Message0>>,
    pendingm1: set<Net.MessageEvent<Message1>>,
    tx0: API.Transmit<Message0>)

    requires Net.ValidAuth(Sign0(sign), auth0, pendingm0, tx0)
    requires Net.ValidAuth(sign, authj, Base1.MergeMessages(pendingm0, pendingm1), API.Transmit(dest := tx0.dest, msg := Copair.I0(tx0.msg)))
    ensures Net.ValidAuth(sign, API2.AuthProduct(authj, auth0, auth1), Base1.MergeMessages(pendingm0, pendingm1), API.Transmit(dest := tx0.dest, msg := Copair.I0(tx0.msg)))
  {
    var auth := API2.AuthProduct(authj, auth0, auth1);
    var tx := API.Transmit(dest := tx0.dest, msg := Copair.I0(tx0.msg));
    var subs0 := auth0(tx0.msg);
    var subs := auth(tx.msg);
    var pendingm := Base1.MergeMessages(pendingm0, pendingm1);

    reveal Base1.MergeMessages0();
    reveal Base1.MergeMessages1();
    reveal API2.AuthProductSelf();

    forall i: nat | i < |subs|
      ensures Net.Verify(sign, subs[i].0, subs[i].1, subs[i].2)
      ensures Net.PendingSource(pendingm, subs[i].0, subs[i].1)
    {
      if i < |subs0| {
        assert Net.Verify(Sign0(sign), subs0[i].0, subs0[i].1, subs0[i].2);
        var nondet :| subs0[i].2 == Sign0(sign)(subs0[i].0, subs0[i].1, nondet);
        assert subs[i].2 == sign(subs[i].0, subs[i].1, nondet);
        assert Net.Verify(sign, subs[i].0, subs[i].1, subs[i].2);

        assert Net.PendingSource(pendingm0, subs0[i].0, subs0[i].1);
        var evt0 :| Net.EventWithMessageFromSource(evt0, pendingm0, subs0[i].0, subs0[i].1);
        var evt := Net.MessageEvent(created := evt0.created, dest := evt0.dest, src := evt0.src, msg := Copair.I0(evt0.msg));
        assert Net.EventWithMessageFromSource(evt, pendingm, subs[i].0, subs[i].1);
        assert Net.PendingSource(pendingm, subs[i].0, subs[i].1);
      } else {
        assert Net.Verify(sign, subs[i].0, subs[i].1, subs[i].2);

        assert Net.PendingSource(pendingm, subs[i].0, subs[i].1);
      }
    }
  }
    
  lemma ValidAuth1<Message0(!new), Message1(!new), Nondet(!new)>(
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
    auth0: API.Auth<Message0, Nondet>,
    auth1: API.Auth<Message1, Nondet>,
    authj: API.Auth<Copair.T<Message0, Message1>, Nondet>,
    pendingm0: set<Net.MessageEvent<Message0>>,
    pendingm1: set<Net.MessageEvent<Message1>>,
    tx1: API.Transmit<Message1>)

    requires Net.ValidAuth(sign, API2.AuthProduct(authj, auth0, auth1), Base1.MergeMessages(pendingm0, pendingm1), API.Transmit(dest := tx1.dest, msg := Copair.I1(tx1.msg)))
    ensures Net.ValidAuth(Sign1(sign), auth1, pendingm1, tx1)
  {
    var auth := API2.AuthProduct(authj, auth0, auth1);
    var tx := API.Transmit(dest := tx1.dest, msg := Copair.I1(tx1.msg));
    var pendingm := Base1.MergeMessages(pendingm0, pendingm1);
    var subs1 := auth1(tx1.msg);

    reveal Base1.MergeMessages0();
    reveal Base1.MergeMessages1();
    reveal API2.AuthProductSelf();

    forall i: nat | i < |subs1|
      ensures Net.Verify(Sign1(sign), subs1[i].0, subs1[i].1, subs1[i].2)
      ensures Net.PendingSource(pendingm1, subs1[i].0, subs1[i].1)
    {
      var subs := auth(tx.msg);

      assert Net.Verify(sign, subs[i].0, subs[i].1, subs[i].2);
      var nondet :| subs[i].2 == sign(subs[i].0, subs[i].1, nondet);
      assert subs1[i].2 == Sign1(sign)(subs1[i].0, subs1[i].1, nondet);

      assert Net.PendingSource(pendingm, subs[i].0, subs[i].1);
      var evt :| Net.EventWithMessageFromSource(evt, pendingm, subs[i].0, subs[i].1);
      var evt1 := Net.MessageEvent(created := evt.created, dest := evt.dest, src := evt.src, msg := evt.msg.1);
      assert Net.EventWithMessageFromSource(evt1, pendingm1, subs1[i].0, subs1[i].1);
    }
  }

  // lemma ValidAuthHonest1<Message0(!new), Message1(!new), Nondet(!new)>(
  //   sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
  //   auth0: API.Auth<Message0, Nondet>,
  //   auth1: API.Auth<Message1, Nondet>,
  //   authj: API.Auth<Copair.T<Message0, Message1>, Nondet>,
  //   tx1: API.Transmit<Message1>)

  //   requires Net.ValidAuthHonest(sign, API2.AuthProduct(authj, auth0, auth1), API.Transmit(dest := tx1.dest, msg := Copair.I1(tx1.msg)))
  //   ensures Net.ValidAuthHonest(Sign1(sign), auth1, tx1)
  // {
  //   var auth := API2.AuthProduct(authj, auth0, auth1);
  //   var tx := API.Transmit(dest := tx1.dest, msg := Copair.I1(tx1.msg));
  //   var subs1 := auth1(tx1.msg);

  //   reveal Base1.MergeMessages0();
  //   reveal Base1.MergeMessages1();
  //   reveal API2.AuthProductSelf();

  //   forall i: nat | i < |subs1|
  //     ensures Net.Verify(Sign1(sign), subs1[i].0, subs1[i].1, subs1[i].2)
  //   {
  //     var subs := auth(tx.msg);

  //     assert Net.Verify(sign, subs[i].0, subs[i].1, subs[i].2);
  //     var nondet :| subs[i].2 == sign(subs[i].0, subs[i].1, nondet);
  //     assert subs1[i].2 == Sign1(sign)(subs1[i].0, subs1[i].1, nondet);
  //   }
  // }

  lemma ValidAuth1J<Message0(!new), Message1(!new), Nondet(!new)>(
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
    auth0: API.Auth<Message0, Nondet>,
    auth1: API.Auth<Message1, Nondet>,
    authj: API.Auth<Copair.T<Message0, Message1>, Nondet>,
    pendingm0: set<Net.MessageEvent<Message0>>,
    pendingm1: set<Net.MessageEvent<Message1>>,
    tx1: API.Transmit<Message1>)

    requires Net.ValidAuth(Sign1(sign), auth1, pendingm1, tx1)
    requires Net.ValidAuth(sign, authj, Base1.MergeMessages(pendingm0, pendingm1), API.Transmit(dest := tx1.dest, msg := Copair.I1(tx1.msg)))
    ensures Net.ValidAuth(sign, API2.AuthProduct(authj, auth0, auth1), Base1.MergeMessages(pendingm0, pendingm1), API.Transmit(dest := tx1.dest, msg := Copair.I1(tx1.msg)))
  {
    var auth := API2.AuthProduct(authj, auth0, auth1);
    var tx := API.Transmit(dest := tx1.dest, msg := Copair.I1(tx1.msg));
    var subs1 := auth1(tx1.msg);
    var subs := auth(tx.msg);
    var pendingm := Base1.MergeMessages(pendingm0, pendingm1);

    reveal Base1.MergeMessages0();
    reveal Base1.MergeMessages1();
    reveal API2.AuthProductSelf();

    forall i: nat | i < |subs|
      ensures Net.Verify(sign, subs[i].0, subs[i].1, subs[i].2)
      ensures Net.PendingSource(pendingm, subs[i].0, subs[i].1)
    {
      if i < |subs1| {
        assert Net.Verify(Sign1(sign), subs1[i].0, subs1[i].1, subs1[i].2);
        var nondet :| subs1[i].2 == Sign1(sign)(subs1[i].0, subs1[i].1, nondet);
        assert subs[i].2 == sign(subs[i].0, subs[i].1, nondet);
        assert Net.Verify(sign, subs[i].0, subs[i].1, subs[i].2);

        assert Net.PendingSource(pendingm1, subs1[i].0, subs1[i].1);
        var evt1 :| Net.EventWithMessageFromSource(evt1, pendingm1, subs1[i].0, subs1[i].1);
        var evt := Net.MessageEvent(created := evt1.created, dest := evt1.dest, src := evt1.src, msg := Copair.I1(evt1.msg));
        assert Net.EventWithMessageFromSource(evt, pendingm, subs[i].0, subs[i].1);
        assert Net.PendingSource(pendingm, subs[i].0, subs[i].1);
      } else {
        assert Net.Verify(sign, subs[i].0, subs[i].1, subs[i].2);

        assert Net.PendingSource(pendingm, subs[i].0, subs[i].1);
      }
    }
  }

  lemma ValidAuthJoint<Message0(!new), Message1(!new), Nondet(!new)>(
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
    auth0: API.Auth<Message0, Nondet>,
    auth1: API.Auth<Message1, Nondet>,
    authj: API.Auth<Copair.T<Message0, Message1>, Nondet>,
    pendingm: set<Net.MessageEvent<Copair.T<Message0, Message1>>>,
    tx: API.Transmit<Copair.T<Message0, Message1>>)

    requires Net.ValidAuth(sign, API2.AuthProduct(authj, auth0, auth1), pendingm, tx)
    ensures Net.ValidAuth(sign, authj, pendingm, tx)
  {
    var auth := API2.AuthProduct(authj, auth0, auth1);
    var subs := auth(tx.msg);
    var subsj := authj(tx.msg);
    var subsjx := API2.AuthProductSelf(auth0, auth1, tx.msg);

    forall i: nat | i < |subsj|
      ensures Net.Verify(sign, subsj[i].0, subsj[i].1, subsj[i].2)
      ensures Net.PendingSource(pendingm, subsj[i].0, subsj[i].1)
    {
      var k := i + |subsjx|;
      assert Net.Verify(sign, subs[k].0, subs[k].1, subs[k].2);
      assert Net.PendingSource(pendingm, subs[k].0, subs[k].1);
    }
  }

  lemma RefinesT<Node0(!new), Node1(!new), Message0(!new), Message1(!new), Argument01, Argument0, Argument1, Nondet(!new,00), Label01(!new), Label0(!new), Label1(!new), Interface01, Interface0, Interface1, Carrier(!new)>(
    delay: nat,
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,

    spec: API2.Coupling<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    lblr: MonolithD.Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>,
    merge: ((Label0, Label1)) -> Label01,
    id: Carrier -> Carrier)

    ensures var cspec := MonolithD.Spec(delay, sign, spec, lblr);
      var sign0 := Sign0(sign);
      var sign1 := Sign1(sign);
      var pspec := Spec(
        // delay,
        // sign0, NetS.New(delay, sign0, spec.0), lblr.0,
        // sign1, NetS.New(delay, sign1, spec.1), lblr.1,
        delay, sign, spec,
        lblr.0, lblr.1,
        lblr.v.decor.base, lblr.v.localize,
        merge);
      Inductive.Refines(New(Fn.Identity<Carrier>), Base.Split(cspec, merge), pspec)
  {
    reveal Inductive.Refines();

    var ref := New(Fn.Identity<Carrier>);

    var cspec := MonolithD.Spec(delay, sign, spec, lblr);
    var xspec := Base.Split(cspec, merge);
    var sign0 := Sign0(sign);
    var sign1 := Sign1(sign);
    var pspec := Spec(
      // delay,
      // sign0, NetS.New(delay, sign0, spec.0), lblr.0,
      // sign1, NetS.New(delay, sign1, spec.1), lblr.1,
      delay, sign, spec,
      lblr.0, lblr.1,
      lblr.v.decor.base, lblr.v.localize,
      merge);

    assert (forall less :: Order.WellFounded(less) ==> Order.WellFounded(ref.lessf(less)));
    forall st
      ensures Inductive.RefinesInit(Inductive.SafeCore(ref), xspec, pspec, st)
    {
      if xspec.init(st) {
        var ast := Base1.Invert(st);
        assert cspec.init(ast);

        assert Net.InitSched(delay, ast.sched);
        assert API2.InitProduct(spec.joint.init, spec.0.init, spec.1.init)(ast.nodes);
        assert spec.joint.init(ast.nodes);
        assert spec.0.init(API2.SplitNodes0(ast.nodes));
        assert spec.1.init(API2.SplitNodes1(ast.nodes));

        assert Reimplement.Init(MonolithD.SplitState, Base1.Invert, cspec.init)(st);
        assert MonolithD.SplitState(Base1.Invert(st)) == st;
        assert |st.0.nodes| == |st.1.nodes|;
        forall i: nat | i < |st.0.nodes|
          ensures st.0.nodes[i].Some? == st.1.nodes[i].Some?
        {
          reveal API2.SplitNodes0();
          reveal API2.SplitNodes1();
        }

        assert ast.nodes == Base1.MergeNodes(st.0.nodes, st.1.nodes);
        assert API2.SplitNodes0(ast.nodes) == st.0.nodes by {
          reveal Base1.MergeNodesHelper();
          reveal API2.SplitNodes0();
        }
        assert API2.SplitNodes1(ast.nodes) == st.1.nodes by {
          reveal Base1.MergeNodesHelper();
          reveal API2.SplitNodes1();
        }

        assert |ast.sched.pendingm| == 0;

        if |st.0.sched.pendingm| != 0 {
          reveal Base1.MergeMessages0();
          var evt0 :| evt0 in st.0.sched.pendingm;
          var evt := Net.MessageEvent(created := evt0.created, dest := evt0.dest, src := evt0.src, msg := Copair.I0(evt0.msg));
          assert evt in ast.sched.pendingm;
          assert false;
        }
        if |st.0.sched.donem| != 0 {
          reveal Base1.MergeMessages0();
          var evt0 :| evt0 in st.0.sched.donem;
          var evt := Net.MessageEvent(created := evt0.created, dest := evt0.dest, src := evt0.src, msg := Copair.I0(evt0.msg));
          assert evt in ast.sched.donem;
          assert false;
        }
        assert |st.0.sched.pendingm| == 0;
        assert |st.0.sched.donem| == 0;
        assert Net.InitSched(delay, st.0.sched);
        assert spec.0.init(st.0.nodes);

        if |st.1.sched.pendingm| != 0 {
          reveal Base1.MergeMessages1();
          var evt1 :| evt1 in st.1.sched.pendingm;
          var evt := Net.MessageEvent(created := evt1.created, dest := evt1.dest, src := evt1.src, msg := Copair.I1(evt1.msg));
          assert evt in ast.sched.pendingm;
          assert false;
        }
        if |st.1.sched.donem| != 0 {
          reveal Base1.MergeMessages1();
          var evt1 :| evt1 in st.1.sched.donem;
          var evt := Net.MessageEvent(created := evt1.created, dest := evt1.dest, src := evt1.src, msg := Copair.I1(evt1.msg));
          assert evt in ast.sched.donem;
          assert false;
        }
        assert |st.1.sched.pendingm| == 0;
        assert |st.1.sched.donem| == 0;
        assert Net.InitSched(delay, st.1.sched);
        assert spec.1.init(st.1.nodes);

        assert Net.Init(delay, spec.0.init)(st.0);
        assert Net.Init(delay, spec.1.init)(st.1);

        assert NetS.New(delay, sign0, spec.0).init(st.0);
        assert NetS.New(delay, sign1, spec.1).init(st.1);
        assert pspec.init(st) by {
          reveal MergeNodesHelper();
          reveal Base1.MergeNodesHelper();
          reveal API2.SplitNodes0();
          reveal Base1.MergeNodesHelper();
          reveal API2.SplitNodes1();
          reveal HonestNodesMatch();
        }
      }
    }

    forall st, trans
      ensures Inductive.RefinesLocal(Inductive.SafeCore(ref), xspec, pspec, st, trans)
    {
      var auth := API2.AuthProduct(spec.joint.auth, spec.0.auth, spec.1.auth);
      RefinesNextEq(delay, sign, spec, lblr, merge, st, trans);
      if xspec.invar(st, trans) && ref.invar(st) {

        var ctrans0 := lblr.0.decor.base(trans.0);
        var ctrans1 := lblr.1.decor.base(trans.1);

        if ctrans0.Local? {
          var pendingm := Base1.MergeMessages(st.0.sched.pendingm, st.1.sched.pendingm);
          if ctrans0.l.Fault? {
            if !Net.Honest(st.0, ctrans0.dest) {
              var tx := API.Transmit(dest := ctrans0.l.tx.dest, msg := Copair.I0(ctrans0.l.tx.msg));
              ValidAuthJoint(sign, spec.0.auth, spec.1.auth, spec.joint.auth, pendingm, tx);
              reveal Auth0();
              assert Auth0(sign, spec.joint.auth, spec.0.run, st, lblr.0.decor.base(trans.0));
            }
          } else {
            if Net.Honest(st.0, ctrans0.dest) && Net.Receivable(ctrans0.l) {
              reveal API2.SplitNodes0();
              reveal API2.SplitNodes1();

              var res := Net.NextRun(sign, auth, API2.Program(spec, lblr.v.interface).run, Base1.Invert(st), lblr.v.decor.base(merge(trans)));
              var txs0 := spec.0.run(st.0.nodes[ctrans0.dest].v, Net.AsReceive(MonolithD.Sign0(sign), ctrans0.l)).1;
              var txs0' := seq(|txs0|, (i:nat) requires i < |txs0| => API.Transmit(txs0[i].dest, Copair.I0(txs0[i].msg)));

              if ctrans1.l.Noop? {
                assert res.1 == txs0';
              } else {
                var txs1 := spec.1.run(st.1.nodes[ctrans1.dest].v, Net.AsReceive(MonolithD.Sign1(sign), ctrans1.l)).1;

                var txs1' := seq(|txs1|, (i:nat) requires i < |txs1| => API.Transmit(txs1[i].dest, Copair.I1(txs1[i].msg)));
                assert res.1 == txs0' + txs1';
              }

              forall i: nat | i < |txs0|
                ensures Net.ValidAuth(sign, spec.joint.auth, pendingm, API.Transmit(dest := txs0[i].dest, msg := Copair.I0(txs0[i].msg)))
              {
                var tx := API.Transmit(dest := txs0[i].dest, msg := Copair.I0(txs0[i].msg));

                assert i < |res.1|;
                assert res.1[i] == tx;

                assert pendingm == Base1.Invert(st).sched.pendingm;
                assert Net.ValidAuth(sign, spec.joint.auth, pendingm, res.1[i]);

                reveal Base1.MergeMessages0();
                reveal Base1.MergeMessages1();
              }
              reveal Auth0();
              assert Auth0(sign, spec.joint.auth, spec.0.run, st, lblr.0.decor.base(trans.0));
            }
          }
        }
        reveal Auth0();
        assert Auth0(sign, spec.joint.auth, spec.0.run, st, lblr.0.decor.base(trans.0));

        if ctrans1.Local? {
          var pendingm := Base1.MergeMessages(st.0.sched.pendingm, st.1.sched.pendingm);
          if ctrans1.l.Fault? {
            if !Net.Honest(st.1, ctrans1.dest) {
              var tx := API.Transmit(dest := ctrans1.l.tx.dest, msg := Copair.I1(ctrans1.l.tx.msg));
              // assert Net.ValidAuth(sign, auth, pendingm, tx);
              ValidAuthJoint(sign, spec.0.auth, spec.1.auth, spec.joint.auth, pendingm, tx);
              reveal Auth1();
              assert Auth1(sign, spec.joint.auth, spec.1.run, st, lblr.1.decor.base(trans.1));
            }
          } else {
            if Net.Honest(st.1, ctrans1.dest) && Net.Receivable(ctrans1.l) {
              reveal API2.SplitNodes0();
              reveal API2.SplitNodes1();

              var res := Net.NextRun(sign, auth, API2.Program(spec, lblr.v.interface).run, Base1.Invert(st), lblr.v.decor.base(merge(trans)));
              var txs1 := spec.1.run(st.1.nodes[ctrans1.dest].v, Net.AsReceive(MonolithD.Sign1(sign), ctrans1.l)).1;
              var txs1' := seq(|txs1|, (i:nat) requires i < |txs1| => API.Transmit(txs1[i].dest, Copair.I1(txs1[i].msg)));

              if ctrans0.l.Noop? {
                assert res.1 == txs1';
              } else {
                var txs0 := spec.0.run(st.0.nodes[ctrans0.dest].v, Net.AsReceive(MonolithD.Sign0(sign), ctrans0.l)).1;

                var txs0' := seq(|txs0|, (i:nat) requires i < |txs0| => API.Transmit(txs0[i].dest, Copair.I0(txs0[i].msg)));
                assert res.1 == txs0' + txs1';
              }

              assert exists pfx :: res.1 == pfx + txs1';
              var pfx :| res.1 == pfx + txs1';
              var k := |pfx|;

              forall i: nat | i < |txs1|
                ensures Net.ValidAuth(sign, spec.joint.auth, pendingm, API.Transmit(dest := txs1[i].dest, msg := Copair.I1(txs1[i].msg)))
              {
                var tx := API.Transmit(dest := txs1[i].dest, msg := Copair.I1(txs1[i].msg));

                assert i < |res.1|;
                assert res.1[i + k] == tx;

                assert pendingm == Base1.Invert(st).sched.pendingm;
                assert Net.ValidAuth(sign, spec.joint.auth, pendingm, res.1[i + k]);

                reveal Base1.MergeMessages0();
                reveal Base1.MergeMessages1();
              }
              reveal Auth1();
              assert Auth1(sign, spec.joint.auth, spec.1.run, st, lblr.1.decor.base(trans.1));
            }
          }
        }
        reveal Auth1();
        assert Auth1(sign, spec.joint.auth, spec.1.run, st, lblr.1.decor.base(trans.1));
        assert Auth(sign, spec.joint.auth, spec.0.run, spec.1.run, lblr.0.decor.base, lblr.1.decor.base, st, trans);

        assert xspec.invar == Refit.Invar(interp := Base.Interpret, invert := Base.Invert(merge), invar := Reimplement.Invar(interp := MonolithD.SplitState, invert := Base1.Invert, invar := cspec.invar));

        assert Reimplement.Invar(interp := MonolithD.SplitState, invert := Base1.Invert, invar := cspec.invar)(st, Base.Invert(merge)(trans));
        assert Base.Invert(merge)(trans) == (merge(trans), trans);
        assert cspec.invar(Base1.Invert(st), (merge(trans), trans));
        assert MonolithD.Spec(delay, sign, spec, lblr).invar(Base1.Invert(st), (merge(trans), trans));
        assert MonolithD.Invar(sign, spec.joint.auth, spec.0.auth, spec.1.auth, API2.Program(spec, lblr.v.interface).run, spec.joint.dispatch, lblr.v.interface, lblr.v.localize, lblr.v.decor.base, lblr.0.decor.base, lblr.1.decor.base)(Base1.Invert(st), (merge(trans), trans));
        var strans := MonolithD.SplitTransition(spec.joint.dispatch, sign, lblr.v.decor.base(merge(trans)), lblr.v.localize(merge(trans)));
        assert lblr.0.decor.base(trans.0) == strans.0;
        assert lblr.1.decor.base(trans.1) == strans.1;
        // assert NetH.Invar();

        assert NetH.Invar(sign, auth)(Base1.Invert(st), lblr.v.decor.base(merge(trans)));

        assert st == MonolithD.SplitState(Base1.Invert(st));
        assert trans == Base.Interpret(Base.Invert(merge)(trans));

        var base := Decor.Spec(lblr.0.decor, NetS.New(delay, sign0, spec.0));

        if lblr.0.decor.base(trans.0).Local? {
          assert NetH.Invar(Sign0(sign), spec.0.auth)(st.0, lblr.0.decor.base(trans.0)) by {
            reveal Base1.MergeMessages0();
            reveal Base1.MergeMessages1();
          }
        } else {
          if lblr.0.decor.base(trans.0).g.Tick? {
            var pendingm := Base1.MergeMessages(st.0.sched.pendingm, st.1.sched.pendingm);
            var donem := Base1.MergeMessages(st.0.sched.donem, st.1.sched.donem);
            var sched := Net.Schedule(st.0.sched.delay, st.0.sched.time, st.0.sched.stable, pendingm, st.0.sched.pendingt, donem, st.0.sched.donet);
            assert Net.TickOk(sched, |st.0.nodes|);

            if st.0.sched.stable {
              forall evt
                ensures Net.MessageDeliveryComplete(st.0.sched, |st.0.nodes|, evt)
              {
                var evt0 := Net.MessageEvent(created := evt.created, dest := evt.dest, src := evt.src, msg := Copair.I0(evt.msg));
                assert Net.MessageDeliveryComplete(sched, |st.0.nodes|, evt0);

                reveal Base1.MergeMessages0();
                reveal Base1.MergeMessages1();
              }

              forall evt
                ensures Net.TimeoutDeliveryComplete(st.0.sched, |st.0.nodes|, evt)
              {
                var evt0 := Net.TimeoutEvent(created := evt.created, dest := evt.dest);
                assert Net.TimeoutDeliveryComplete(sched, |st.0.nodes|, evt0);
              }

              assert Net.MessageDeliveriesComplete(st.0.sched, |st.0.nodes|);
              assert Net.TimeoutDeliveriesComplete(st.0.sched, |st.0.nodes|);
            }
            assert Net.TickOk(st.0.sched, |st.0.nodes|);
            assert NetH.Invar(Sign0(sign), spec.0.auth)(st.0, lblr.0.decor.base(trans.0));
          }
        }

        assert NetH.Invar(Sign0(sign), spec.0.auth)(st.0, lblr.0.decor.base(trans.0));
        assert NetS.New(delay, sign0, spec.0).invar(st.0, lblr.0.decor.base(trans.0));
        assert trans.0 == lblr.0.decor.relabel(st.0, lblr.0.decor.base(trans.0));
        assert Decor.Invar(lblr.0.decor.relabel, lblr.0.decor.base, NetS.New(delay, sign0, spec.0).invar)(st.0, trans.0);
        assert base.invar(st.0, trans.0);

        var ctrans := lblr.v.decor.base(merge(trans));

        assert NetD.Invar(sign0, NetS.New(delay, sign0, spec.0), lblr.0)(st.0, trans.0);

        assert NetD.Spec(sign0, NetS.New(delay, sign0, spec.0), lblr.0).invar(st.0, trans.0);
        assert NetD.Spec(sign1, NetS.New(delay, sign1, spec.1), lblr.1).invar(st.1, trans.1);

        var pendingm := Base1.MergeMessages(st.0.sched.pendingm, st.1.sched.pendingm);

        assert NetH.Invar(sign, auth)(Base1.Invert(st), lblr.v.decor.base(merge(trans)));
        assert NetH.MessagesPendingAuth(auth, pendingm);

        MessagesPendingAuthProductJoint(spec.joint.auth, spec.0.auth, spec.1.auth, pendingm);
      }
    }

    forall less, atask, st, st', trans, trans', mu, mu'
      ensures Inductive.RefinesTask(ref, xspec, pspec, less, atask, st, st', trans, trans', mu, mu')
    {
      RefinesTask(delay, sign, spec, lblr, merge, less, atask, st, st', trans, trans', mu, mu');
    }
  }
  

  lemma MessagesPendingAuthProductJoint<Message0(!new), Message1(!new), Nondet(!new)>(
    authj: API.Auth<Copair.T<Message0, Message1>, Nondet>,
    auth0: API.Auth<Message0, Nondet>,
    auth1: API.Auth<Message1, Nondet>,
    pendingm: set<Net.MessageEvent<Copair.T<Message0, Message1>>>)

    requires NetH.MessagesPendingAuth(API2.AuthProduct(authj, auth0, auth1), pendingm)
    ensures NetH.MessagesPendingAuth(authj, pendingm)
  {
    var auth := API2.AuthProduct(authj, auth0, auth1);
    forall evt | evt in pendingm
      ensures NetH.PendingAuth(authj, pendingm, evt)
    {
      reveal NetH.MessagesPendingAuth();
      assert NetH.MessagesPendingAuth(auth, pendingm);
      reveal NetH.PendingAuth();

      var subsx := API2.AuthProductSelf(auth0, auth1, evt.msg);

      var subs := authj(evt.msg);
      forall i: nat | i < |subs|
        ensures Net.PendingSource(pendingm, subs[i].0, subs[i].1)
      {
        assert subs[i] == auth(evt.msg)[i + |subsx|];
      }
    }

    assert NetH.MessagesPendingAuth(authj, pendingm) by {
      reveal NetH.MessagesPendingAuth();
    }
  }
}

// TODO deprecate
module MonolithDecomposition {
  import Fn = Function
  import Order
  import Copair

  import Inductive = SimpleInductive
  import Reimplement
  import Retask
  import Refit

  import Net = Network
  import NetS = SimpleNetwork
  import NetD = DecoratedNetwork
  import API2

  import Concrete = DecoratedNet2Monolith
  import Spec2 = HelperNet2ProductReimplement
  import Spec3 = HelperNet2ProductRetask
  import Spec4 = HelperNet2ProductRefit
  import Abstract = DecoratedNet2Parallel

  function Second<T0, T1>(x: (T0, T1)) : T1 {
    x.1
  }

  ghost predicate {:opaque} SplitStateEquiv<Node0(!new), Node1(!new), Message0(!new), Message1(!new)>(
    fn: Net.State<(Node0, Node1), Copair.T<Message0, Message1>> -> (Net.State<Node0, Message0>, Net.State<Node1, Message1>))
  {
    forall st :: fn(st) == Concrete.SplitState(st)
  }

  ghost predicate RefinesT<Node0(!new), Node1(!new), Message0(!new), Message1(!new), Argument01(!new), Argument0(!new), Argument1(!new), Nondet(!new,00), Label01(!new), Label0(!new), Label1(!new), Interface01(!new), Interface0(!new), Interface1(!new), Carrier(!new)>(
    delay: nat,
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
    // TODO refactor?
    spec: API2.Coupling<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    lblr: Concrete.Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>,
    merge: ((Label0, Label1)) -> Label01,
    id: Carrier -> Carrier)
  {
    var cspec := Concrete.Decorated(delay, sign, spec, lblr);
    var aspec := Abstract.Spec(delay, sign, spec, lblr.0, lblr.1, lblr.v.decor.base, lblr.v.localize, merge);

    var lessf := Fn.Identity<Order.T<Carrier>>;

    exists ref: Inductive.Refinement ::
      // noop, just for fast typechecking
      && (ref.lessf == lessf || ref.lessf != lessf)
      && SplitStateEquiv(ref.interp.st)
      && Inductive.Refines(ref, cspec, aspec)
      && (ref.interp.trans == Second)
  }

  lemma Refinement<Node0(!new), Node1(!new), Message0(!new), Message1(!new), Argument01(!new), Argument0(!new), Argument1(!new), Nondet(!new,00), Label01(!new), Label0(!new), Label1(!new), Interface01(!new), Interface0(!new), Interface1(!new), Carrier(!new)>(
    delay: nat,
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
    // TODO refactor?
    spec: API2.Coupling<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    lblr: Concrete.Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>,
    merge: ((Label0, Label1)) -> Label01,
    siginvar: Net.State<(Node0, Node1), Copair.T<Message0, Message1>> -> bool,
    id: Carrier -> Carrier)

    requires Concrete.StateInvarRefines(siginvar, Concrete.RefInvar(sign, spec, lblr), NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)))
    requires NetD.Refines(sign, NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)), lblr.v)
    requires NetD.Refines(Concrete.Sign0(sign), NetS.New(delay, Concrete.Sign0(sign), spec.0), lblr.0)
    requires NetD.Refines(Concrete.Sign1(sign), NetS.New(delay, Concrete.Sign1(sign), spec.1), lblr.1)
    requires Spec4.MergeInverts(delay, sign, spec, lblr, merge)

    ensures RefinesT(delay, sign, spec, lblr, merge, Fn.Identity<Carrier>)
  {
    var cspec := Concrete.Decorated(delay, sign, spec, lblr);
    var aspec := Abstract.Spec(delay, sign, spec, lblr.0, lblr.1, lblr.v.decor.base, lblr.v.localize, merge);

    var spec2 := Spec2.Split(cspec);
    var spec3 := Spec3.Split(spec2);

    var ref12 := Reimplement.EmbedT(Spec2.Refinement(), id);
    Spec2.Refines(cspec, id);
    assert Inductive.Refines(ref12, cspec, spec2);

    var ref23 := Retask.EmbedT(Spec3.Refinement(), id);
    Spec3.Refines(spec2, id);
    assert Inductive.Refines(ref23, spec2, spec3);

    var spec1 := Concrete.Spec(delay, sign, spec, lblr);

    var ref01 := Inductive.IdentityRefinementT(id).(invar := siginvar);
    Concrete.SoundnessT(delay, sign, siginvar, spec, lblr, id);
    assert Inductive.Refines(ref01, cspec, spec1);
    
    var ref34 := Refit.EmbedT(Spec4.RefinementHelper(merge), id);
    var ref14 := Inductive.Compose(Inductive.Compose(ref12, ref23), ref34);

    var spec4 := Spec4.Split(spec1, merge);
    Spec4.RefinesT(delay, sign, spec, lblr, merge, id);
    assert Inductive.Refines(ref14, spec1, spec4);

    var ref04 := Inductive.Compose(ref01, ref14);
    Inductive.Transitivity(ref01, ref14, cspec, spec1, spec4);
    assert Inductive.Refines(ref04, cspec, spec4);

    var ref45 := Abstract.New(id);
    Abstract.RefinesT(delay, sign, spec, lblr, merge, id);
    assert Inductive.Refines(ref45, spec4, aspec);

    var ref05 := Inductive.Compose(ref04, ref45);
    Inductive.Transitivity(ref04, ref45, cspec, spec4, aspec);
    assert Inductive.Refines(ref05, cspec, aspec);

    var ref := ref05.(interp := ref05.interp.(trans := Second));
    reveal Fn.Equiv();
    Inductive.Congruence(ref05, ref, cspec, aspec);
    assert Inductive.Refines(ref, cspec, aspec);

    reveal SplitStateEquiv();
  }
}

module MonolithDecomposition2 {
  import Fn = Function
  import Order
  import Copair

  import Inductive = SimpleInductive
  import Reimplement
  import Retask
  import Refit

  import Net = Network
  import NetS = SimpleNetwork
  import NetD = DecoratedNetwork
  import API2

  import Concrete = DecoratedNet2Monolith
  import Spec2 = HelperNet2ProductReimplement
  import Spec3 = HelperNet2ProductRetask
  import Spec4 = HelperNet2ProductRefit
  import Abstract = DecoratedNet2Parallel

  import Strength = SpecStrength

  function Second<T0, T1>(x: (T0, T1)) : T1 {
    x.1
  }

  ghost predicate {:opaque} SplitStateEquiv<Node0(!new), Node1(!new), Message0(!new), Message1(!new)>(
    fn: Net.State<(Node0, Node1), Copair.T<Message0, Message1>> -> (Net.State<Node0, Message0>, Net.State<Node1, Message1>))
  {
    forall st :: fn(st) == Concrete.SplitState(st)
  }

  ghost predicate RefinesT<Node0(!new), Node1(!new), Message0(!new), Message1(!new), Argument01(!new), Argument0(!new), Argument1(!new), Nondet(!new,00), Label01(!new), Label0(!new), Label1(!new), Interface01(!new), Interface0(!new), Interface1(!new), Carrier(!new)>(
    delay: nat,
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
    // TODO refactor?
    spec: API2.Coupling<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    lblr: Concrete.Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>,
    merge: ((Label0, Label1)) -> Label01,
    id: Carrier -> Carrier)
  {
    var cspec := Concrete.Decorated(delay, sign, spec, lblr);
    var aspec := ASpec(delay, sign, spec, lblr, merge);
    // var aspec := Abstract.Spec(delay, sign, spec, lblr.0, lblr.1, lblr.v.decor.base, lblr.v.localize, merge);

    var lessf := Fn.Identity<Order.T<Carrier>>;

    exists ref: Inductive.Refinement ::
      // noop, just for fast typechecking
      && (ref.lessf == lessf || ref.lessf != lessf)
      && SplitStateEquiv(ref.interp.st)
      && Inductive.Refines(ref, cspec, aspec)
      && (ref.interp.trans == Second)
  }

  ghost function AInvar<Node0(!new), Node1(!new), Message0(!new), Message1(!new), Argument01(!new), Argument0(!new), Argument1(!new), Nondet(!new,00), Label01(!new), Label0(!new), Label1(!new), Interface01(!new)>(
    invar: ((Net.State<Node0, Message0>, Net.State<Node1, Message1>), (Label0, Label1)) -> bool,

    delay: nat,
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
    spec: API2.Coupling<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    lblr: NetD.Labeler<(Node0, Node1), Copair.T<Message0, Message1>, Argument01, Nondet, Label01, Interface01>,
    merge: ((Label0, Label1)) -> Label01)
    : ((Net.State<Node0, Message0>, Net.State<Node1, Message1>), (Label0, Label1)) -> bool
  {
    (st: (Net.State<Node0, Message0>, Net.State<Node1, Message1>), trans: (Label0, Label1)) =>
      && invar(st, trans)
      && NetD.Invar(sign, NetS.New(delay, sign, API2.Program(spec, lblr.interface)), lblr)(Spec2.Invert(st), merge(trans))
  }
    
  ghost function ASpec<Node0(!new), Node1(!new), Message0(!new), Message1(!new), Argument01(!new), Argument0(!new), Argument1(!new), Nondet(!new,00), Label01(!new), Label0(!new), Label1(!new), Interface01(!new), Interface0(!new), Interface1(!new)>(
    delay: nat,
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
    // TODO refactor?
    spec: API2.Coupling<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    lblr: Concrete.Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>,
    merge: ((Label0, Label1)) -> Label01)
    : Abstract.SpecT<Label0, Label1, Node0, Node1, Message0, Message1>
  {
    var aspec := Abstract.Spec(delay, sign, spec, lblr.0, lblr.1, lblr.v.decor.base, lblr.v.localize, merge);
    aspec.(invar := AInvar(aspec.invar, delay, sign, spec, lblr.v, merge))
  }

  lemma InvertSplitState(st: Concrete.State)
    ensures st == Spec2.Invert(Concrete.SplitState(st))
  {
    reveal Spec2.MergeNodesHelper();
    reveal Spec2.MergeMessages0();
    reveal Spec2.MergeMessages1();
    reveal Concrete.SplitMessages0();
    reveal Concrete.SplitMessages1();
    reveal API2.SplitNodes0();
    reveal API2.SplitNodes1();

    forall evt | evt in st.sched.pendingm
      ensures evt in Spec2.Invert(Concrete.SplitState(st)).sched.pendingm
    {
      if evt.msg.I0? {
        assert Net.MessageEvent(created := evt.created, dest := evt.dest, src := evt.src, msg := evt.msg.0) in Concrete.SplitState(st).0.sched.pendingm;
      } else {
        assert Net.MessageEvent(created := evt.created, dest := evt.dest, src := evt.src, msg := evt.msg.1) in Concrete.SplitState(st).1.sched.pendingm;
      }
    }

    forall evt | evt in st.sched.donem
      ensures evt in Spec2.Invert(Concrete.SplitState(st)).sched.donem
    {
      if evt.msg.I0? {
        assert Net.MessageEvent(created := evt.created, dest := evt.dest, src := evt.src, msg := evt.msg.0) in Concrete.SplitState(st).0.sched.donem;
      } else {
        assert Net.MessageEvent(created := evt.created, dest := evt.dest, src := evt.src, msg := evt.msg.1) in Concrete.SplitState(st).1.sched.donem;
      }
    }
  }

  lemma Refinement<Node0(!new), Node1(!new), Message0(!new), Message1(!new), Argument01(!new), Argument0(!new), Argument1(!new), Nondet(!new,00), Label01(!new), Label0(!new), Label1(!new), Interface01(!new), Interface0(!new), Interface1(!new), Carrier(!new)>(
    delay: nat,
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,
    // TODO refactor?
    spec: API2.Coupling<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    lblr: Concrete.Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>,
    merge: ((Label0, Label1)) -> Label01,
    siginvar: Net.State<(Node0, Node1), Copair.T<Message0, Message1>> -> bool,
    id: Carrier -> Carrier)

    requires Concrete.StateInvarRefines(siginvar, Concrete.RefInvar(sign, spec, lblr), NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)))
    requires NetD.Refines(sign, NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)), lblr.v)
    requires NetD.Refines(Concrete.Sign0(sign), NetS.New(delay, Concrete.Sign0(sign), spec.0), lblr.0)
    requires NetD.Refines(Concrete.Sign1(sign), NetS.New(delay, Concrete.Sign1(sign), spec.1), lblr.1)
    requires Spec4.MergeInverts(delay, sign, spec, lblr, merge)

    ensures RefinesT(delay, sign, spec, lblr, merge, Fn.Identity<Carrier>)
  {
    var cspec := Concrete.Decorated(delay, sign, spec, lblr);
    var aspec := Abstract.Spec(delay, sign, spec, lblr.0, lblr.1, lblr.v.decor.base, lblr.v.localize, merge);
    var aspec' := ASpec(delay, sign, spec, lblr, merge);

    var spec2 := Spec2.Split(cspec);
    var spec3 := Spec3.Split(spec2);

    var ref12 := Reimplement.EmbedT(Spec2.Refinement(), id);
    Spec2.Refines(cspec, id);
    assert Inductive.Refines(ref12, cspec, spec2);

    var ref23 := Retask.EmbedT(Spec3.Refinement(), id);
    Spec3.Refines(spec2, id);
    assert Inductive.Refines(ref23, spec2, spec3);

    var spec1 := Concrete.Spec(delay, sign, spec, lblr);

    var ref01 := Inductive.IdentityRefinementT(id).(invar := siginvar);
    Concrete.SoundnessT(delay, sign, siginvar, spec, lblr, id);
    assert Inductive.Refines(ref01, cspec, spec1);
    
    var ref34 := Refit.EmbedT(Spec4.RefinementHelper(merge), id);
    var ref14 := Inductive.Compose(Inductive.Compose(ref12, ref23), ref34);

    var spec4 := Spec4.Split(spec1, merge);
    Spec4.RefinesT(delay, sign, spec, lblr, merge, id);
    assert Inductive.Refines(ref14, spec1, spec4);

    var ref04 := Inductive.Compose(ref01, ref14);
    Inductive.Transitivity(ref01, ref14, cspec, spec1, spec4);
    assert Inductive.Refines(ref04, cspec, spec4);

    var ref45 := Abstract.New(id);
    Abstract.RefinesT(delay, sign, spec, lblr, merge, id);
    assert Inductive.Refines(ref45, spec4, aspec);

    var ref05 := Inductive.Compose(ref04, ref45);
    Inductive.Transitivity(ref04, ref45, cspec, spec4, aspec);
    assert Inductive.Refines(ref05, cspec, aspec);

    var ref := ref05.(interp := ref05.interp.(trans := Second));
    reveal Fn.Equiv();
    Inductive.Congruence(ref05, ref, cspec, aspec);
    assert Inductive.Refines(ref, cspec, aspec);

    // var invar' := (st, trans) => aspec.invar(st, trans) && NetD.Invar(sign, NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)), lblr.v)(Spec2.Invert(st), merge(trans));
    // var aspec' := aspec.(invar := invar');

    forall st, trans
      ensures
        var ast := ref.interp.st(st); 
        var atrans := ref.interp.trans(trans); 
        var st' := cspec.next(st, trans); 
        var ast' := aspec.next(ast, atrans); 
        ref.invar(st) && cspec.invar(st, trans) && aspec.invar(ast, atrans) && ast' == ref.interp.st(st') ==> aspec'.invar(ast, atrans)
    {
      var ast := ref.interp.st(st); 
      var atrans := ref.interp.trans(trans); 
      var st' := cspec.next(st, trans); 
      var ast' := aspec.next(ast, atrans); 

      if ref.invar(st) && cspec.invar(st, trans) && aspec.invar(ast, atrans) && ast' == ref.interp.st(st') {
        assert spec1.invar(st, trans) by {
          reveal Inductive.Refines();
          assert Inductive.Refines(ref01, cspec, spec1);
          assert Inductive.RefinesLocal(Inductive.SafeCore(ref01), cspec, spec1, st, trans);
        }

        assert NetD.Invar(sign, NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)), lblr.v)(st, trans.0) by {
          reveal NetD.ConsistentInterface();
        }

        assert st == Spec2.Invert(ast) by {
          InvertSplitState(st);
        }          

        assert trans.0 == merge(atrans) by {
          reveal Spec4.MergeInverts();
        }

        assert NetD.Invar(sign, NetS.New(delay, sign, API2.Program(spec, lblr.v.interface)), lblr.v)(Spec2.Invert(ast), merge(atrans));
      }
    }

    reveal Strength.StrengtheningInit();
    reveal Strength.StrengtheningInvar();
    Strength.Strengthening(ref, cspec, aspec, aspec'.init, aspec'.invar);
    assert Inductive.Refines(ref, cspec, aspec');

    reveal SplitStateEquiv();
  }
}

module NodeInvar2 {
  import Fn = Function
  import Copair
  import Option
  
  import API2

  import Pair = SpecPair

  import Base1 = HelperNet2ProductReimplement
  import Base = HelperNet2ProductRefit
  import Parallel = DecoratedNet2Parallel
  import Parallel2 = MonolithDecomposition2

  import Inductive = SimpleInductive
  import Order

  import Net = Network
  import NetS = SimpleNetwork
  import NetD = DecoratedNetwork
  import MonolithD = DecoratedNet2Monolith

  import NodeInvar

  ghost predicate {:opaque} SeqAt<Node0, Node1, Message0, Message1>(ninvar: ((Node0, Node1)) -> bool, st: (Net.State<Node0, Message0>, Net.State<Node1, Message1>)) {
    forall i: nat | Net.Honest(st.0, i) && Net.Honest(st.1, i) :: ninvar((st.0.nodes[i].v, st.1.nodes[i].v))
  }

  ghost function Seq<Node0, Node1, Message0, Message1>(ninvar: ((Node0, Node1)) -> bool) : ((Net.State<Node0, Message0>, Net.State<Node1, Message1>)) -> bool {
    (st: (Net.State<Node0, Message0>, Net.State<Node1, Message1>)) => 
      && Parallel.HonestNodesMatch(st.0.nodes, st.1.nodes)
      && SeqAt(ninvar, st)
  }

  ghost function Attach<Node0, Node1, Message0, Message1, Transition>(
    sinvar: ((Net.State<Node0, Message0>, Net.State<Node1, Message1>), Transition) -> bool,
    ninvar: ((Node0, Node1)) -> bool)
    : ((Net.State<Node0, Message0>, Net.State<Node1, Message1>), Transition) -> bool
  {
    (st: (Net.State<Node0, Message0>, Net.State<Node1, Message1>), trans: Transition) =>
      && sinvar(st, trans)
      && Seq(ninvar)(st)
  }

  lemma Lift<Node0(!new), Node1(!new), Message0(!new), Message1(!new), Argument01(!new), Argument0(!new), Argument1(!new), Nondet(!new,00), Label01(!new), Label0(!new), Label1(!new), Interface01(!new), Interface0(!new), Interface1(!new)>(
    prog2: API2.Coupling<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Interface01>,
    invar: ((Node0, Node1)) -> bool,

    delay: nat,
    sign: Net.Signer<Copair.T<Message0, Message1>, Nondet>,

    lblr: MonolithD.Labeler<Node0, Node1, Message0, Message1, Argument01, Argument0, Argument1, Nondet, Label01, Label0, Label1, Interface01, Interface0, Interface1>,
    
    // physical: Label01 -> Net.Transition<Copair.T<Message0, Message1>, Argument01, Nondet>,
    // localize: Label01 -> Option.T<Interface01>,

    merge: ((Label0, Label1)) -> Label01)

    requires
      var prog := API2.Program(prog2, lblr.v.interface);
      NodeInvar.Refines(prog.init, prog.run, invar)
    ensures
      var spec := Parallel2.ASpec(delay, sign, prog2, lblr, merge);
      // var spec := Parallel.Spec(delay, sign, prog2, lblr.0, lblr.1, lblr.v.decor.base, lblr.v.localize, merge);
      Inductive.Refines(Inductive.IdentityRefinementT(Fn.Identity<()>).(invar := Seq(invar)), spec, spec.(invar := Attach(spec.invar, invar)))
  {
    var prog := API2.Program(prog2, lblr.v.interface);

    // var cspec := Parallel.Spec(delay, sign, prog2, lblr.0, lblr.1, lblr.v.decor.base, lblr.v.localize, merge);
    var cspec := Parallel2.ASpec(delay, sign, prog2, lblr, merge);
    var aspec := cspec.(invar := Attach(cspec.invar, invar));
    var ref := Inductive.IdentityRefinementT(Fn.Identity<()>).(invar := Seq(invar));

    forall st
      ensures Inductive.RefinesInit(Inductive.SafeCore(ref), cspec, aspec, st)
    {
      if cspec.init(st) {
        forall i: nat | Net.Honest(st.0, i) && Net.Honest(st.1, i)
          ensures invar((st.0.nodes[i].v, st.1.nodes[i].v))
        {
          reveal NodeInvar.Init();
          var nodes := Base1.Invert(st).nodes;
          reveal Base1.MergeNodesHelper();
          reveal Parallel.MergeNodesHelper(); // TODO redundancy with Base1.MergeNodesHelper
          assert NodeInvar.InitAt(prog.init, invar, nodes, i);
          assert nodes[i].v == (st.0.nodes[i].v, st.1.nodes[i].v);
          reveal Parallel.HonestNodesMatch();
          reveal API2.SplitNodes0();
          reveal API2.SplitNodes1();

          assert prog2.0.init(st.0.nodes);
          assert prog2.1.init(st.1.nodes);
          assert prog2.joint.init(Parallel.MergeNodes(st.0.nodes, st.1.nodes));

          assert API2.SplitNodes0(nodes) == st.0.nodes;
          assert API2.SplitNodes1(nodes) == st.1.nodes;

          assert nodes == Parallel.MergeNodes(st.0.nodes, st.1.nodes);
          assert prog.init == API2.InitProduct(prog2.joint.init, prog2.0.init, prog2.1.init);

          assert prog2.joint.init(nodes);
          assert prog2.0.init(API2.SplitNodes0(nodes));
          assert prog2.1.init(API2.SplitNodes1(nodes));
          assert API2.InitProduct(prog2.joint.init, prog2.0.init, prog2.1.init)(Parallel.MergeNodes(st.0.nodes, st.1.nodes));

          assert prog.init(nodes);
          assert invar(nodes[i].v);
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
        forall i: nat | Net.Honest(st'.0, i) && Net.Honest(st'.1, i)
          ensures invar((st'.0.nodes[i].v, st'.1.nodes[i].v))
        {
          var node := (st.0.nodes[i].v, st.1.nodes[i].v);
          var node' := (st'.0.nodes[i].v, st'.1.nodes[i].v);
          assert invar(node) by { reveal SeqAt(); }
          assert Parallel.MergeSplit(sign, lblr.0.decor.base, lblr.1.decor.base, lblr.v.decor.base, lblr.v.localize, prog2.joint.dispatch, merge, trans);
          var ptrans := (lblr.0.decor.base(trans.0), lblr.1.decor.base(trans.1));
          var jtrans := lblr.v.decor.base(merge(trans));
          assert ptrans == MonolithD.SplitTransition(prog2.joint.dispatch, sign, jtrans, lblr.v.localize(merge(trans)));

          assert st'.0 == Net.Next(MonolithD.Sign0(sign), prog2.0.auth, prog2.0.run)(st.0, lblr.0.decor.base(trans.0));

          if ptrans.0.Local? && Net.Receivable(ptrans.0.l) && (i == ptrans.0.dest) {
            assert node'.0 == prog2.0.run(node.0, Net.AsReceive(MonolithD.Sign0(sign), ptrans.0.l)).0;
          } else {
            assert node'.0 == node.0;
          }
          if ptrans.1.Local? && Net.Receivable(ptrans.1.l) && (i == ptrans.1.dest) {
            assert node'.1 == prog2.1.run(node.1, Net.AsReceive(MonolithD.Sign1(sign), ptrans.1.l)).0;
          } else {
            assert node'.1 == node.1;
          }

          assert prog.run == API2.RunProduct(lblr.v.interface, prog2.joint.dispatch, prog2.0.run, prog2.1.run);


          assert NetD.Invar(sign, NetS.New(delay, sign, API2.Program(prog2, lblr.v.interface)), lblr.v)(Base1.Invert(st), merge(trans));
          // assume NetD.Refines(sign, NetS.New(delay, sign, API2.Program(prog2, lblr.v.interface)), lblr.v);

          // assert Decor.Invar(lblr.decor.relabel, lblr.decor.base, BaseSpec.Embed(net).invar)(st, lbl);
          assert NetD.ConsistentInterface(sign, lblr.v, Base1.Invert(st), merge(trans));
          // assume NetD.ConsistentInterface(sign, lblr.v, Base1.Invert(st), merge(trans));

          assert Parallel.HonestNodesMatch(st.0.nodes, st.1.nodes);
          assert |st.0.nodes| == |st.1.nodes| by { reveal Parallel.HonestNodesMatch(); }

          reveal Parallel.HonestNodesMatch();
          reveal Base1.MergeNodesHelper();
          reveal Parallel.MergeNodesHelper(); // TODO redundancy with Base1.MergeNodesHelper
          reveal API2.SplitNodes0();
          reveal API2.SplitNodes1();
          assert (st.0.nodes[i].v, st.1.nodes[i].v) == Base1.Invert(st).nodes[i].v;

          if jtrans.Local? && Net.Receivable(jtrans.l) && (i == jtrans.dest) {
            var recv := Net.AsReceive(sign, jtrans.l);
            var recv2 := prog2.joint.dispatch(recv, lblr.v.interface(node, recv));
            assert NodeInvar.NextAt(prog.run, invar, node, recv) by { reveal NodeInvar.Next(); }

            assert ptrans.0.Local?;
            assert ptrans.0.l == MonolithD.SplitLocal0(prog2.joint.dispatch, sign, jtrans.l, lblr.v.localize(merge(trans)));
            // assert !jtrans.l.Noop?;
            // assert !jtrans.l.Fault?;

            var cond0 := ptrans.0.Local? && Net.Receivable(ptrans.0.l) && (i == ptrans.0.dest);
            if API2.DispatchReceive0(recv, recv2.0).Some? {
              assert prog.run(node, recv).0.0 == prog2.0.run(node.0, API2.DispatchReceive0(recv, recv2.0).v).0;
              reveal NetD.ConsistentInterface();
              assert cond0;
              assert node'.0 == prog.run(node, recv).0.0;

            } else {
              assert prog.run(node, recv).0.0 == node.0;
              assert ptrans.0.dest == jtrans.dest;
              assert i == ptrans.0.dest;

              assert (recv.Call? || (recv.Message? && recv.msg.I1?)) && recv2.0.None?;
              // assume Base.MergeInverts(delay, sign, prog2, lblr, merge);
              reveal Base.MergeInverts();

              // assume NetD.Consistent(sign, NetS.New(delay, sign, prog), lblr.v, Base1.Invert(st), jtrans);

              var sign0 := MonolithD.Sign0(sign);
              var sign1 := MonolithD.Sign1(sign);
              var spec0 := NetD.Spec(sign0, NetS.New(delay, sign0, prog2.0), lblr.0);
              var spec1 := NetD.Spec(sign1, NetS.New(delay, sign1, prog2.1), lblr.1);

              // assume NetD.ConsistentInterface(sign, MonolithD.Embed(sign, prog2, lblr), Base1.Invert(st), (merge(trans), trans));
              // reveal Base1.MergeNodesHelper();
              // reveal Parallel.MergeNodesHelper(); // TODO redundancy with Base1.MergeNodesHelper
              // reveal Parallel.HonestNodesMatch();
              // reveal API2.SplitNodes0();
              // reveal API2.SplitNodes1();

              // assume NetD.Consistent(sign, NetS.New(delay, sign, prog), MonolithD.Embed(sign, prog2, lblr), Base1.Invert(st), jtrans);
              // var sign0 := MonolithD.Sign0(sign);
              // assume NetD.Consistent(sign0, NetS.New(delay, sign0, prog2.0), lblr.0, st.0, ptrans.0);
              // var sign1 := MonolithD.Sign1(sign);
              // assume NetD.Consistent(sign1, NetS.New(delay, sign1, prog2.1), lblr.1, st.1, ptrans.1);
              // assume NetD.Consistent(sign, NetS.New(delay, sign, prog2), lblr.v, st, trans);

              assert ptrans.0.l.Call? || ptrans.0.l.Message? || ptrans.0.l.Noop?;
              if Net.Receivable(ptrans.0.l) {
                assert ptrans.0.l.Call? || ptrans.0.l.Message?;
                assert prog2.joint.dispatch(Net.AsReceive(sign, jtrans.l), lblr.v.localize(merge(trans))).0.Some?;



                // assert Parallel.Init(Pair.Spec(spec0, spec1).init, prog2)(st) by {
                //   reveal Base1.MergeNodesHelper();
                //   reveal Parallel.MergeNodesHelper(); // TODO redundancy with Base1.MergeNodesHelper
                //   reveal Parallel.HonestNodesMatch();
                //   reveal API2.SplitNodes0();
                //   reveal API2.SplitNodes1();
                // }

                var ctrans := lblr.v.decor.base(merge(trans));
                assert lblr.v.localize(merge(trans)) == lblr.v.interface((st.0.nodes[i].v, st.1.nodes[i].v), Net.AsReceive(sign, ctrans.l)) by {
                  reveal NetD.ConsistentInterface();
                }

                assert lblr.v.interface((st.0.nodes[i].v, st.1.nodes[i].v), Net.AsReceive(sign, lblr.v.decor.base(merge(trans)).l)) == lblr.v.localize(merge(trans));
                

                assert lblr.v.interface((st.0.nodes[i].v, st.1.nodes[i].v), recv) == lblr.v.localize(merge(trans));

                assert lblr.v.interface(node, recv) == lblr.v.localize(merge(trans));
                assert recv2.0.Some?;

                // assert ptrans.0.l.Noop?;

                assert false;
              }
              assert !Net.Receivable(ptrans.0.l);
              // assert !(ptrans.0.Local? && Net.Receivable(ptrans.0.l) && (i == ptrans.0.dest));
              assert !cond0;
              assert node'.0 == prog.run(node, recv).0.0 by {
                reveal NetD.ConsistentInterface();
              }                
            }


            assert node'.0 == prog.run(node, recv).0.0;
            assert node'.1 == prog.run(node, recv).0.1 by {
              reveal NetD.ConsistentInterface();
            }
            assert invar(node');
          } else {
            assert invar(node');
          }
        }
        reveal SeqAt();
        assert ref.invar(st') by {
          reveal Parallel.HonestNodesMatch();
        }
      }
    }

    assert (forall less :: Order.WellFounded(less) ==> Order.WellFounded(ref.lessf(less)));
    assert (forall less, atask, st, st', trans, trans', mu, mu' :: Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu'));

    reveal Inductive.Refines();
  }
}

// ./dafny-profile.py --dafny `which dafny` 20 *SoundnessLocal* eref.dfy
