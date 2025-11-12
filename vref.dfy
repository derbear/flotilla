include "std.dfy"
include "api.dfy"
include "net.dfy"
include "net2.dfy"
include "spec.dfy"
include "pbft.dfy"
include "label.dfy"
include "principle.dfy"

include "vref.h.dfy" 

include "cref.h.dfy" 
include "lref.h.dfy"

module ParallelVoterPollRefinement {
  import Fn = Function
  import Option
  import Copair

  import API

  import BaseSpec = SimpleSpec

  import Concrete = ConcreteVoterPoll
  import Abstract = VoterQuorum

  import Parallel = DecoratedNet2Parallel
  import Parallel2 = MonolithDecomposition2

  import Left = ConcreteCompoundPoll
  import Right = ConcreteEphemeralPoll

  import Impl = ByzantineGradedVoterImplementation
  import ImplLeft = ByzantineCompoundVotingRoundImplementation

  import Monolith = DecoratedNet2Monolith

  type Signer<!Value, !Sig> = Concrete.Signer

  function Merge(xtrans: (Left.Transition2, Right.Transition)) : Concrete.Transition {
    var trans := (xtrans.0.0, xtrans.1);
    if trans.0.Noop? && trans.1.Noop? then
      Concrete.Noop(dest := trans.0.dest)
    else if trans.0.Stabilize? then
      Concrete.Stabilize
    else if trans.0.Tick? then
      Concrete.Tick
    else if trans.0.Timeout? then
      Concrete.Timeout(dest := trans.0.dest, time := trans.0.time, meta := trans.0.meta)
    else if trans.0.Fault? then
      Concrete.Fault(dest := trans.0.dest, tx := API.Transmit(dest := trans.0.tx.dest, msg := Copair.I0(trans.0.tx.msg)))
    else if trans.1.Fault? then
      Concrete.Fault(dest := trans.0.dest, tx := API.Transmit(dest := trans.1.tx.dest, msg := Copair.I1(trans.1.tx.msg)))
    else if trans.0.Message? then
      Concrete.Message(dest := trans.0.dest, created := trans.0.created, src := trans.0.src, msg := Copair.I0(trans.0.msg), presig := trans.0.presig, meta := trans.0.meta) 
    else if trans.1.Message? then
      if trans.0.Call? then
        Concrete.Message(dest := trans.1.dest, created := trans.1.created, src := trans.1.src, msg := Copair.I1(trans.1.msg), presig := trans.1.presig, meta := trans.0.meta)
      else
        Concrete.Message(dest := trans.1.dest, created := trans.1.created, src := trans.1.src, msg := Copair.I1(trans.1.msg), presig := trans.1.presig, meta := Option.None)
    else if trans.0.Call? then
      Concrete.Call(dest := trans.0.dest, arg := trans.0.arg, meta := trans.0.meta)
    else
      Concrete.Noop(0)
  }

  ghost function CSpec<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, duration0: nat) : BaseSpec.T<(Left.State, Right.State), (Left.Transition2, Right.Transition), Copair.T<Left.Task, Right.Task>> {
    var lblr := Monolith.Embed(Monolith.Sign0(sign), ImplLeft.Coupling(duration0), Left.DecomposeLabeler(Monolith.Sign0(sign), delay, duration0));
    Parallel2.ASpec(delay, sign, Impl.Coupling(duration0), Concrete.DecomposeLabeler(sign, delay, duration0), Merge)
  }
}

module VoterPollDecomposition {
  import Fn = Function
  import Option
  import Copair
  import Partition
  import Quorum

  import Spec = SimpleSpec

  import API
  import API2
  import Net = Network
  import NetS = SimpleNetwork
  import NetD = DecoratedNetwork

  import Inductive = SimpleInductive
  import Abstraction = SimpleSpecAbstraction
  import Order

  import Shared = SharedCode
  import Impl = ByzantineGradedVoterImplementation
  import ImplLeft = ByzantineCompoundVotingRoundImplementation
  import ImplLeftRight = ByzantineLatentVotingRoundImplementation
  import ByzantineEphemeralVotingRoundImplementation
  import ByzantineCompoundVotingRoundImplementation

  import Concrete = ConcreteVoterPoll
  import Abstract = VoterQuorum

  import Ref12 = ParallelVoterPollRefinement

  import Decompose = MonolithDecomposition
  import Monolith = DecoratedNet2Monolith
  import MonolithD = DecoratedNet2Monolith
  import Parallel = DecoratedNet2Parallel
  import Parallel2 = MonolithDecomposition2
  import Spec4 = HelperNet2ProductRefit
  import NodeInvar
  import NodeInvar2

  import RightC = ConcreteEphemeralPoll
  import RightA = EphemeralQuorum

  import LeftC = ConcreteCompoundPoll
  import LeftA = CompoundQuorum

  import ConcreteEphemeralPoll
  import ConcreteEphemeralPollBase

  import ConcreteLatentPoll
  import ConcreteLatentPollBase

  import ConcreteCompoundPoll
  import ConcreteCompoundPollBase

  import Left = ConcreteCompoundPoll
  import Right = ConcreteEphemeralPoll

  import LeftPkgMinus = CompoundPollPackage
  import LeftPkg = CompoundPollPackagePlus
  import RightPkg = EphemeralPollPackage
  import Pkg = VoterPollPackage

  import Pair = SpecPair
  import Strength = SpecStrength

  lemma DecomposesMergeInverts<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, duration0: nat)
    ensures Spec4.MergeInverts(delay, sign, Impl.Coupling(duration0), Concrete.DecomposeLabeler(sign, delay, duration0), Ref12.Merge)
  {
    var lblr := Concrete.DecomposeLabeler(sign, delay, duration0);

    reveal Spec4.MergeInverts();
    reveal API2.SplitNodes0();
    reveal API2.SplitNodes1();

    var merge := Ref12.Merge;

    var cspec := Monolith.Spec(delay, sign, Impl.Coupling(duration0), lblr);

    forall st, trans: (Concrete.Transition, (LeftC.Transition2, RightC.Transition)) | cspec.invar(st, trans)
      ensures trans.0 == merge(trans.1)
    {
      var stx := Monolith.SplitState(st);

      var lblr2 := Monolith.Labeler(
        v := Concrete.Labeler(sign, delay, duration0),
        0 := Monolith.Embed(Monolith.Sign0(sign), ImplLeft.Coupling(duration0), LeftC.DecomposeLabeler(Monolith.Sign0(sign), delay, duration0)),
        1 := RightC.Labeler(Monolith.Sign1(sign), delay, duration0));

      var strans := Monolith.SplitTransition(Impl.Coupling(duration0).joint.dispatch, sign, lblr2.v.decor.base(trans.0), lblr2.v.localize(trans.0));

      assert ((lblr2.0.decor.base(trans.1.0), lblr2.1.decor.base(trans.1.1)) == strans);

      assert
        && (trans.0 == lblr2.v.decor.relabel(st, lblr2.v.decor.base(trans.0)))
        && (trans.1.0 == lblr2.0.decor.relabel(stx.0, lblr2.0.decor.base(trans.1.0)))
        && (trans.1.1 == lblr2.1.decor.relabel(stx.1, lblr2.1.decor.base(trans.1.1)));

      assert Spec4.ValidTransition(sign, Impl.Coupling(duration0).joint.dispatch, lblr2, st, trans.0, trans.1.0, trans.1.1);

      if trans.0.Timeout? {
        assert trans.1.0.0.Timeout?;
        assert trans.1.0.1.0.Timeout?;
        assert trans.1.0.1.1.Timeout?;
        assert trans.1.1.Timeout?;
        assert trans.0 == merge(trans.1);
      } else {
        assert trans.0 == merge(trans.1);
      }
    }
  }

  lemma Decomposes<Value(!new), Sig(!new,00), Carrier(!new)>(sign: Concrete.Signer, delay: nat, duration0: nat)
    ensures Parallel2.RefinesT(delay, sign, Impl.Coupling(duration0), Concrete.DecomposeLabeler(sign, delay, duration0), Ref12.Merge, Fn.Identity<Carrier>)
  {
    var lblr := Concrete.DecomposeLabeler(sign, delay, duration0);

    assert Spec4.MergeInverts(delay, sign, Impl.Coupling(duration0), lblr, Ref12.Merge) by {
      DecomposesMergeInverts(sign, delay, duration0);
    }

    SignatureCorrectness(sign, delay, duration0);

    var sign0 := Monolith.Sign0(sign);
    var sign1 := Monolith.Sign1(sign);

    ComponentsRefine(sign, delay, duration0);

    Parallel2.Refinement(delay, sign, Impl.Coupling(duration0), lblr, Ref12.Merge, Fn.Constant(true), Fn.Identity<Carrier>);
  }

  lemma SignatureCorrectness<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, duration0: nat)
    ensures Monolith.StateInvarRefines(Fn.Constant(true), Monolith.RefInvar(sign, Impl.Coupling(duration0), Concrete.DecomposeLabeler(sign, delay, duration0)), NetS.New(delay, sign, API2.Program(Impl.Coupling(duration0), Concrete.DecomposeLabeler(sign, delay, duration0).v.interface)))
  {
    var cspec := NetS.New(delay, sign, API2.Program(Impl.Coupling(duration0), Concrete.DecomposeLabeler(sign, delay, duration0).v.interface));
    var cspec' := Spec.Embed(cspec);
    var minvar := Fn.Constant(true);
    var invar := Monolith.RefInvar(sign, Impl.Coupling(duration0), Concrete.DecomposeLabeler(sign, delay, duration0));
    forall st
      ensures cspec.init(st) ==> minvar(st)
    {
    }

    forall st, trans
      ensures minvar(st) ==> invar(st, trans)
      ensures minvar(st) ==> minvar(cspec'.next(st, trans))
    {
    }

    reveal Monolith.StateInvarRefines();
  }

  lemma ComponentsRefine0<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, duration0: nat)
    ensures NetD.Refines(Monolith.Sign0(sign), NetS.New(delay, Monolith.Sign0(sign), Impl.Coupling(duration0).0), Concrete.DecomposeLabeler(sign, delay, duration0).0)
  {
    reveal NetD.ConsistentInterface();
    reveal NetD.Refines();
  }

  lemma ComponentsRefine1<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, duration0: nat)
    ensures NetD.Refines(Monolith.Sign1(sign), NetS.New(delay, Monolith.Sign1(sign), Impl.Coupling(duration0).1), Concrete.DecomposeLabeler(sign, delay, duration0).1)
  {
    Right.NetDecorates(Monolith.Sign1(sign), delay, duration0);
  }

  lemma ComponentsRefine2<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, duration0: nat)
    ensures NetD.Refines(sign, NetS.New(delay, sign, API2.Program(Impl.Coupling(duration0), Concrete.DecomposeLabeler(sign, delay, duration0).v.interface)), Concrete.DecomposeLabeler(sign, delay, duration0).v)
  {
    reveal NetD.ConsistentInterface();
    reveal NetD.Refines();
  }

  lemma ComponentsRefine<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, duration0: nat)
    ensures NetD.Refines(sign, NetS.New(delay, sign, API2.Program(Impl.Coupling(duration0), Concrete.DecomposeLabeler(sign, delay, duration0).v.interface)), Concrete.DecomposeLabeler(sign, delay, duration0).v)
    ensures NetD.Refines(Monolith.Sign0(sign), NetS.New(delay, Monolith.Sign0(sign), Impl.Coupling(duration0).0), Concrete.DecomposeLabeler(sign, delay, duration0).0)
    ensures NetD.Refines(Monolith.Sign1(sign), NetS.New(delay, Monolith.Sign1(sign), Impl.Coupling(duration0).1), Concrete.DecomposeLabeler(sign, delay, duration0).1)
  {
    ComponentsRefine0(sign, delay, duration0);
    ComponentsRefine1(sign, delay, duration0);
    ComponentsRefine2(sign, delay, duration0);
  }

  type Refinement<!Value, !Sig, !Carrier, !AbstractCarrier> = Inductive.Refinement<
    (LeftC.State, RightC.State),
    (LeftC.Transition2, RightC.Transition),
    Copair.T<LeftC.Task, RightC.Task>,
    Carrier,
    (LeftA.State, RightA.State),
    (LeftA.Transition, RightA.Transition),
    Copair.T<LeftA.Task, RightA.Task>,
    AbstractCarrier>

  lemma NextConsistent00<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, duration0: nat, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition))
    requires Ref12.CSpec(sign, delay, duration0).invar(st, trans)
    ensures NextConsistency00(sign, delay, duration0, st, trans)
  {
    reveal API2.SplitNodes0();
    reveal API2.SplitNodes1();
    reveal Monolith.SplitMessages0();
    reveal Monolith.SplitMessages1();
  }

  lemma NextConsistent01<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, duration0: nat, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition))
    requires Ref12.CSpec(sign, delay, duration0).invar(st, trans)
    ensures NextConsistency01(sign, delay, duration0, st, trans)
  {
    reveal API2.SplitNodes0();
    reveal API2.SplitNodes1();
    reveal Monolith.SplitMessages0();
    reveal Monolith.SplitMessages1();
  }

  ghost predicate NextConsistency00<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, duration0: nat, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition)) {
    var st' := Ref12.CSpec(sign, delay, duration0).next(st, trans);

    var sign0 := MonolithD.Sign0(sign);
    var sign00 := MonolithD.Sign0(sign0);
    var vtrans0 := LeftC.Relabel(sign0, delay, duration0)(st.0, LeftC.Base(trans.0.0));
    var strans0 := Monolith.SplitTransition(ImplLeft.Split, sign0, LeftC.Base(trans.0.0), LeftC.Localize(vtrans0));
    var st0' := ConcreteEphemeralPollBase.New(sign00, delay, duration0).next(Monolith.SplitState(st.0).0, strans0.0);

    st0'.nodes == Monolith.SplitState(st'.0).0.nodes
  }

  ghost predicate NextConsistency01<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, duration0: nat, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition)) {
    var st' := Ref12.CSpec(sign, delay, duration0).next(st, trans);

    var sign0 := MonolithD.Sign0(sign);
    var sign01 := MonolithD.Sign1(sign0);
    var vtrans0 := LeftC.Relabel(sign0, delay, duration0)(st.0, LeftC.Base(trans.0.0));
    var strans0 := Monolith.SplitTransition(ImplLeft.Split, sign0, LeftC.Base(trans.0.0), LeftC.Localize(vtrans0));
    var st1' := ConcreteLatentPollBase.New(sign01, delay, duration0).next(Monolith.SplitState(st.0).1, strans0.1);

    st1'.nodes == Monolith.SplitState(st'.0).1.nodes
  }

  lemma NodeComponent00(st: (LeftC.State, RightC.State), i: nat)
    ensures |Monolith.SplitState(st.0).0.nodes| == |st.0.nodes|
    ensures Net.Honest(Monolith.SplitState(st.0).0, i) == Net.Honest(st.0, i)
    ensures Net.Honest(st.0, i) ==> (Monolith.SplitState(st.0).0.nodes[i].v == st.0.nodes[i].v.0)
  {
    reveal API2.SplitNodes0();
    reveal API2.SplitNodes1();
  }

  lemma NodeComponent01(st: (LeftC.State, RightC.State), i: nat)
    ensures |Monolith.SplitState(st.0).1.nodes| == |st.0.nodes|
    ensures Net.Honest(Monolith.SplitState(st.0).1, i) == Net.Honest(st.0, i)
    ensures Net.Honest(st.0, i) ==> (Monolith.SplitState(st.0).1.nodes[i].v == st.0.nodes[i].v.1)
  {
    reveal API2.SplitNodes0();
    reveal API2.SplitNodes1();
  }

  ghost predicate {:opaque} HonestInvar(st: (LeftC.State, RightC.State)) {
    var honest1 := Shared.MapSome(st.1.nodes);
    var honest00 := Shared.MapSome(Monolith.SplitState(st.0).0.nodes);
    var honest01 := Shared.MapSome(Monolith.SplitState(st.0).1.nodes);

    && (honest1 == honest00)
    && (honest1 == honest01)
  }

  // TODO fix: modify to remove SplitState
  ghost predicate FixedEqVal<Value, Sig>(st: (LeftC.State, RightC.State), val: Value) {
    ConcreteEphemeralPoll.MapEqVal(st.1.nodes, val) == ConcreteLatentPoll.MapFixed(val, Monolith.SplitState(st.0).1.nodes)
  }

  ghost predicate {:opaque} FixedEq<Value(!new), Sig>(st: (LeftC.State, RightC.State)) {
    forall val :: FixedEqVal(st, val)
  }

  ghost predicate PhaseEqAt(st: (LeftC.State, RightC.State), i: nat) {
    Net.Honest(st.0, i) && Net.Honest(st.1, i) ==> 
      && (st.0.nodes[i].v.0.phase == st.1.nodes[i].v.phase)
      && (st.0.nodes[i].v.1.phase == st.1.nodes[i].v.phase)
      && (st.0.nodes[i].v.0.duration0 == st.1.nodes[i].v.duration0)
      && (st.0.nodes[i].v.1.duration0 == st.1.nodes[i].v.duration0)
  }

  ghost predicate {:opaque} PhaseEq(st: (LeftC.State, RightC.State)) {
    forall i: nat | Net.Honest(st.0, i) && Net.Honest(st.1, i) :: PhaseEqAt(st, i)
  }

  ghost predicate ClaimEqAt(st: (LeftC.State, RightC.State), i: nat) {
    Net.Honest(st.0, i) && Net.Honest(st.1, i) ==> 
      && !st.0.nodes[i].v.1.claim.AuthOld?
      && (st.1.nodes[i].v.claim.None? == !st.0.nodes[i].v.1.claim.AuthEntry?)
      && (st.1.nodes[i].v.claim.Some? ==> st.1.nodes[i].v.claim.v == st.0.nodes[i].v.1.claim.val)
  }

  ghost predicate {:opaque} ClaimEq(st: (LeftC.State, RightC.State)) {
    forall i: nat | Net.Honest(st.0, i) && Net.Honest(st.1, i) :: ClaimEqAt(st, i)
  }

  ghost predicate SizeEqAt(st: (LeftC.State, RightC.State), i: nat) {
    && (Net.Honest(st.0, i) == Net.Honest(st.1, i))
    && (Net.Honest(st.0, i) ==>
      && (|st.0.nodes[i].v.0.votes| == |st.0.nodes[i].v.1.cert.reports|)
      && (|st.0.nodes[i].v.0.votes| == |st.1.nodes[i].v.votes|))
  }

  ghost predicate {:opaque} SizeEq(st: (LeftC.State, RightC.State)) {
    forall i: nat | Net.Honest(st.0, i) && Net.Honest(st.1, i) :: SizeEqAt(st, i)
  }

  ghost predicate {:opaque} TransitionLabeling<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, trans: (LeftC.Transition2, RightC.Transition)) {
    var strans := Monolith.SplitTransition(ImplLeft.Split, Monolith.Sign0(sign), LeftC.Base(trans.0.0), Left.Localize(trans.0.0));
    && (Right.InvertT(trans.0.1.0) == strans.0)
    && (ConcreteLatentPoll.Base(trans.0.1.1) == strans.1)
    && ((Left.Base(trans.0.0), Right.InvertT(trans.1)) == Monolith.SplitTransition(Impl.Split, sign, Concrete.Base(Ref12.Merge(trans)), Concrete.Localize(Ref12.Merge(trans))))
  }

  ghost predicate {:opaque} LabelFacts<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, duration0: nat, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition)) {
    var st' := Ref12.CSpec(sign, delay, duration0).next(st, trans);

    var st00 := Monolith.SplitState(st.0).0;
    var st01 := Monolith.SplitState(st.0).1;
    var st00' := Monolith.SplitState(st'.0).0;
    var st01' := Monolith.SplitState(st'.0).1;

    && (trans.0.1.0 == ConcreteEphemeralPoll.InterpretAt(Monolith.Sign0(Monolith.Sign0(sign)), delay, st00, st00', Right.InvertT(trans.0.1.0)))
    && (trans.0.1.1 == ConcreteLatentPoll.RelabelFor(Monolith.Sign1(Monolith.Sign0(sign)), delay, st01, st01', ConcreteLatentPoll.Base(trans.0.1.1)))
    && (trans.0.0 == ConcreteCompoundPoll.RelabelFor(Monolith.Sign0(sign), delay, st.0, st'.0, ConcreteCompoundPoll.Base(trans.0.0)))
    && (trans.1 == ConcreteEphemeralPoll.InterpretAt(Monolith.Sign1(sign), delay, st.1, st'.1, Right.InvertT(trans.1)))
  }

  ghost predicate {:opaque} TransInvarAssumptions<Value(!new), Sig(!new,00), C(!new), A(!new)>(sign: Ref12.Signer, delay: nat, duration0: nat, ref: Refinement, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition)) {
    && NodeInvar2.Seq(CrossNodeInvar)(st)
    && NodeInvar2.Seq(CrossNodeInvar)(Ref12.CSpec(sign, delay, duration0).next(st, trans))
    && CrossInvar(st)
    && (ref.interp.trans == Pair.InterpretFn(LeftPkg.Interpret, RightPkg.Interpret))
    && Ref12.CSpec(sign, delay, duration0).invar(st, trans)
  }

  lemma EstablishConsistencyFacts<Value(!new), Sig(!new,00), C(!new), A(!new)>(sign: Ref12.Signer, delay: nat, duration0: nat, ref: Refinement, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition))
    requires TransInvarAssumptions(sign, delay, duration0, ref, st, trans)
    ensures NextConsistency00(sign, delay, duration0, st, trans)
    ensures NextConsistency01(sign, delay, duration0, st, trans)
  {
    reveal TransInvarAssumptions();
    NextConsistent00(sign, delay, duration0, st, trans);
    NextConsistent01(sign, delay, duration0, st, trans);
  }

  lemma EstablishCrossInvarNext<Value(!new), Sig(!new,00), C(!new), A(!new)>(sign: Ref12.Signer, delay: nat, duration0: nat, ref: Refinement, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition))
    requires TransInvarAssumptions(sign, delay, duration0, ref, st, trans)
    ensures CrossInvar(st)
    ensures CrossInvar(Ref12.CSpec(sign, delay, duration0).next(st, trans))
  {
    reveal TransInvarAssumptions();
    CrossInvarNext(sign, delay, duration0, st, trans);
  }

  lemma EstablishLabelFacts<Value(!new), Sig(!new,00), C(!new), A(!new)>(sign: Ref12.Signer, delay: nat, duration0: nat, ref: Refinement, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition))
    requires TransInvarAssumptions(sign, delay, duration0, ref, st, trans)
    requires NextConsistency00(sign, delay, duration0, st, trans)
    requires NextConsistency01(sign, delay, duration0, st, trans)
    ensures LabelFacts(sign, delay, duration0, st, trans)
  {
    EstablishLabelFacts0(sign, delay, duration0, ref, st, trans);
    EstablishLabelFacts1(sign, delay, duration0, ref, st, trans);
    assert LeftC.Composite(Monolith.Sign0(sign), delay, duration0).invar(st.0, trans.0) by {
      reveal TransInvarAssumptions();
    }
    EstablishLabelFacts00(sign, delay, duration0, st.0, trans.0);
    EstablishLabelFacts01(sign, delay, duration0, st.0, trans.0);
    reveal LabelFacts();
  }

  ghost predicate NextConsistency00Part<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, duration0: nat, st: LeftC.State, trans: LeftC.Transition2) {
    var st' := LeftC.Composite(Monolith.Sign0(sign), delay, duration0).next(st, trans);

    var sign0 := MonolithD.Sign0(sign);
    var sign00 := MonolithD.Sign0(sign0);
    var vtrans0 := LeftC.Relabel(sign0, delay, duration0)(st, LeftC.Base(trans.0));
    var strans0 := Monolith.SplitTransition(ImplLeft.Split, sign0, LeftC.Base(trans.0), LeftC.Localize(vtrans0));
    var st0' := ConcreteEphemeralPollBase.New(sign00, delay, duration0).next(Monolith.SplitState(st).0, strans0.0);

    st0'.nodes == Monolith.SplitState(st').0.nodes
  }

  ghost predicate NextConsistency01Part<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, duration0: nat, st: LeftC.State, trans: LeftC.Transition2) {
    var st' := LeftC.Composite(Monolith.Sign0(sign), delay, duration0).next(st, trans);

    var sign0 := MonolithD.Sign0(sign);
    var sign01 := MonolithD.Sign1(sign0);
    var vtrans0 := LeftC.Relabel(sign0, delay, duration0)(st, LeftC.Base(trans.0));
    var strans0 := Monolith.SplitTransition(ImplLeft.Split, sign0, LeftC.Base(trans.0), LeftC.Localize(vtrans0));
    var st1' := ConcreteLatentPollBase.New(sign01, delay, duration0).next(Monolith.SplitState(st).1, strans0.1);

    st1'.nodes == Monolith.SplitState(st').1.nodes
  }

  lemma EstablishLabelFacts00<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, duration0: nat, st: LeftC.State, trans: LeftC.Transition2)
    requires LeftC.Composite(Monolith.Sign0(sign), delay, duration0).invar(st, trans)
    requires NextConsistency00Part(sign, delay, duration0, st, trans)
    ensures
      var st' := LeftC.Composite(Monolith.Sign0(sign), delay, duration0).next(st, trans);
      var st00 := Monolith.SplitState(st).0;
      var st00' := Monolith.SplitState(st').0;
      && (trans.1.0 == ConcreteEphemeralPoll.InterpretAt(Monolith.Sign0(Monolith.Sign0(sign)), delay, st00, st00', Right.InvertT(trans.1.0)))
  {
  }

  lemma EstablishLabelFacts01<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, duration0: nat, st: LeftC.State, trans: LeftC.Transition2)
    requires LeftC.Composite(Monolith.Sign0(sign), delay, duration0).invar(st, trans)
    requires NextConsistency01Part(sign, delay, duration0, st, trans)
    ensures
      var st' := LeftC.Composite(Monolith.Sign0(sign), delay, duration0).next(st, trans);
      var st01 := Monolith.SplitState(st).1;
      var st01' := Monolith.SplitState(st').1;
      && (trans.1.1 == ConcreteLatentPoll.RelabelFor(Monolith.Sign1(Monolith.Sign0(sign)), delay, st01, st01', ConcreteLatentPoll.Base(trans.1.1)))
  {
    reveal ConcreteLatentPoll.AllCertsReceived();
  }

  lemma EstablishLabelFacts0<Value(!new), Sig(!new,00), C(!new), A(!new)>(sign: Ref12.Signer, delay: nat, duration0: nat, ref: Refinement, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition))
    requires TransInvarAssumptions(sign, delay, duration0, ref, st, trans)
    ensures
      var st' := Ref12.CSpec(sign, delay, duration0).next(st, trans);
      (trans.0.0 == ConcreteCompoundPoll.RelabelFor(Monolith.Sign0(sign), delay, st.0, st'.0, ConcreteCompoundPoll.Base(trans.0.0)))
  {
    reveal TransInvarAssumptions();
  }

  lemma EstablishLabelFacts1<Value(!new), Sig(!new,00), C(!new), A(!new)>(sign: Ref12.Signer, delay: nat, duration0: nat, ref: Refinement, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition))
    requires TransInvarAssumptions(sign, delay, duration0, ref, st, trans)
    ensures
      var st' := Ref12.CSpec(sign, delay, duration0).next(st, trans);
      (trans.1 == ConcreteEphemeralPoll.InterpretAt(Monolith.Sign1(sign), delay, st.1, st'.1, Right.InvertT(trans.1)))
  {
    reveal TransInvarAssumptions();
  }

  lemma EstablishTransitionLabeling<Value(!new), Sig(!new,00), C(!new), A(!new)>(sign: Ref12.Signer, delay: nat, duration0: nat, ref: Refinement, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition))
    requires TransInvarAssumptions(sign, delay, duration0, ref, st, trans)
    ensures TransitionLabeling(sign, trans)
  {
    reveal TransitionLabeling();
    reveal TransInvarAssumptions();
    reveal ConcreteLatentPoll.AllCertsReceived();
    assert TransitionLabeling(sign, trans);
  }

  lemma EstablishTransInvarFactsHelper<Value(!new), Sig(!new,00), C(!new), A(!new)>(sign: Ref12.Signer, delay: nat, duration0: nat, ref: Refinement, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition))
    requires TransInvarAssumptions(sign, delay, duration0, ref, st, trans)
    ensures NodeInvar2.Seq(CrossNodeInvar)(st)
    ensures NodeInvar2.Seq(CrossNodeInvar)(Ref12.CSpec(sign, delay, duration0).next(st, trans))
    ensures ref.interp.trans == Pair.InterpretFn(LeftPkg.Interpret, RightPkg.Interpret)
  {
    reveal TransInvarAssumptions();
  }

  ghost predicate TransInvarFacts<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, duration0: nat, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition)) {
    var st' := Ref12.CSpec(sign, delay, duration0).next(st, trans);

    && NodeInvar2.Seq(CrossNodeInvar)(st)
    && NodeInvar2.Seq(CrossNodeInvar)(st')
    && CrossInvar(st)
    && CrossInvar(st')
    && TransitionLabeling(sign, trans)
    && LabelFacts(sign, delay, duration0, st, trans)
    && NextConsistency00(sign, delay, duration0, st, trans)
    && NextConsistency01(sign, delay, duration0, st, trans)
  }

  lemma EstablishTransInvarFacts<Value(!new), Sig(!new,00), C(!new), A(!new)>(sign: Ref12.Signer, delay: nat, duration0: nat, ref: Refinement, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition))
    requires TransInvarAssumptions(sign, delay, duration0, ref, st, trans)
    ensures TransInvarFacts(sign, delay, duration0, st, trans)
  {
    EstablishConsistencyFacts(sign, delay, duration0, ref, st, trans);
    EstablishCrossInvarNext(sign, delay, duration0, ref, st, trans);
    EstablishTransitionLabeling(sign, delay, duration0, ref, st, trans);
    EstablishLabelFacts(sign, delay, duration0, ref, st, trans);
    EstablishTransInvarFactsHelper(sign, delay, duration0, ref, st, trans);
  }

  lemma TransInvarDeadlineFailedDecision<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, duration0: nat, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition))
    requires TransInvarFacts(sign, delay, duration0, st, trans)
    requires (trans.0.1.0.Call? && trans.0.1.0.arg.EarlyTimeout?) || trans.0.1.0.Timeout?
    requires (trans.1.Call? && trans.1.arg.EarlyTimeout?) || trans.1.Timeout?
    ensures trans.0.1.0.hasq ==> trans.1.deadline.None?
    ensures trans.1.hasq ==> trans.0.1.0.deadline.None?
  {
    var st' := Ref12.CSpec(sign, delay, duration0).next(st, trans);

    var lhonest' := Shared.MapSome(st'.1.nodes);
    var rhonest' := Shared.MapSome(Monolith.SplitState(st'.0).1.nodes);
    assert lhonest' == rhonest' by { reveal HonestInvar(); }

    var rhonest0' := Shared.MapSome(Monolith.SplitState(st'.0).0.nodes);
    var nvpart1' := ConcreteEphemeralPoll.MapTimedOut(st'.1.nodes);
    var nvpart00' := ConcreteEphemeralPoll.MapTimedOut(Monolith.SplitState(st'.0).0.nodes);

    reveal LabelFacts();
    if trans.0.1.0.hasq {
      assert trans.0.1.0.hasq == Quorum.Majority(Partition.Count(rhonest0'), Partition.Count(nvpart00')) by {
      }

      assert Quorum.Majority(Partition.Count(rhonest0'), Partition.Count(nvpart00'));

      Partition.Count1(nvpart00');
      var i: nat :| i < |nvpart00'| && nvpart00'[i];
      NodeComponent00(st', i);
      NodeComponent01(st', i);
      assert rhonest0' == lhonest' by { reveal HonestInvar(); }
      assert rhonest0'[i] == lhonest'[i];

      assert Monolith.SplitState(st'.0).0.nodes[i].Some? by {
        reveal ConcreteEphemeralPoll.MapTimedOut();
      }
      assert Monolith.SplitState(st'.0).0.nodes[i].v.phase.Late? by {
        reveal ConcreteEphemeralPoll.MapTimedOut();
      }
      assert Monolith.SplitState(st'.0).0.nodes[i].v == st'.0.nodes[i].v.0;
      assert PhaseEqAt(st', i) by {
        reveal PhaseEq();
      }
      assert st'.0.nodes[i].v.0.phase == st'.1.nodes[i].v.phase;
      assert !ConcreteEphemeralPoll.Unblocked(st'.1.nodes) by {
        reveal ConcreteEphemeralPoll.NoNodesLate();
      }

      assert ConcreteEphemeralPoll.UnblockedDeadline(st'.1).None?;
      assert trans.1.deadline.None? by {
      }
    }

    if trans.1.hasq {
      assert Quorum.Majority(Partition.Count(lhonest'), Partition.Count(nvpart1')) by {
      }

      Partition.Count1(nvpart1');
      var i: nat :| i < |nvpart1'| && nvpart1'[i];
      NodeComponent00(st', i);
      NodeComponent01(st', i);
      assert rhonest0' == lhonest' by { reveal HonestInvar(); }
      assert rhonest0'[i] == lhonest'[i];

      assert st'.1.nodes[i].Some? by {
        reveal ConcreteEphemeralPoll.MapTimedOut();
      }
      assert st'.1.nodes[i].v.phase.Late? by {
        reveal ConcreteEphemeralPoll.MapTimedOut();
      }
      assert PhaseEqAt(st', i) by {
        reveal PhaseEq();
      }
      assert st'.0.nodes[i].v.0.phase == st'.1.nodes[i].v.phase;
      assert !ConcreteEphemeralPoll.Unblocked(Monolith.SplitState(st'.0).0.nodes) by {
        reveal ConcreteEphemeralPoll.NoNodesLate();
      }
      assert trans.0.1.0.deadline.None? by {
      }
    }
  }

  lemma TransInvarClaimFixed<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, duration0: nat, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition))
    requires TransInvarFacts(sign, delay, duration0, st, trans)
    requires trans.1.Call? && trans.1.arg.Claim?
    requires trans.0.1.1.Call? && trans.0.1.1.arg.Claim?
    ensures trans.1.hasq == trans.0.1.1.fixed
  {
    var st' := Ref12.CSpec(sign, delay, duration0).next(st, trans);
    NodeComponent00(st, trans.1.dest);
    NodeComponent01(st, trans.1.dest);
    NodeComponent00(st', trans.1.dest);
    NodeComponent01(st', trans.1.dest);

    var lhonest' := Shared.MapSome(st'.1.nodes);
    var rhonest' := Shared.MapSome(Monolith.SplitState(st'.0).1.nodes);
    assert lhonest' == rhonest' by { reveal HonestInvar(); }
    assert trans.1.dest < |lhonest'| by {
      reveal LabelFacts();
      reveal TransitionLabeling();
    }
    assert lhonest'[trans.1.dest] == rhonest'[trans.1.dest];

    var eqpart' := ConcreteEphemeralPoll.MapEqVal(st'.1.nodes, trans.1.arg.val);
    var fixed' := ConcreteLatentPoll.MapFixed(trans.0.1.1.arg.val, Monolith.SplitState(st'.0).1.nodes);

    var lnewset := Net.Honest(st.1, trans.1.dest) && st.1.nodes[trans.1.dest].v.claim.None? && !st.1.nodes[trans.1.dest].v.phase.Late?;
    assert trans.1.hasq == (lnewset && Quorum.Majority(Partition.Count(lhonest'), Partition.Count(eqpart'))) by {
      reveal LabelFacts();
    }

    var rnewset := Net.Honest(st.0, trans.1.dest) && st.0.nodes[trans.1.dest].v.1.claim.AuthNull? && !st.0.nodes[trans.1.dest].v.1.phase.Late?;
    assert trans.0.1.1.fixed == (rnewset && Quorum.Majority(Partition.Count(rhonest'), Partition.Count(fixed'))) by {
      reveal LabelFacts();
      reveal TransitionLabeling();
    }

    assert ClaimEqAt(st, trans.1.dest) by {
      reveal ClaimEq();
    }
    assert PhaseEqAt(st, trans.1.dest) by {
      reveal PhaseEq();
    }

    assert lnewset == rnewset;
    assert trans.1.arg.val == trans.0.1.1.arg.val by {
      reveal TransitionLabeling();
    }
    assert eqpart' == fixed' by {
      reveal ConcreteEphemeralPoll.MapEqVal();
      reveal ConcreteLatentPoll.MapFixed();
      forall i: nat | i < |eqpart'|
        ensures eqpart'[i] == fixed'[i]
      {
        assert lhonest'[i] == rhonest'[i];
        NodeComponent00(st', i);
        NodeComponent01(st', i);
        assert ClaimEqAt(st', i) by {
          reveal ClaimEq();
        }
        assert PhaseEqAt(st', i) by {
          reveal PhaseEq();
        }
      }
    }
  }

  lemma TransInvarDecisionMatches<Value(!new), Sig(!new,00), C(!new), A(!new)>(sign: Ref12.Signer, delay: nat, duration0: nat, ref: Refinement, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition))
    requires ref.interp.trans == Pair.InterpretFn(LeftPkg.Interpret, RightPkg.Interpret)
    requires TransInvarFacts(sign, delay, duration0, st, trans)
    ensures var atrans := ref.interp.trans(trans); (atrans.1.Decide? && (atrans.1.decision.Unanimous? || atrans.1.decision.Provisional?)) ==> atrans.0.0.Done? && (atrans.0.0.val == atrans.1.decision.v)
  {
    reveal LabelFacts();
    reveal TransitionLabeling();

    var atrans := ref.interp.trans(trans);
    if atrans.1.Decide? && (atrans.1.decision.Unanimous? || atrans.1.decision.Provisional?) {
      assert trans.1.arg.Claim?;
      assert trans.1.hasq;

      var st' := Ref12.CSpec(sign, delay, duration0).next(st, trans);
      var honest := Shared.MapSome(st'.1.nodes);
      var eqpart := ConcreteEphemeralPoll.MapEqVal(st'.1.nodes, trans.1.arg.val);
      var hasq := Quorum.Majority(Partition.Count(honest), Partition.Count(eqpart));
      assert trans.1.hasq == hasq;
      assert hasq;

      assert trans.1.arg.val == atrans.1.decision.v;

      assert trans.0.1.0.Message?;
      assert trans.0.1.0.msg.val == trans.1.arg.val;

      var sign0 := MonolithD.Sign0(sign);
      var priv := ImplLeft.NodeInfo(st.0.nodes[trans.1.dest].v, API.Message(src := trans.0.1.0.src, msg := trans.0.0.msg, sig := sign0(trans.0.1.0.src, trans.0.0.msg, trans.0.0.presig)));
      assert priv.Some? && priv.v.I0? && priv.v.0.Receive? && priv.v.0.proof.Some?;

      NodeComponent00(st, trans.1.dest);
      NodeComponent00(st', trans.1.dest);

      assert trans.0.1.0.meta.Some?;

      assert trans.0.1.0.meta.v == priv.v.0;

      assert trans.0.1.0.meta.v.Receive?;
      assert trans.0.1.0.meta.v.proof.Some?;

      assert atrans.0.0.Done?;
    }
  }

  lemma TransInvarDeadlines<Value(!new), Sig(!new,00), C(!new), A(!new)>(sign: Ref12.Signer, delay: nat, duration0: nat, ref: Refinement, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition))
    requires ref.interp.trans == Pair.InterpretFn(LeftPkg.Interpret, RightPkg.Interpret)
    requires TransInvarFacts(sign, delay, duration0, st, trans)
    ensures var atrans := ref.interp.trans(trans); (RightA.DeadlinesMatch(atrans.1) == RightA.DeadlinesMatch(atrans.0.0))
    ensures var atrans := ref.interp.trans(trans); (!RightA.DeadlinesMatch(atrans.1) ==> (RightA.ExtractDeadline(atrans.1) == RightA.ExtractDeadline(atrans.0.0)))
    ensures var atrans := ref.interp.trans(trans); atrans.1.Decide? && atrans.1.decision.Unanimous? ==> Abstract.TransInvar(ref.interp.trans(trans))
    ensures var atrans := ref.interp.trans(trans); ((atrans.1.Decide? && (atrans.1.decision.Provisional? || atrans.1.decision.Unanimous?)) == (atrans.0.1.Fix? && atrans.0.1.fixed))
  {
    assert CrossInvar(st) by {
    }

    assert NodeInvar2.Seq(CrossNodeInvar)(st) by {
    }

    var st' := Ref12.CSpec(sign, delay, duration0).next(st, trans);

    assert CrossInvar(st') by {
    }

    assert NodeInvar2.Seq(CrossNodeInvar)(st') by {
    }

    var atrans := ref.interp.trans(trans);

    var lhonest' := Shared.MapSome(st'.1.nodes);
    var rhonest' := Shared.MapSome(Monolith.SplitState(st'.0).1.nodes);
    assert lhonest' == rhonest' by { reveal HonestInvar(); }

    UnblockedMatches(st);
    UnblockedMatches(st');

    WaitingNodeClocksMatch(st);
    WaitingNodeClocksMatch(st');

    assert NextConsistency00(sign, delay, duration0, st, trans) by {
    }
    assert NextConsistency01(sign, delay, duration0, st, trans) by {
    }

    assert LabelFacts(sign, delay, duration0, st, trans) by {
    }

    assert ref.interp.trans == Pair.InterpretFn(LeftPkg.Interpret, RightPkg.Interpret) by {
    }

    reveal TransitionLabeling();

    if atrans.1.Timeout? || atrans.0.0.Timeout? {
      assert (trans.1.Call? && trans.1.arg.EarlyTimeout?) || trans.1.Timeout?;
      assert (trans.0.1.0.Call? && trans.0.1.0.arg.EarlyTimeout?) || trans.0.1.0.Timeout? by {
        reveal LabelFacts();
      }
      TransInvarDeadlineFailedDecision(sign, delay, duration0, st, trans);
    }

    if trans.1.Call? && trans.1.arg.Claim? && trans.0.1.1.Call? && trans.0.1.1.arg.Claim? {
      TransInvarClaimFixed(sign, delay, duration0, st, trans);
    }

    assert ((atrans.1.Decide? && (atrans.1.decision.Provisional? || atrans.1.decision.Unanimous?)) == (atrans.0.1.Fix? && atrans.0.1.fixed));

    TransInvarDecisionMatches(sign, delay, duration0, ref, st, trans);

    reveal LabelFacts();
  }

  lemma TransInvarNullOkFailed<Value(!new), Sig(!new,00), C(!new), A(!new)>(sign: Ref12.Signer, delay: nat, duration0: nat, ref: Refinement, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition))
    requires NodeInvar2.Seq(CrossNodeInvar)(st)
    requires NodeInvar2.Seq(CrossNodeInvar)(Ref12.CSpec(sign, delay, duration0).next(st, trans))
    requires CrossInvar(st)
    requires ref.interp.trans == Pair.InterpretFn(LeftPkg.Interpret, RightPkg.Interpret)
    requires TransInvarAssumptions(sign, delay, duration0, ref, st, trans)
    requires ref.interp.trans(trans).0.1.Set? && ref.interp.trans(trans).0.1.nullok
    ensures ref.interp.trans(trans).1.Decide? && ref.interp.trans(trans).1.decision.Failed?
  {
    EstablishTransInvarFacts(sign, delay, duration0, ref, st, trans);

    var st' := Ref12.CSpec(sign, delay, duration0).next(st, trans);

    var atrans := ref.interp.trans(trans);

    assert HonestInvar(st');
    assert FixedEq(st');
    assert PhaseEq(st');
    assert ClaimEq(st');

    var lhonest' := Shared.MapSome(st'.1.nodes);
    var rhonest' := Shared.MapSome(Monolith.SplitState(st'.0).1.nodes);
    assert lhonest' == rhonest' by { reveal HonestInvar(); }
    assert trans.1.Timeout? by {
      reveal TransitionLabeling();
      reveal LabelFacts();
    }
    assert trans.1.dest < |lhonest'| by {
      reveal TransitionLabeling();
      reveal LabelFacts();
    }
    assert lhonest'[trans.1.dest] == rhonest'[trans.1.dest];

    var nvotes' := ConcreteLatentPoll.MapNullVote(Monolith.SplitState(st'.0).1.nodes);
    assert Quorum.Majority(Partition.Count(rhonest'), Partition.Count(nvotes')) by {
      reveal LabelFacts();
    }

    var nvpart' := ConcreteEphemeralPoll.MapTimedOut(st'.1.nodes);
    assert nvpart' == nvotes' by {
      forall i: nat | i < |nvpart'|
        ensures nvpart'[i] == nvotes'[i]
      {
        assert lhonest'[i] == rhonest'[i];
        NodeComponent00(st', i);
        NodeComponent01(st', i);

        assert PhaseEqAt(st', i) by { reveal PhaseEq(); }
        assert ClaimEqAt(st', i) by { reveal ClaimEq(); }
        reveal ConcreteLatentPoll.MapNullVote();
        reveal ConcreteEphemeralPoll.MapTimedOut();
      }
    }
    assert Quorum.Majority(Partition.Count(lhonest'), Partition.Count(nvpart'));

    NodeComponent00(st, trans.1.dest);
    NodeComponent01(st, trans.1.dest);
    assert PhaseEqAt(st, trans.1.dest) by { reveal PhaseEq(); }
    assert ClaimEqAt(st, trans.1.dest) by { reveal ClaimEq(); }

    assert trans.1.Timeout?;
    assert trans.1.hasq by {
      reveal TransitionLabeling();
      reveal LabelFacts();
    }
    assert atrans.1.Decide? && atrans.1.decision.Failed?;
  }

  lemma TransInvarDecisionFixed<Value(!new), Sig(!new,00), C(!new), A(!new)>(sign: Ref12.Signer, delay: nat, duration0: nat, ref: Refinement, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition))
    requires NodeInvar2.Seq(CrossNodeInvar)(st)
    requires NodeInvar2.Seq(CrossNodeInvar)(Ref12.CSpec(sign, delay, duration0).next(st, trans))
    requires CrossInvar(st)
    requires ref.interp.trans == Pair.InterpretFn(LeftPkg.Interpret, RightPkg.Interpret)
    requires TransInvarAssumptions(sign, delay, duration0, ref, st, trans)
    ensures (ref.interp.trans(trans).1.Decide? && (ref.interp.trans(trans).1.decision.Provisional? || ref.interp.trans(trans).1.decision.Unanimous?)) == (ref.interp.trans(trans).0.1.Fix? && ref.interp.trans(trans).0.1.fixed)
  {
    EstablishTransInvarFacts(sign, delay, duration0, ref, st, trans);

    var st' := Ref12.CSpec(sign, delay, duration0).next(st, trans);
    var atrans := ref.interp.trans(trans);

    var lhs := atrans.1.Decide? && (atrans.1.decision.Provisional? || atrans.1.decision.Unanimous?);
    var rhs := atrans.0.1.Fix? && atrans.0.1.fixed;
    if lhs || rhs {
      assert trans.0.1.1.Call? && trans.0.1.1.arg.Claim? by {
        reveal TransitionLabeling();
      }

      assert trans.1.Call? && trans.1.arg.Claim? by {
        reveal TransitionLabeling();
      }

      var lhonest' := Shared.MapSome(st'.1.nodes);
      var eqpart' := ConcreteEphemeralPoll.MapEqVal(st'.1.nodes, trans.1.arg.val);

      var rhonest' := Shared.MapSome(Monolith.SplitState(st'.0).1.nodes);
      var fixedv' := ConcreteLatentPoll.MapFixed(trans.0.1.1.arg.val, Monolith.SplitState(st'.0).1.nodes);
      var fixed' := Quorum.Majority(Partition.Count(rhonest'), Partition.Count(fixedv'));

      assert lhonest' == rhonest' by { reveal HonestInvar(); }
      assert trans.1.dest < |lhonest'| by {
        reveal TransitionLabeling();
        reveal LabelFacts();
      }
      assert lhonest'[trans.1.dest] by {
        reveal TransitionLabeling();
        reveal LabelFacts();
      }
      assert rhonest'[trans.1.dest];
      assert Net.Honest(Monolith.SplitState(st.0).1, trans.0.1.1.dest) by {
        reveal TransitionLabeling();
        reveal LabelFacts();
      }

      assert trans.0.1.1.arg.val == trans.1.arg.val by {
        reveal TransitionLabeling();
      }

      assert FixedEqVal(st', trans.1.arg.val) by { reveal FixedEq(); }
      assert eqpart' == fixedv';

      NodeComponent00(st, trans.1.dest);
      NodeComponent01(st, trans.1.dest);
      assert PhaseEqAt(st, trans.1.dest) by { reveal PhaseEq(); }
      assert ClaimEqAt(st, trans.1.dest) by { reveal ClaimEq(); }

      assert lhs by {
        reveal TransitionLabeling();
        reveal LabelFacts();
      }        
      assert rhs by {
        reveal TransitionLabeling();
        reveal LabelFacts();
      }
    }
  }

  lemma UnblockedMatches<Value(!new), Sig(!new,00)>(st: (LeftC.State, RightC.State))
    requires NodeInvar2.Seq(CrossNodeInvar)(st)
    requires CrossInvar(st)
    ensures ConcreteEphemeralPoll.Unblocked(Monolith.SplitState(st.0).0.nodes) == ConcreteEphemeralPoll.Unblocked(st.1.nodes)
  {
    var lhonest := Shared.MapSome(st.1.nodes);
    var rhonest0 := Shared.MapSome(Monolith.SplitState(st.0).0.nodes);
    assert lhonest == rhonest0 by { reveal HonestInvar(); }

    reveal ConcreteEphemeralPoll.NoNodesLate();
    if ConcreteEphemeralPoll.Unblocked(Monolith.SplitState(st.0).0.nodes) {
      forall i: nat | i < |st.1.nodes| && st.1.nodes[i].Some?
        ensures !st.1.nodes[i].v.phase.Late?
      {
        NodeComponent00(st, i);
        NodeComponent01(st, i);
        assert lhonest[i] == rhonest0[i];
        assert !Monolith.SplitState(st.0).0.nodes[i].v.phase.Late?;
        assert PhaseEqAt(st, i) by {
          reveal PhaseEq();
        }
      }
      assert ConcreteEphemeralPoll.Unblocked(st.1.nodes);
    }
    if ConcreteEphemeralPoll.Unblocked(st.1.nodes) {
      var nodes00 := Monolith.SplitState(st.0).0.nodes;
      forall i: nat | i < |nodes00| && nodes00[i].Some?
        ensures !nodes00[i].v.phase.Late?
      {
        NodeComponent00(st, i);
        NodeComponent01(st, i);
        assert lhonest[i] == rhonest0[i];
        assert !st.1.nodes[i].v.phase.Late?;
        assert PhaseEqAt(st, i) by {
          reveal PhaseEq();
        }        
      }
    }
  }

  lemma WaitingNodeClocksMatch<Value(!new), Sig(!new,00)>(st: (LeftC.State, RightC.State))
    requires NodeInvar2.Seq(CrossNodeInvar)(st)
    requires CrossInvar(st)
    ensures ConcreteEphemeralPoll.WaitingNodeClocks(Monolith.SplitState(st.0).0.nodes) == ConcreteEphemeralPoll.WaitingNodeClocks(st.1.nodes)
  {
    var lhonest := Shared.MapSome(st.1.nodes);
    var rhonest0 := Shared.MapSome(Monolith.SplitState(st.0).0.nodes);
    assert lhonest == rhonest0 by { reveal HonestInvar(); }

    reveal ConcreteEphemeralPoll.WaitingNodeClocks();
    var nodes00 := Monolith.SplitState(st.0).0.nodes;
    var clocks00 := ConcreteEphemeralPoll.WaitingNodeClocks(nodes00);
    var clocks1 := ConcreteEphemeralPoll.WaitingNodeClocks(st.1.nodes);
    forall clock | clock in clocks00
      ensures clock in clocks1
    {
      var i: nat :| i < |nodes00| && nodes00[i].Some? && !nodes00[i].v.phase.Late? && nodes00[i].v.phase.clock == clock;
      NodeComponent00(st, i);
      NodeComponent01(st, i);
      assert lhonest[i] == rhonest0[i];
      assert PhaseEqAt(st, i) by {
        reveal PhaseEq();
      }
    }

    forall clock | clock in clocks1
      ensures clock in clocks00
    {
      var i: nat :| i < |st.1.nodes| && st.1.nodes[i].Some? && !st.1.nodes[i].v.phase.Late? && st.1.nodes[i].v.phase.clock == clock;
      NodeComponent00(st, i);
      NodeComponent01(st, i);
      assert lhonest[i] == rhonest0[i];
      assert PhaseEqAt(st, i) by {
        reveal PhaseEq();
      }
    }
  }

  lemma DoneValCheckProof<Value(!new), Sig(!new,00)>(node: ByzantineEphemeralVotingRoundImplementation.Node, val: Value)
    requires ConcreteEphemeralPoll.DoneVal(node, val)
    ensures Shared.CheckProof(Shared.MakeProof(node.votes, val))
  {
    var matches := ConcreteEphemeralPoll.VoteMatches(node.votes, val);
    var proof := Shared.MakeProof(node.votes, val);
    var part := Shared.ProofPartition(proof);
    reveal Shared.MakeProof();
    reveal Shared.ProofPartition();
    reveal ConcreteEphemeralPoll.VoteMatches();
    assert matches == part;
  }

  lemma CheckProofExclusive<Value(!new), Sig(!new,00)>(votes: seq<Option.T<Shared.Vote>>, val: Value, val': Value)
    requires val != val'
    requires Shared.CheckProof(Shared.MakeProof(votes, val))
    ensures !Shared.CheckProof(Shared.MakeProof(votes, val'))
  {
    var proof := Shared.MakeProof(votes, val);
    var proof' := Shared.MakeProof(votes, val');
    var part := Shared.ProofPartition(proof);
    var part' := Shared.ProofPartition(proof');
    reveal Shared.MakeProof();
    reveal Shared.ProofPartition();

    Partition.SubAllN(part);
    Partition.SubAllN(part');

    var npart := Partition.Compl(part, Partition.AllN(|part|));
    Partition.Negate(part, Partition.AllN(|part|));

    assert Partition.Sub(part', npart) by {
      reveal Partition.SubOver();
      reveal Shared.MakeProof();
      reveal Shared.ProofPartition();
      reveal Partition.Compl();
    }
    Partition.LessEq(part', npart);
  }

  lemma TransInvarAllBlocked<Value(!new), Sig(!new,00), C(!new), A(!new)>(sign: Ref12.Signer, delay: nat, duration0: nat, ref: Refinement, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition))
    requires NodeInvar2.Seq(CrossNodeInvar)(st)
    requires NodeInvar2.Seq(CrossNodeInvar)(Ref12.CSpec(sign, delay, duration0).next(st, trans))
    requires CrossInvar(st)
    requires TransInvarAssumptions(sign, delay, duration0, ref, st, trans)
    requires trans.0.1.0.Message? && trans.0.1.0.allq
    requires RightPkg.Interpret(trans.1).Noop? || (trans.1.Call? && trans.1.arg.Claim? && !trans.1.allq && trans.1.hasq)
    ensures !ConcreteEphemeralPoll.Unblocked(Ref12.CSpec(sign, delay, duration0).next(st, trans).1.nodes)
  {
    EstablishTransInvarFacts(sign, delay, duration0, ref, st, trans);
    reveal TransitionLabeling();
    reveal LabelFacts();

    var st' := Ref12.CSpec(sign, delay, duration0).next(st, trans);

    var lhonest' := Shared.MapSome(st'.1.nodes);
    var rhonest' := Shared.MapSome(Monolith.SplitState(st'.0).0.nodes);
    assert lhonest' == rhonest' by { reveal HonestInvar(); }

    if !RightPkg.Interpret(trans.1).Noop? {
      assert trans.1.hasq;
      assert !trans.1.allq;
      assert !ConcreteEphemeralPoll.AllNodesSentVal(st'.1.nodes, trans.1.arg.val);
      reveal ConcreteEphemeralPoll.AllNodesSentVal();
      var i: nat :| i < |st'.1.nodes| && st'.1.nodes[i].Some? && st'.1.nodes[i].v.claim != Option.Some(trans.1.arg.val);

      NodeComponent00(st', i);

      assert lhonest'[i] == rhonest'[i];

      assert DoneValSomeLateAt((st'.0.nodes[i].v, st'.1.nodes[i].v), trans.1.arg.val) by {
        assert CrossNodeInvar((st'.0.nodes[i].v, st'.1.nodes[i].v)) by {
          reveal NodeInvar2.SeqAt();
        }
        reveal DoneValSomeLate();
        assert trans.1.arg.val == trans.0.1.0.msg.val;
        assert lhonest' == ConcreteEphemeralPoll.MapDoneVal(Monolith.SplitState(st'.0).0.nodes, trans.1.arg.val);
        assert lhonest'[i];
        assert ConcreteEphemeralPoll.MapDoneVal(Monolith.SplitState(st'.0).0.nodes, trans.1.arg.val)[i];
        assert ConcreteEphemeralPoll.DoneVal(st'.0.nodes[i].v.0, trans.1.arg.val) by {
          reveal ConcreteEphemeralPoll.MapDoneVal();
        }
      }

      assert st'.1.nodes[i].v.phase.Late?;
      reveal ConcreteEphemeralPoll.NoNodesLate();
    } else {
      NodeComponent00(st, trans.1.dest);
      NodeComponent00(st', trans.1.dest);

      assert Monolith.SplitState(st.0).0.nodes[trans.1.dest].v == st.0.nodes[trans.1.dest].v.0;
      assert Monolith.SplitState(st'.0).0.nodes[trans.1.dest].v == st'.0.nodes[trans.1.dest].v.0;

      assert lhonest'[trans.1.dest] == rhonest'[trans.1.dest];

      if ConcreteEphemeralPoll.Unblocked(st'.1.nodes) {
        assert ConcreteEphemeralPoll.Unblocked(st.1.nodes) by {
          reveal ConcreteEphemeralPoll.NoNodesLate();
          forall i: nat | i < |st.1.nodes| && st.1.nodes[i].Some?
            ensures !st.1.nodes[i].v.phase.Late?
          {
            assert !st'.1.nodes[i].v.phase.Late?;
          }
        }
      }

      if st.1.nodes[trans.1.dest].v.claim.Some? {
        assert CrossNodeInvar((st.0.nodes[trans.1.dest].v, st.1.nodes[trans.1.dest].v)) by {
          reveal NodeInvar2.SeqAt();
        }
        assert ConcreteEphemeralPoll.DoneVal(st.0.nodes[trans.1.dest].v.0, st.1.nodes[trans.1.dest].v.claim.v);

        DoneValCheckProof(st.0.nodes[trans.1.dest].v.0, st.1.nodes[trans.1.dest].v.claim.v);
        var proof := Shared.MakeProof(st.0.nodes[trans.1.dest].v.0.votes, st.1.nodes[trans.1.dest].v.claim.v);
        var proof' := Shared.MakeProof(st'.0.nodes[trans.1.dest].v.0.votes, st.1.nodes[trans.1.dest].v.claim.v);
        
        var part := Shared.ProofPartition(proof);
        var part' := Shared.ProofPartition(proof');

        assert Partition.Sub(part, part') by {
          reveal Partition.SubOver();
          reveal Shared.ProofPartition();
          reveal Shared.MakeProof();
        }
        Partition.LessEq(part, part');

        assert Shared.CheckProof(Shared.MakeProof(st.0.nodes[trans.1.dest].v.0.votes, st.1.nodes[trans.1.dest].v.claim.v));
        assert Shared.CheckProof(Shared.MakeProof(st'.0.nodes[trans.1.dest].v.0.votes, st.1.nodes[trans.1.dest].v.claim.v));

        assert trans.0.1.0.meta.Some?;
        assert trans.0.1.0.meta.v.Receive?;
        if st.1.nodes[trans.1.dest].v.claim.v == trans.1.arg.val {
          assert trans.0.1.0.meta.v.proof.None?;
        } else {
          CheckProofExclusive(st.0.nodes[trans.1.dest].v.0.votes, st.1.nodes[trans.1.dest].v.claim.v, trans.0.1.0.msg.val);
          CheckProofExclusive(st'.0.nodes[trans.1.dest].v.0.votes, st.1.nodes[trans.1.dest].v.claim.v, trans.0.1.0.msg.val);

          assert trans.0.1.0.meta.v.proof.None? by {
            reveal TransInvarAssumptions();
          }
        }
        assert false;
      }
      assert st.1.nodes[trans.1.dest].v.claim.None?;

      if ConcreteEphemeralPoll.Unblocked(st'.1.nodes) {
        assert ConcreteEphemeralPoll.Unblocked(st.1.nodes) by {
          reveal ConcreteEphemeralPoll.NoNodesLate();
          forall i: nat | i < |st.1.nodes| && st.1.nodes[i].Some?
            ensures !st.1.nodes[i].v.phase.Late?
          {
            assert !st'.1.nodes[i].v.phase.Late?;
          }
        }

        var lhonest := Shared.MapSome(st.1.nodes);
        assert lhonest == lhonest';
        assert lhonest[trans.1.dest] == lhonest'[trans.1.dest];
        assert lhonest[trans.1.dest];

        assert !st.1.nodes[trans.1.dest].v.phase.Late? by {
          reveal ConcreteEphemeralPoll.NoNodesLate();
        }
        assert Net.Honest(st.1, trans.1.dest);

        assert rhonest' == ConcreteEphemeralPoll.MapDoneVal(Monolith.SplitState(st'.0).0.nodes, trans.1.arg.val);

        var eqpart := ConcreteEphemeralPoll.MapEqVal(st'.1.nodes, trans.1.arg.val);
        assert lhonest' == eqpart by {
          reveal ConcreteEphemeralPoll.MapEqVal();
          forall i: nat | i < |lhonest'|
            ensures lhonest'[i] == eqpart[i]
          {
            NodeComponent00(st, i);
            NodeComponent00(st', i);
            assert rhonest'[i] == lhonest'[i];
            if lhonest'[i] {
              assert ConcreteEphemeralPoll.MapDoneVal(Monolith.SplitState(st'.0).0.nodes, trans.1.arg.val)[i];
              assert ConcreteEphemeralPoll.DoneVal(Monolith.SplitState(st'.0).0.nodes[i].v, trans.1.arg.val) by {
                reveal ConcreteEphemeralPoll.MapDoneVal();
              }
              assert CrossNodeInvar((st'.0.nodes[i].v, st'.1.nodes[i].v)) by {
                reveal NodeInvar2.SeqAt();
              }
              assert DoneValSomeLateAt((st'.0.nodes[i].v, st'.1.nodes[i].v), trans.1.arg.val) by {
                reveal DoneValSomeLate();
              }
              reveal ConcreteEphemeralPoll.NoNodesLate();
              if i == trans.1.dest {
                assert eqpart[i];
              } else {
                assert eqpart[i];
              }
            }
          }
        }
        Partition.Count1(lhonest');
        assert Quorum.Majority(Partition.Count(lhonest'), Partition.Count(eqpart));
        assert ConcreteEphemeralPoll.AllNodesSentVal(st'.1.nodes, trans.1.arg.val);

        assert trans.1.Call? && trans.1.arg.Claim? && trans.1.hasq && trans.1.allq;
        assert false;
      }
    }
  }

  lemma TransInvarTimeoutNullOk<Value(!new), Sig(!new,00), C(!new), A(!new)>(sign: Ref12.Signer, delay: nat, duration0: nat, ref: Refinement, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition))
    requires NodeInvar2.Seq(CrossNodeInvar)(st)
    requires NodeInvar2.Seq(CrossNodeInvar)(Ref12.CSpec(sign, delay, duration0).next(st, trans))
    requires CrossInvar(st)
    requires TransInvarAssumptions(sign, delay, duration0, ref, st, trans)
    requires (trans.1.Call? && trans.1.arg.EarlyTimeout?) || trans.1.Timeout?
    requires trans.0.1.1.Message? || trans.0.1.1.Timeout?
    ensures trans.1.hasq == trans.0.1.1.nullok
  {
    EstablishTransInvarFacts(sign, delay, duration0, ref, st, trans);
    reveal TransitionLabeling();
    reveal LabelFacts();

    var st' := Ref12.CSpec(sign, delay, duration0).next(st, trans);

    NodeComponent00(st, trans.1.dest);
    NodeComponent01(st, trans.1.dest);
    NodeComponent00(st', trans.1.dest);
    NodeComponent01(st', trans.1.dest);

    var lhonest' := Shared.MapSome(st'.1.nodes);
    var rhonest' := Shared.MapSome(Monolith.SplitState(st'.0).1.nodes);
    assert lhonest' == rhonest' by { reveal HonestInvar(); }
    if trans.1.dest < |lhonest'| {
      assert lhonest'[trans.1.dest] == rhonest'[trans.1.dest];
    }

    var nvpart' := ConcreteEphemeralPoll.MapTimedOut(st'.1.nodes);
    var nvotes' := ConcreteLatentPoll.MapNullVote(Monolith.SplitState(st'.0).1.nodes);
    assert nvotes' == nvpart' by {
      reveal ConcreteEphemeralPoll.MapTimedOut();
      reveal ConcreteLatentPoll.MapNullVote();
      
      forall i: nat | i < |nvpart'|
        ensures nvpart'[i] == nvotes'[i]
      {
        assert lhonest'[i] == rhonest'[i];
        NodeComponent00(st', i);
        NodeComponent01(st', i);
        assert ClaimEqAt(st', i) by {
          reveal ClaimEq();
        }
        assert PhaseEqAt(st', i) by {
          reveal PhaseEq();
        }
      }
    }

    if trans.0.1.1.Message? {
      var lnewset := Net.Honest(st.1, trans.1.dest) && !st.1.nodes[trans.1.dest].v.phase.Late?;
      var rnewset := Net.Honest(st.0, trans.1.dest) && trans.0.1.1.meta.Some? && trans.0.1.1.meta.v.Receive? && trans.0.1.1.meta.v.timeout;
      assert trans.0.1.1.nullok == (rnewset && Quorum.Majority(Partition.Count(rhonest'), Partition.Count(nvotes')));

      assert ClaimEqAt(st, trans.1.dest) by {
        reveal ClaimEq();
      }
      assert PhaseEqAt(st, trans.1.dest) by {
        reveal PhaseEq();
      }
      assert ClaimEqAt(st', trans.1.dest) by {
        reveal ClaimEq();
      }
      assert PhaseEqAt(st', trans.1.dest) by {
        reveal PhaseEq();
      }
      assert lnewset ==> rnewset;
      assert rnewset ==> lnewset;
      assert lnewset == rnewset;
    } else {
      var openq' := ConcreteLatentPoll.InterpretOpen(Monolith.SplitState(st'.0).1.nodes);
      var timeouts' := ConcreteLatentPoll.MapTimedOut(Monolith.SplitState(st'.0).1.nodes);
      var lnewset := Net.Honest(st.1, trans.1.dest) && st.1.nodes[trans.1.dest].v.claim.None? && !st.1.nodes[trans.1.dest].v.phase.Late?;
      var rnewset := Net.Honest(st.0, trans.1.dest) && st.0.nodes[trans.1.dest].v.1.claim.AuthNull? && !st.0.nodes[trans.1.dest].v.1.phase.Late?;
      assert Partition.Sub(nvotes', timeouts') by {
        reveal Partition.SubOver();
        reveal ConcreteLatentPoll.MapTimedOut();
        reveal ConcreteLatentPoll.MapNullVote();
      }
      Partition.LessEq(nvotes', timeouts');
      assert Quorum.Majority(Partition.Count(rhonest'), Partition.Count(nvotes')) ==> openq';
      assert ClaimEqAt(st, trans.1.dest) by {
        reveal ClaimEq();
      }
      assert PhaseEqAt(st, trans.1.dest) by {
        reveal PhaseEq();
      }
      assert trans.0.1.1.nullok == (rnewset && Quorum.Majority(Partition.Count(rhonest'), Partition.Count(nvotes')));

      assert lnewset == rnewset;
    }
  }

  predicate TransInvarHelperCondition<Value(!new), Sig(!new,00), C(!new), A(!new)>(sign: Ref12.Signer, delay: nat, duration0: nat, ref: Refinement, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition)) {
    var atrans := ref.interp.trans(trans);

    && !(atrans.1.Decide? && atrans.1.decision.Failed?)

    &&
    (
      || (trans.1.Call? && trans.1.arg.Claim? && trans.0.1.1.Call? && trans.0.1.1.arg.Claim?)
      || (((trans.1.Call? && trans.1.arg.EarlyTimeout?) || trans.1.Timeout?) && (trans.0.1.1.Message? || trans.0.1.1.Timeout?))
      || (atrans.0.0.Done? && atrans.0.0.allq)
      || (atrans.0.1.Set? && atrans.0.1.nullok)
      || (atrans.1.Timeout? || atrans.0.0.Timeout?)
      || (atrans.1.Decide? && atrans.1.decision.Unanimous?)
    )
  }

  lemma TransInvarFailedNullOk<Value(!new), Sig(!new,00), C(!new), A(!new)>(sign: Ref12.Signer, delay: nat, duration0: nat, ref: Refinement, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition))
    requires NodeInvar2.Seq(CrossNodeInvar)(st)
    requires NodeInvar2.Seq(CrossNodeInvar)(Ref12.CSpec(sign, delay, duration0).next(st, trans))
    requires CrossInvar(st)
    requires ref.interp.trans == Pair.InterpretFn(LeftPkg.Interpret, RightPkg.Interpret)
    requires TransInvarAssumptions(sign, delay, duration0, ref, st, trans)
    requires ref.interp.trans(trans).1.Decide? && ref.interp.trans(trans).1.decision.Failed?
    ensures (ref.interp.trans(trans).0.1.Set? || ref.interp.trans(trans).0.1.MaybeOpen? || ref.interp.trans(trans).0.1.Done?) && ref.interp.trans(trans).0.1.nullok
  {
    EstablishTransInvarFacts(sign, delay, duration0, ref, st, trans);
    reveal TransitionLabeling();
    reveal LabelFacts();

    var st' := Ref12.CSpec(sign, delay, duration0).next(st, trans);
    var atrans := ref.interp.trans(trans);

    assert HonestInvar(st');
    assert FixedEq(st');
    assert PhaseEq(st');
    assert ClaimEq(st');

    assert trans.1.hasq;

    var lhonest' := Shared.MapSome(st'.1.nodes);
    var rhonest' := Shared.MapSome(Monolith.SplitState(st'.0).1.nodes);
    assert lhonest' == rhonest' by { reveal HonestInvar(); }

    var nvpart' := ConcreteEphemeralPoll.MapTimedOut(st'.1.nodes);
    assert Quorum.Majority(Partition.Count(lhonest'), Partition.Count(nvpart'));

    var timeouts' := ConcreteLatentPoll.MapTimedOut(Monolith.SplitState(st'.0).1.nodes);
    assert Partition.Sub(nvpart', timeouts') by {
      forall i: nat | i < |nvpart'| && nvpart'[i]
        ensures timeouts'[i]
      {
        assert lhonest'[i] == rhonest'[i];
        NodeComponent00(st', i);
        NodeComponent01(st', i);

        assert ConcreteEphemeralPoll.NoVote(st'.1.nodes, i) by { reveal ConcreteEphemeralPoll.MapTimedOut(); }
        assert st'.1.nodes[i].v.phase.Late?;
        assert PhaseEqAt(st', i) by { reveal PhaseEq(); }
        assert st'.0.nodes[i].v.1.phase.Late?;
        assert timeouts'[i] by { reveal ConcreteLatentPoll.MapTimedOut(); }
      }
      reveal Partition.SubOver();
    }
    Partition.LessEq(nvpart', timeouts');

    assert Quorum.Majority(Partition.Count(rhonest'), Partition.Count(timeouts'));
    assert trans.0.1.1.openq;

    var nvotes' := ConcreteLatentPoll.MapNullVote(Monolith.SplitState(st'.0).1.nodes);
    assert nvpart' == nvotes' by {
      forall i: nat | i < |nvpart'|
        ensures nvpart'[i] == nvotes'[i]
      {
        assert lhonest'[i] == rhonest'[i];
        NodeComponent00(st', i);
        NodeComponent01(st', i);

        assert PhaseEqAt(st', i) by { reveal PhaseEq(); }
        assert ClaimEqAt(st', i) by { reveal ClaimEq(); }
        reveal ConcreteLatentPoll.MapNullVote();
        reveal ConcreteEphemeralPoll.MapTimedOut();
      }
    }
    assert Quorum.Majority(Partition.Count(rhonest'), Partition.Count(nvotes'));

    NodeComponent00(st, trans.1.dest);
    NodeComponent01(st, trans.1.dest);
    assert PhaseEqAt(st, trans.1.dest) by { reveal PhaseEq(); }
    assert ClaimEqAt(st, trans.1.dest) by { reveal ClaimEq(); }
    assert lhonest'[trans.1.dest] == rhonest'[trans.1.dest];

    assert trans.0.1.1.nullok;

    assert (atrans.0.1.Set? || atrans.0.1.MaybeOpen? || atrans.0.1.Done?) && atrans.0.1.nullok;
  }

  lemma TransInvarNullOkFailedFact<Value(!new), Sig(!new,00), C(!new), A(!new)>(sign: Ref12.Signer, delay: nat, duration0: nat, ref: Refinement, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition))
    requires NodeInvar2.Seq(CrossNodeInvar)(st)
    requires NodeInvar2.Seq(CrossNodeInvar)(Ref12.CSpec(sign, delay, duration0).next(st, trans))
    requires CrossInvar(st)
    requires ref.interp.trans == Pair.InterpretFn(LeftPkg.Interpret, RightPkg.Interpret)
    requires TransInvarAssumptions(sign, delay, duration0, ref, st, trans)
    ensures var atrans := ref.interp.trans(trans); ((atrans.1.Decide? && atrans.1.decision.Failed?) == ((atrans.0.1.MaybeOpen? || atrans.0.1.Set? || atrans.0.1.Done?) && atrans.0.1.nullok))
  {
    EstablishTransInvarFacts(sign, delay, duration0, ref, st, trans);
    reveal TransitionLabeling();
    reveal LabelFacts();

    var st' := Ref12.CSpec(sign, delay, duration0).next(st, trans);
    var atrans := ref.interp.trans(trans);

    if (trans.1.Call?) || (trans.1.Timeout?) || (trans.1.Message?) {
      NodeComponent00(st, trans.1.dest);
      NodeComponent01(st, trans.1.dest);
      NodeComponent00(st', trans.1.dest);
      NodeComponent01(st', trans.1.dest);

      var lhonest' := Shared.MapSome(st'.1.nodes);
      var rhonest' := Shared.MapSome(Monolith.SplitState(st'.0).1.nodes);
      assert lhonest' == rhonest' by { reveal HonestInvar(); }
    }      

    if ((trans.1.Call? && trans.1.arg.EarlyTimeout?) || trans.1.Timeout?) && (trans.0.1.1.Message? || trans.0.1.1.Timeout?) {
      TransInvarTimeoutNullOk(sign, delay, duration0, ref, st, trans);
    }

    if ((atrans.0.1.MaybeOpen? || atrans.0.1.Set? || atrans.0.1.Done?) && atrans.0.1.nullok) {
      NodeComponent00(st, trans.0.1.1.dest);
      NodeComponent01(st, trans.0.1.1.dest);
      NodeComponent00(st', trans.0.1.1.dest);
      NodeComponent01(st', trans.0.1.1.dest);
      assert (atrans.1.Decide? && atrans.1.decision.Failed?);
    }

    assert ((atrans.1.Decide? && atrans.1.decision.Failed?) ==> ((atrans.0.1.MaybeOpen? || atrans.0.1.Set? || atrans.0.1.Done?) && atrans.0.1.nullok));
    assert ((atrans.1.Decide? && atrans.1.decision.Failed?) <== ((atrans.0.1.MaybeOpen? || atrans.0.1.Set? || atrans.0.1.Done?) && atrans.0.1.nullok));

  }

  lemma TransInvarDecideFailedLatentPoll<Value(!new), Sig(!new,00), C(!new), A(!new)>(sign: Ref12.Signer, delay: nat, duration0: nat, ref: Refinement, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition))
    requires TransInvarAssumptions(sign, delay, duration0, ref, st, trans)
    requires var atrans := ref.interp.trans(trans); atrans.1.Decide? && atrans.1.decision.Failed?
    ensures var atrans := ref.interp.trans(trans); atrans.0.1.Set? || atrans.0.1.Done? || ((atrans.0.1.Start? || atrans.0.1.MaybeOpen?) && atrans.0.1.open)
  {
    reveal TransInvarAssumptions();

    CrossInvarNext(sign, delay, duration0, st, trans);

    var st' := Ref12.CSpec(sign, delay, duration0).next(st, trans);

    var atrans := ref.interp.trans(trans);

    NextConsistent00(sign, delay, duration0, st, trans);
    NextConsistent01(sign, delay, duration0, st, trans);

    var lhonest' := Shared.MapSome(st'.1.nodes);
    var rhonest' := Shared.MapSome(Monolith.SplitState(st'.0).1.nodes);
    assert lhonest' == rhonest' by { reveal HonestInvar(); }

    if atrans.1.Decide? && atrans.1.decision.Failed? {
      assert (trans.0.1.1.Timeout?) || (trans.0.1.1.Message?);
      assert trans.1.Call? || trans.1.Timeout?;
      assert (trans.1.Call? && trans.1.arg.EarlyTimeout? && trans.1.hasq) || (trans.1.Timeout? && trans.1.hasq);

      assert trans.1.hasq;
      var lhonest' := Shared.MapSome(st'.1.nodes);
      var nvpart' := ConcreteEphemeralPoll.MapTimedOut(st'.1.nodes);

      var timeouts' := ConcreteLatentPoll.MapTimedOut(Monolith.SplitState(st'.0).1.nodes);

      assert lhonest' == rhonest' by {
        reveal Parallel.HonestNodesMatch();
      }
      assert Partition.Sub(nvpart', timeouts') by {
        forall i: nat | i < |nvpart'| && nvpart'[i]
          ensures timeouts'[i]
        {
          NodeComponent00(st', i);
          NodeComponent01(st', i);

          assert ConcreteEphemeralPoll.NoVote(st'.1.nodes, i) by {
            reveal ConcreteEphemeralPoll.MapTimedOut();
          }
          assert lhonest'[i];
          assert rhonest'[i];
          assert (st'.1.nodes[i].v.phase == Monolith.SplitState(st'.0).1.nodes[i].v.phase) by {
            assert PhaseEqAt(st', i) by { reveal PhaseEq(); }
          }
          reveal ConcreteLatentPoll.MapTimedOut();
        }
        reveal Partition.SubOver();
      }
      Partition.LessEq(nvpart', timeouts');
    }
  }

  lemma TransInvarHelper<Value(!new), Sig(!new,00), C(!new), A(!new)>(sign: Ref12.Signer, delay: nat, duration0: nat, ref: Refinement, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition))
    requires TransInvarAssumptions(sign, delay, duration0, ref, st, trans)
    ensures var atrans := ref.interp.trans(trans); ((atrans.1.Decide? && atrans.1.decision.Failed?) == ((atrans.0.1.MaybeOpen? || atrans.0.1.Set? || atrans.0.1.Done?) && atrans.0.1.nullok))
    ensures TransInvarHelperCondition(sign, delay, duration0, ref, st, trans) ==> Abstract.TransInvar(ref.interp.trans(trans))
  {
    EstablishTransInvarFacts(sign, delay, duration0, ref, st, trans);

    var st' := Ref12.CSpec(sign, delay, duration0).next(st, trans);
    var atrans := ref.interp.trans(trans);

    if trans.1.Call? && trans.1.arg.Claim? && trans.0.1.1.Call? && trans.0.1.1.arg.Claim? {
      TransInvarClaimFixed(sign, delay, duration0, st, trans);
    }

    assert ref.interp.trans == Pair.InterpretFn(LeftPkg.Interpret, RightPkg.Interpret) by {
      reveal TransInvarAssumptions();
    }

    if atrans.0.0.Done? && atrans.0.0.allq {
      if !(atrans.1.Decide? && atrans.1.decision.Unanimous?) {
        assert trans.0.1.0.Message? && trans.0.1.0.allq by {
          reveal LabelFacts();
          reveal TransitionLabeling();
        }
        assert RightPkg.Interpret(trans.1).Noop? || (trans.1.Call? && trans.1.arg.Claim? && !trans.1.allq && trans.1.hasq) by {
          reveal LabelFacts();
          reveal TransitionLabeling();
        }
        TransInvarAllBlocked(sign, delay, duration0, ref, st, trans);
        assert atrans.1.stopped by {
          reveal TransitionLabeling();
          reveal LabelFacts();
        }
      }
      assert (atrans.1.Noop? && atrans.1.stopped) || (atrans.1.Decide? && ((atrans.1.decision.Provisional? && atrans.1.stopped) || atrans.1.decision.Unanimous?));
    }

    if atrans.1.Decide? && atrans.1.decision.Failed? {
      TransInvarFailedNullOk(sign, delay, duration0, ref, st, trans);
    }

    if atrans.0.1.Set? && atrans.0.1.nullok {
      TransInvarNullOkFailed(sign, delay, duration0, ref, st, trans);
    }
    assert atrans.1.Decide? && atrans.1.decision.Failed? <== atrans.0.1.Set? && atrans.0.1.nullok;

    TransInvarDecisionFixed(sign, delay, duration0, ref, st, trans);

    TransInvarNullOkFailedFact(sign, delay, duration0, ref, st, trans);

    TransInvarDeadlines(sign, delay, duration0, ref, st, trans);

    TransInvarDecisionMatches(sign, delay, duration0, ref, st, trans);

    reveal TransitionLabeling();
  }

  lemma TransInvar<Value(!new), Sig(!new,00), C(!new), A(!new)>(sign: Ref12.Signer, delay: nat, duration0: nat, ref: Refinement, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition))
    requires TransInvarAssumptions(sign, delay, duration0, ref, st, trans)
    ensures Abstract.TransInvar(ref.interp.trans(trans))
  {

    var st' := Ref12.CSpec(sign, delay, duration0).next(st, trans);

    var atrans := ref.interp.trans(trans);

    assert ref.interp.trans == Pair.InterpretFn(LeftPkg.Interpret, RightPkg.Interpret) by {
      reveal TransInvarAssumptions();
    }

    if atrans.1.Decide? && atrans.1.decision.Failed? {
      TransInvarDecideFailedLatentPoll(sign, delay, duration0, ref, st, trans);
    }

    TransInvarHelper(sign, delay, duration0, ref, st, trans);

    EstablishTransInvarFacts(sign, delay, duration0, ref, st, trans);

    TransInvarDeadlines(sign, delay, duration0, ref, st, trans);

    reveal TransitionLabeling();
    reveal LabelFacts();

    assert Abstract.TransInvar(atrans);
  }

  lemma Strengthen<Value(!new), Sig(!new,00), C(!new), A(!new)>(sign: Ref12.Signer, delay: nat, duration0: nat, ref: Refinement, lst: LeftC.State -> LeftA.State, rst: RightC.State -> RightA.State)
    requires ref.interp.st == Pair.InterpretFn(lst, rst)
    requires LeftPkg.Init(Monolith.Sign0(sign), delay, duration0, lst)
    requires RightPkg.Init(Monolith.Sign1(sign), delay, duration0, rst)
    requires ref.interp.trans == Pair.InterpretFn(LeftPkg.Interpret, RightPkg.Interpret)
    requires
      var refid := Inductive.IdentityRefinementT(Fn.Identity<()>).(invar := NodeInvar2.Seq(CrossNodeInvar));
      var cspec := Ref12.CSpec(sign, delay, duration0);
      var cspec' := cspec.(invar := NodeInvar2.Attach(cspec.invar, CrossNodeInvar));
      Inductive.Refines(refid, cspec, cspec')
    requires
      var pinvar := st => ref.invar(st) && CrossInvar(st) && NodeInvar2.Seq(CrossNodeInvar)(st);
      Inductive.Refines(ref.(invar := pinvar), Ref12.CSpec(sign, delay, duration0), Pair.Spec(LeftA.New<Value>(delay, duration0), RightA.New(delay, duration0)))
    ensures 
      var pinvar := st => ref.invar(st) && CrossInvar(st) && NodeInvar2.Seq(CrossNodeInvar)(st);
      Inductive.Refines(ref.(invar := pinvar), Ref12.CSpec(sign, delay, duration0), Abstract.New<Value>(delay, duration0))
  {
    var cspec := Ref12.CSpec(sign, delay, duration0);
    var aspec := Abstract.New<Value>(delay, duration0);

    var cspec0 := LeftC.Composite(Monolith.Sign0(sign), delay, duration0);
    var aspec0 := LeftA.New<Value>(delay, duration0);

    var cspec1 := RightC.New(Monolith.Sign1(sign), delay, duration0);
    var aspec1 := RightA.New(delay, duration0);

    var pinvar := st => ref.invar(st) && CrossInvar(st) && NodeInvar2.Seq(CrossNodeInvar)(st);
    var ref' := ref.(invar := pinvar);

    forall st | cspec.init(st) && ref'.invar(st) && Pair.Spec(aspec0, aspec1).init(ref'.interp.st(st))
      ensures aspec.init(ref'.interp.st(st))
    {
      var ast := ref'.interp.st(st);

      assert LeftC.New(Monolith.Sign0(sign), delay, duration0).init(st.0);
      assert RightC.New(Monolith.Sign1(sign), delay, duration0).init(st.1);
      assert ast.0 == lst(st.0);
      assert ast.1 == rst(st.1);
      assert LeftPkg.MatchSome(st.0, ast.0) by { reveal LeftPkg.Init(); }
      assert RightPkg.MatchSome(st.1, ast.1) by { reveal RightPkg.Init(); }

      reveal Shared.MatchSome();
      reveal Abstract.HonestMatch();
      reveal Parallel.HonestNodesMatch();

      assert Abstract.HonestMatch(ast);
    }

    var refid := Inductive.IdentityRefinementT(Fn.Identity<()>).(invar := NodeInvar2.Seq(CrossNodeInvar));
    var cspec' := cspec.(invar := NodeInvar2.Attach(cspec.invar, CrossNodeInvar));
    assert Inductive.Refines(refid, cspec, cspec');

    forall st, trans
      ensures
        var ast := ref'.interp.st(st); 
        var atrans := ref'.interp.trans(trans); 
        var st' := cspec.next(st, trans);
        var ast' := Pair.Spec(aspec0, aspec1).next(ast, atrans);
        && ref'.invar(st)
        && cspec.invar(st, trans)
        && Pair.Spec(aspec0, aspec1).invar(ast, atrans)
        && ast' == ref'.interp.st(st')
        ==>
        aspec.invar(ast, atrans)
    {
      if cspec.invar(st, trans) && CrossInvar(st) && NodeInvar2.Seq(CrossNodeInvar)(st) {
        assert Inductive.RefinesLocal(Inductive.SafeCore(refid), cspec, cspec', st, trans) by { reveal Inductive.Refines(); }

        assert Inductive.SafeCore(refid).invar(st);
        assert cspec.invar(st, trans);
        assert Inductive.SafeCore(refid).invar(cspec.next(st, trans));

        reveal TransInvarAssumptions();
        TransInvar(sign, delay, duration0, ref, st, trans);
      }
    }

    reveal Strength.StrengtheningInit();
    reveal Strength.StrengtheningInvar();
    Strength.Strengthening(ref', cspec, Pair.Spec(aspec0, aspec1), aspec.init, aspec.invar);
  }

  lemma SoundnessInit<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, duration0: nat, interp: Concrete.State -> Abstract.State, xst: Concrete.State -> (LeftC.State, RightC.State), lst: LeftC.State -> LeftA.State, rst: RightC.State -> RightA.State)
    requires LeftPkg.Init(Monolith.Sign0(sign), delay, duration0, lst)
    requires RightPkg.Init(Monolith.Sign1(sign), delay, duration0, rst)
    requires Parallel2.SplitStateEquiv(xst)
    requires forall st | Concrete.Composite(sign, delay, duration0).init(st) :: LeftC.New(Monolith.Sign0(sign), delay, duration0).init(xst(st).0)
    requires forall st | Concrete.Composite(sign, delay, duration0).init(st) :: RightC.New(Monolith.Sign1(sign), delay, duration0).init(xst(st).1)
    requires forall st :: interp(st) == (lst(xst(st).0), rst(xst(st).1))
    ensures Pkg.Init(sign, delay, duration0, interp)
  {
    reveal LeftPkg.Init();
    reveal RightPkg.Init();
    reveal RightPkg.ComputeView();
    reveal Parallel2.SplitStateEquiv();
    reveal Shared.MatchSome();
    reveal Pkg.Init();
    reveal API2.SplitNodes0();
    reveal API2.SplitNodes1();

    forall st, ast | Concrete.Composite(sign, delay, duration0).init(st) && ast == interp(st)
      ensures Pkg.MatchSome(st, ast)
      ensures ast.0.0.view == RightPkg.ComputeView(API2.SplitNodes0(API2.SplitNodes0(st.nodes)))
      ensures ast.1.view == RightPkg.ComputeView(API2.SplitNodes1(st.nodes))
    {
      assert RightPkg.MatchSome(xst(st).1, ast.1);
      assert LeftPkg.MatchSome(xst(st).0, ast.0);
    }
  }

  lemma CrossInvarInit<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, duration0: nat, st: (LeftC.State, RightC.State))
    requires Ref12.CSpec(sign, delay, duration0).init(st)
    ensures CrossInvar(st)
  {
    assert HonestInvar(st) by {
      reveal API2.SplitNodes0();
      reveal API2.SplitNodes1();
      reveal HonestInvar();
      reveal Parallel.HonestNodesMatch();
      assert Shared.MapSome(st.1.nodes) == Shared.MapSome(st.0.nodes);
    }

    if NodeInvar2.Seq(CrossNodeInvar)(st) {
      EstablishCrossInvarFromNodes(st);
    }
  }

  lemma CrossInvarNextHonest<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, duration0: nat, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition))
    requires CrossInvar(st)
    requires Ref12.CSpec(sign, delay, duration0).invar(st, trans)
    ensures HonestInvar(Ref12.CSpec(sign, delay, duration0).next(st, trans))
  {
    var st' := Ref12.CSpec(sign, delay, duration0).next(st, trans);

    reveal API2.SplitNodes0();
    reveal API2.SplitNodes1();
    reveal HonestInvar();
    reveal Parallel.HonestNodesMatch();
    assert Shared.MapSome(st.1.nodes) == Shared.MapSome(st.0.nodes);

    forall i: nat | i < |st'.1.nodes|
      ensures Shared.MapSome(st'.1.nodes)[i] == Shared.MapSome(st'.0.nodes)[i]
    {
      assert Shared.MapSome(st.1.nodes)[i] == Shared.MapSome(st.0.nodes)[i];
    }
    assert Shared.MapSome(st'.1.nodes) == Shared.MapSome(st'.0.nodes);
  }

  lemma CrossInvarNext<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, duration0: nat, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition))
    requires CrossInvar(st)
    requires Ref12.CSpec(sign, delay, duration0).invar(st, trans)
    ensures CrossInvar(Ref12.CSpec(sign, delay, duration0).next(st, trans))
  {
    var st' := Ref12.CSpec(sign, delay, duration0).next(st, trans);

    CrossInvarNextHonest(sign, delay, duration0, st, trans);

    if NodeInvar2.Seq(CrossNodeInvar)(st') {
      EstablishCrossInvarFromNodes(st');
    }
  }

  lemma EstablishCrossInvarFromNodes<Value(!new), Sig>(st: (LeftC.State, RightC.State))
    requires NodeInvar2.Seq(CrossNodeInvar)(st)
    requires HonestInvar(st)
    ensures FixedEq(st)
    ensures PhaseEq(st)
    ensures ClaimEq(st)
    ensures SizeEq(st)
  {
    forall i: nat | Net.Honest(st.0, i) && Net.Honest(st.1, i)
      ensures PhaseEqAt(st, i)
      ensures ClaimEqAt(st, i)
      ensures SizeEqAt(st, i)
    {
      assert CrossNodeInvar((st.0.nodes[i].v, st.1.nodes[i].v)) by {
        reveal NodeInvar2.SeqAt();
      }
    }
    reveal PhaseEq();
    reveal ClaimEq();
    reveal SizeEq();
    assert PhaseEq(st);
    assert ClaimEq(st);
    assert SizeEq(st);

    reveal FixedEq();

    forall val
      ensures FixedEqVal(st, val)
    {
      var lhonest := Shared.MapSome(st.1.nodes);
      var rhonest := Shared.MapSome(Monolith.SplitState(st.0).1.nodes);
      assert lhonest == rhonest by { reveal HonestInvar(); }

      var lhs := ConcreteEphemeralPoll.MapEqVal(st.1.nodes, val);
      var rhs := ConcreteLatentPoll.MapFixed(val, Monolith.SplitState(st.0).1.nodes);
      forall i: nat | i < |lhs|
        ensures lhs[i] == rhs[i]
      {
        assert lhonest[i] == rhonest[i];

        NodeComponent00(st, i);
        NodeComponent01(st, i);

        reveal ConcreteEphemeralPoll.MapEqVal();
        reveal ConcreteLatentPoll.MapFixed();
        assert ClaimEqAt(st, i) by { reveal ClaimEq(); }

        assert lhs[i] == (st.1.nodes[i].Some? && (st.1.nodes[i].v.claim == Option.Some(val)));
        assert rhs[i] == (st.0.nodes[i].Some? && st.0.nodes[i].v.1.claim.AuthEntry? && (st.0.nodes[i].v.1.claim.val == val));

      }
      assert lhs == rhs;
    }
  }

  ghost predicate CrossInvar<Value(!new), Sig>(st: (LeftC.State, RightC.State)) {
    && HonestInvar(st)
    && (NodeInvar2.Seq(CrossNodeInvar)(st)
      ==>
      && FixedEq(st)
      && PhaseEq(st)
      && ClaimEq(st)
      && SizeEq(st))
  }

  ghost predicate DoneValSomeLateAt<Value, Sig>(node: Impl.Node, val: Value) {
    || (node.1.claim == Option.Some(val))
    || node.1.phase.Late?
  }

  ghost predicate {:opaque} DoneValSomeLate<Value(!new), Sig>(node: Impl.Node) {
    forall val: Value | ConcreteEphemeralPoll.DoneVal(node.0.0, val) :: DoneValSomeLateAt(node, val)
  }

  ghost predicate CrossNodeInvar<Value(!new), Sig>(node: Impl.Node) {
    && (node.0.0.phase == node.1.phase)
    && (node.0.1.phase == node.1.phase)
    && (node.0.0.duration0 == node.1.duration0)
    && (node.0.1.duration0 == node.1.duration0)
    && (node.0.0.view == node.1.view)
    && (node.0.1.view == node.1.view)
    && (|node.0.0.votes| == |node.1.votes|)
    && (|node.0.1.cert.reports| == |node.1.votes|)

    && (!node.0.1.claim.AuthOld?)
    && (node.1.claim.None? == node.0.1.claim.AuthNull?)
    && (node.1.claim.Some? ==> node.1.claim.v == node.0.1.claim.val)

    && DoneValSomeLate(node)
    && (node.1.claim.Some? ==> ConcreteEphemeralPoll.DoneVal(node.0.0, node.1.claim.v))
  }

  lemma NodeSoundnessInit<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, duration0: nat, nodes: seq<Option.T<Impl.Node>>, i: nat)
    ensures 
      var lblr := Concrete.DecomposeLabeler(sign, delay, duration0);
      var prog := API2.Program(Impl.Coupling(duration0), lblr.v.interface);
      NodeInvar.InitAt(prog.init, CrossNodeInvar, nodes, i)
  {
    reveal API2.SplitNodes0();
    reveal API2.SplitNodes1();

    var lblr := Concrete.DecomposeLabeler(sign, delay, duration0);
    var prog := API2.Program(Impl.Coupling(duration0), lblr.v.interface);

    if prog.init(nodes) && i < |nodes| && nodes[i].Some? {
      forall val: Value | ConcreteEphemeralPoll.DoneVal(nodes[i].v.0.0, val)
        ensures DoneValSomeLateAt(nodes[i].v, val)
      {
        var nodes0 := API2.SplitNodes0(nodes);
        assert ByzantineCompoundVotingRoundImplementation.Program(duration0).init(nodes0);

        var nodes00 := API2.SplitNodes0(nodes0);
        assert ByzantineEphemeralVotingRoundImplementation.Init(duration0)(nodes00);

        var matches := ConcreteEphemeralPoll.VoteMatches(nodes00[i].v.votes, val);
        assert matches == Partition.NoneN(|matches|) by {
          reveal ByzantineEphemeralVotingRoundImplementation.NodeConfig();
          reveal ByzantineEphemeralVotingRoundImplementation.NodeConfigAt();
          reveal ImplLeftRight.NodeConfig();
          reveal ImplLeftRight.NodeConfigAt();

          reveal Partition.NoneN();
          reveal ConcreteEphemeralPoll.VoteMatches();
        }
        Partition.CountNone(matches);
        assert !Quorum.Supermajority(|nodes00[i].v.votes|, Partition.Count(matches));

        assert false;
      }
      assert DoneValSomeLate(nodes[i].v) by { reveal DoneValSomeLate(); }

      var nodes1 := API2.SplitNodes1(nodes);
      assert ByzantineEphemeralVotingRoundImplementation.Init(duration0)(nodes1);

      reveal ByzantineEphemeralVotingRoundImplementation.NodeConfig();
      reveal ByzantineEphemeralVotingRoundImplementation.NodeConfigAt();
      reveal ImplLeftRight.NodeConfig();
      reveal ImplLeftRight.NodeConfigAt();


      var nodes0 := API2.SplitNodes0(nodes);

      reveal API2.SplitNodes0();
      reveal API2.SplitNodes1();

      assert ByzantineCompoundVotingRoundImplementation.Program(duration0).init(nodes0);

      var nodes00 := API2.SplitNodes0(nodes0);
      var nodes01 := API2.SplitNodes1(nodes0);
      assert ByzantineEphemeralVotingRoundImplementation.Init(duration0)(nodes00);
      assert ImplLeftRight.Init(duration0)(nodes01);

      assert ByzantineEphemeralVotingRoundImplementation.NodeConfigAtView(|nodes1|, duration0, nodes1[i].v, nodes1[i].v.view);

      assert nodes00[i].v == nodes0[i].v.0;
      assert nodes01[i].v == nodes0[i].v.1;

      reveal Parallel.MergeNodesHelper();
      reveal Impl.ViewsMatch();
      reveal ByzantineCompoundVotingRoundImplementation.ViewsMatch();

      assert nodes[i].v.1.claim.None?;

      assert CrossNodeInvar(nodes[i].v);
    }
  }

  lemma NodeSoundnessNext<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, duration0: nat, node: Impl.Node, recv: API.Receive<Impl.Message, Impl.Argument, Sig>)
    ensures 
      var lblr := Concrete.DecomposeLabeler(sign, delay, duration0);
      var prog := API2.Program(Impl.Coupling(duration0), lblr.v.interface);
      NodeInvar.NextAt(prog.run, CrossNodeInvar, node, recv)
  {
    var lblr := Concrete.DecomposeLabeler(sign, delay, duration0);
    var prog := API2.Program(Impl.Coupling(duration0), lblr.v.interface);
    if CrossNodeInvar(node) {
      var node' := prog.run(node, recv).0;
      if node'.1.claim.Some? {
        if node.1.claim.Some? {
          assert node.1.claim == node'.1.claim;
          assert ConcreteEphemeralPoll.DoneVal(node.0.0, node.1.claim.v);

          var matches := ConcreteEphemeralPoll.VoteMatches(node.0.0.votes, node.1.claim.v);
          var matches' := ConcreteEphemeralPoll.VoteMatches(node'.0.0.votes, node'.1.claim.v);
          assert Partition.Sub(matches, matches') by {
            reveal Partition.SubOver();
            reveal ConcreteEphemeralPoll.VoteMatches();
          }
          Partition.LessEq(matches, matches');

          assert ConcreteEphemeralPoll.DoneVal(node'.0.0, node'.1.claim.v);
        } else {
          var proof' := Shared.MakeProof(node'.0.0.votes, recv.msg.0.0.val);
          assert Shared.CheckProof(proof');
          var part' := Shared.ProofPartition(proof');
          var matches' := ConcreteEphemeralPoll.VoteMatches(node'.0.0.votes, node'.1.claim.v);
          assert Partition.Sub(part', matches') by {
            reveal Partition.SubOver();
            reveal Shared.MakeProof();
            reveal Shared.ProofPartition();
            reveal ConcreteEphemeralPoll.VoteMatches();
          }
          Partition.LessEq(part', matches');
          assert ConcreteEphemeralPoll.DoneVal(node'.0.0, node'.1.claim.v);
        }
      }
      forall val: Value | ConcreteEphemeralPoll.DoneVal(node'.0.0, val)
        ensures DoneValSomeLateAt(node', val)
      {
        if ConcreteEphemeralPoll.DoneVal(node.0.0, val) {
          assert DoneValSomeLateAt(node, val) by { reveal DoneValSomeLate(); }
          assert DoneValSomeLateAt(node', val);
        } else {
          var matches := ConcreteEphemeralPoll.VoteMatches(node.0.0.votes, val);
          var matches' := ConcreteEphemeralPoll.VoteMatches(node'.0.0.votes, val);

          assert matches != matches';
          assert !matches[recv.src] && matches'[recv.src] by {
            reveal ConcreteEphemeralPoll.VoteMatches();
          }

          assert recv.Message?;
          assert recv.msg.I0?;
          assert recv.msg.0.I0?;
          assert recv.msg.0.0.val == val by {
            reveal ConcreteEphemeralPoll.VoteMatches();
          }

          if node.1.phase.Late? {
            assert DoneValSomeLateAt(node', val);
          } else {
            if node.1.claim.None? {
              var proof := Shared.MakeProof(node.0.0.votes, val);
              var proof' := Shared.MakeProof(node'.0.0.votes, val);
              var part := Shared.ProofPartition(proof);
              var part' := Shared.ProofPartition(proof');

              assert (part == matches) && (part' == matches') by {
                reveal Shared.MakeProof();
                reveal Shared.ProofPartition();
                reveal ConcreteEphemeralPoll.VoteMatches();
              }

              assert !Shared.CheckProof(proof);
              assert Shared.CheckProof(proof');
              assert node'.1.claim.Some?;
            }
            assert node'.1.claim.Some?;
            assert ConcreteEphemeralPoll.DoneVal(node'.0.0, node'.1.claim.v);

            if node'.1.claim.v != val {
              var matchesv' := ConcreteEphemeralPoll.VoteMatches(node'.0.0.votes, node'.1.claim.v);

              Partition.CountAll(Partition.AllN(|matches'|));
              Partition.SubAllN(matches');
              Partition.Negate(matches', Partition.AllN(|matches'|));
              var nmatches' := Partition.Compl(matches', Partition.AllN(|matches'|));
              assert Partition.Sub(matches', Partition.AllN(|matches'|));
              
              assert Partition.Sub(matchesv', nmatches') by {
                reveal Partition.SubOver();
                reveal ConcreteEphemeralPoll.VoteMatches();
                reveal Partition.Compl();
                reveal Partition.AllN();
              }
              Partition.LessEq(matchesv', nmatches');
            }

            assert node'.1.claim == Option.Some(val);
            assert DoneValSomeLateAt(node', val);
          }
        }
      }
      assert DoneValSomeLate(node') by { reveal DoneValSomeLate(); }
      assert CrossNodeInvar(node');
    }
  }

  lemma NodeSoundness<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, duration0: nat)
    ensures
      var lblr := Concrete.DecomposeLabeler(sign, delay, duration0);
      var prog := API2.Program(Impl.Coupling(duration0), lblr.v.interface);
      NodeInvar.Refines(prog.init, prog.run, CrossNodeInvar)
  {
    var lblr := Concrete.DecomposeLabeler(sign, delay, duration0);
    var prog := API2.Program(Impl.Coupling(duration0), lblr.v.interface);
    forall nodes, i
      ensures NodeInvar.InitAt(prog.init, CrossNodeInvar, nodes, i)
    {
      NodeSoundnessInit(sign, delay, duration0, nodes, i);
    }
    assert NodeInvar.Init(prog.init, CrossNodeInvar) by { reveal NodeInvar.Init(); }
    forall node, recv
      ensures NodeInvar.NextAt(prog.run, CrossNodeInvar, node, recv)
    {
      NodeSoundnessNext(sign, delay, duration0, node, recv);
    }
    assert NodeInvar.Next(prog.run, CrossNodeInvar) by { reveal NodeInvar.Next(); }
  }

  predicate InternalInvarForRightCertsAt(st: (Left.State, Right.State), i: nat) {
    && i < |st.0.nodes|
    && st.0.nodes[i].Some?
    && (|st.0.nodes[i].v.1.cert.reports| == |st.0.nodes|)
    && (forall j: nat | j < |st.0.nodes| && st.0.nodes[j].Some? ::
      && (st.0.nodes[i].v.1.cert.reports[j].Some? ==> st.0.nodes[j].v.1.phase.Late?)
      && (st.0.nodes[i].v.1.cert.reports[j].Some? ==> exists mevt :: mevt in st.0.sched.pendingm && mevt.src == j))
  }

  predicate {:opaque} InternalInvarForRightCerts(st: (Left.State, Right.State)) {
    forall i: nat | i < |st.0.nodes| && st.0.nodes[i].Some? :: InternalInvarForRightCertsAt(st, i)
  }

  predicate {:opaque} InternalInvarForRightNodes(st: (Left.State, Right.State)) {
    && (|st.1.nodes| == |st.0.nodes|)
    && (forall i: nat | i < |st.1.nodes| ::
      && (st.1.nodes[i].Some? == st.0.nodes[i].Some?)
      && (st.1.nodes[i].Some? ==> (st.1.nodes[i].v.phase == st.0.nodes[i].v.1.phase))
      && (st.1.nodes[i].Some? ==> 
        && (st.1.nodes[i].v.duration0 == st.0.nodes[i].v.1.duration0)
        && (st.1.nodes[i].v.view == st.0.nodes[i].v.1.view)
        && (|st.1.nodes[i].v.votes| == |st.0.nodes[i].v.1.cert.reports|)))
  }

  predicate {:opaque} InternalInvarForRightMessages(st: (Left.State, Right.State)) {
    forall mevt | mevt in st.0.sched.pendingm && mevt.msg.I1? :: Net.Honest(st.0, mevt.src) ==> st.0.nodes[mevt.src].v.1.phase.Late?
  }

  predicate InternalInvarForRight(st: (Left.State, Right.State)) {
    var lhonest := Shared.MapSome(st.1.nodes);
    var rhonest := Shared.MapSome(st.0.nodes);
    && (lhonest == rhonest)
    && Quorum.Supermajority(|lhonest|, Partition.Count(lhonest))
    && InternalInvarForRightCerts(st)
    && InternalInvarForRightNodes(st)
    && InternalInvarForRightMessages(st)
  }

  lemma InternalInvarForRightPreservedNodes<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, duration0: nat, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition))
    requires InternalInvarForRight(st)
    requires Ref12.CSpec(sign, delay, duration0).invar(st, trans)
    ensures InternalInvarForRightNodes(Ref12.CSpec(sign, delay, duration0).next(st, trans))
  {
    var cspec := Ref12.CSpec(sign, delay, duration0);
    var st' := cspec.next(st, trans);

    assert InternalInvarForRightNodes(st') by {
      reveal InternalInvarForRightNodes();

      forall i: nat | i < |st.1.nodes|
        ensures st'.1.nodes[i].Some? == st'.0.nodes[i].Some?
        ensures st'.1.nodes[i].Some? ==> (st'.1.nodes[i].v.phase == st'.0.nodes[i].v.1.phase)
        ensures st'.1.nodes[i].Some? ==> 
          && (st'.1.nodes[i].v.duration0 == st'.0.nodes[i].v.1.duration0)
          && (st'.1.nodes[i].v.view == st'.0.nodes[i].v.1.view)
          && (|st'.1.nodes[i].v.votes| == |st'.0.nodes[i].v.1.cert.reports|)

      {
        assert st.1.nodes[i].Some? ==> (st.1.nodes[i].v.phase == st.0.nodes[i].v.1.phase);
        assert st.1.nodes[i].Some? ==> (st.1.nodes[i].v.duration0 == st.0.nodes[i].v.1.duration0);
        assert st.1.nodes[i].Some? ==> (st.1.nodes[i].v.view == st.0.nodes[i].v.1.view);
        assert st.1.nodes[i].Some? ==> (|st.1.nodes[i].v.votes| == |st.0.nodes[i].v.1.cert.reports|);
      }
    }
  }

  lemma InternalInvarForRightPreservedCerts<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, duration0: nat, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition))
    requires InternalInvarForRight(st)
    requires Ref12.CSpec(sign, delay, duration0).invar(st, trans)
    ensures InternalInvarForRightCerts(Ref12.CSpec(sign, delay, duration0).next(st, trans))
  {
    var cspec := Ref12.CSpec(sign, delay, duration0);
    var st' := cspec.next(st, trans);

    assert InternalInvarForRightCerts(st') by {
      reveal InternalInvarForRightCerts();

      forall i: nat | i < |st'.0.nodes| && st'.0.nodes[i].Some?
        ensures InternalInvarForRightCertsAt(st', i)
      {
        assert InternalInvarForRightCertsAt(st, i);

        forall j: nat | j < |st'.0.nodes| && st'.0.nodes[j].Some?
          ensures st'.0.nodes[i].v.1.cert.reports[j].Some? ==> st'.0.nodes[j].v.1.phase.Late?
          ensures st'.0.nodes[i].v.1.cert.reports[j].Some? ==> exists mevt :: mevt in st'.0.sched.pendingm && mevt.src == j
        {
          assert st.0.nodes[i].v.1.cert.reports[j].Some? ==> st.0.nodes[j].v.1.phase.Late?;
          if st'.0.nodes[i].v.1.cert.reports[j].Some? {
            if st.0.nodes[i].v.1.cert.reports[j].None? {
              assert exists mevt :: mevt in st'.0.sched.pendingm && mevt.src == j;
              assert st'.0.nodes[j].v.1.phase.Late? by {
                reveal InternalInvarForRightMessages();
              }
            }
          }
        }
      }
    }
  }

  lemma InternalInvarForRightPreserved<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, duration0: nat, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition))
    requires InternalInvarForRight(st)
    requires Ref12.CSpec(sign, delay, duration0).invar(st, trans)
    ensures InternalInvarForRight(Ref12.CSpec(sign, delay, duration0).next(st, trans))
  {
    var cspec := Ref12.CSpec(sign, delay, duration0);
    var st' := cspec.next(st, trans);

    var lhonest := Shared.MapSome(st.1.nodes);
    var lhonest' := Shared.MapSome(st'.1.nodes);
    var rhonest := Shared.MapSome(st.0.nodes);
    var rhonest' := Shared.MapSome(st'.0.nodes);

    assert lhonest == lhonest';
    assert rhonest == rhonest';

    assert InternalInvarForRightMessages(st') by {
      reveal InternalInvarForRightMessages();
    }

    InternalInvarForRightPreservedCerts(sign, delay, duration0, st, trans);
    InternalInvarForRightPreservedNodes(sign, delay, duration0, st, trans);
  }

  lemma RefinesDischargeRightConcreteInvarLocal<Value(!new), Sig(!new,00), C(!new)>(sign: Concrete.Signer, delay: nat, duration0: nat, st: (LeftC.State, RightC.State), trans: (LeftC.Transition2, RightC.Transition))
    ensures Inductive.RefinesLocal(Inductive.RefinementSafeCore(interp := Abstraction.Identity(), invar := InternalInvarForRight), Ref12.CSpec(sign, delay, duration0), Pair.Spec(LeftC.Composite(Monolith.Sign0(sign), delay, duration0), RightC.New(Monolith.Sign1(sign), delay, duration0)), st, trans)
  {
    var cspec := Ref12.CSpec(sign, delay, duration0);
    var aspec := Pair.Spec(LeftC.Composite(Monolith.Sign0(sign), delay, duration0), RightC.New(Monolith.Sign1(sign), delay, duration0));

    var st' := cspec.next(st, trans);

    if InternalInvarForRight(st) && cspec.invar(st, trans) {
      assert InternalInvarForRight(st);
      InternalInvarForRightPreserved(sign, delay, duration0, st, trans);
      assert InternalInvarForRight(st');

      if trans.1.Call? && trans.1.arg.EarlyTimeout? {
        assert Shared.CheckMinorViewCertNoProofs(st'.0.nodes[trans.1.dest].v.1.cert);

        var honest' := Shared.MapSome(st'.1.nodes);

        var cpart' := Shared.ViewCertPartition(st'.0.nodes[trans.1.dest].v.1.cert);
        var hc' := Partition.And(honest', cpart');

        assert Quorum.Superminority(|cpart'|, Partition.Count(cpart'));

        assert Quorum.Supermajority(|honest'|, Partition.Count(honest'));
        assert InternalInvarForRightCertsAt(st, trans.1.dest) by {
          reveal InternalInvarForRightCerts();
        }
        assert InternalInvarForRightCertsAt(st', trans.1.dest) by {
          reveal InternalInvarForRightCerts();
        }
        assert |honest'| == |cpart'|;
        Partition.SubAllN(cpart');
        Partition.SubAllN(honest');
        Partition.Multiply(honest', cpart', Partition.AllN(|cpart'|));
        assert Partition.Count(hc') > 0;

        var lpart := seq(|st.1.nodes|, (i: nat) requires i < |st.1.nodes| => st.1.nodes[i].Some? && st.1.nodes[i].v.phase.Late?);

        assert Partition.Sub(hc', lpart) by {
          assert st.0.nodes[trans.1.dest].v.1.cert.reports[trans.1.dest].Some? ==> st.0.nodes[trans.1.dest].v.1.phase.Late?;

          forall i: nat | i < |hc'| && hc'[i]
            ensures lpart[i]
          {
            reveal Partition.And();
            assert honest'[i];
            assert cpart'[i];

            assert st'.0.nodes[trans.1.dest].v.1.cert.reports[i].Some? by { reveal Shared.ViewCertPartition(); }

            assert i < |st'.0.nodes| && st'.0.nodes[i].Some?;

            assert st'.0.nodes[trans.1.dest].v.1.cert.reports[i].Some? ==> st'.0.nodes[i].v.1.phase.Late?;

            assert st'.1.nodes[i].v.phase == st'.0.nodes[i].v.1.phase by {
              reveal InternalInvarForRightNodes();
            }
            assert st.1.nodes[i].v.phase == st.0.nodes[i].v.1.phase by {
              reveal InternalInvarForRightNodes();
            }
            assert Shared.MapSome(st'.1.nodes)[trans.1.dest] == Shared.MapSome(st'.0.nodes)[trans.1.dest];
            assert st.1.nodes[trans.1.dest].v.phase == st.0.nodes[trans.1.dest].v.1.phase by {
              reveal InternalInvarForRightNodes();
            }

            assert !st.0.nodes[trans.1.dest].v.1.phase.Late?;
            assert !st.1.nodes[trans.1.dest].v.phase.Late?;
            assert st'.1.nodes[i].v.phase.Late?;

            if i == trans.0.1.1.src {
              var mevt := Net.MessageEvent(created := trans.0.1.1.created, dest := trans.0.1.1.dest, src := trans.0.1.1.src, msg := Copair.I1(trans.0.1.1.msg));
              assert mevt in st.0.sched.pendingm;
              reveal InternalInvarForRightMessages();
              assert st.0.nodes[i].v.1.phase.Late?;
              assert st.1.nodes[i].v.phase.Late?;
            } else {
              assert st.1.nodes[i].v.phase.Late?;
            }
            assert st.1.nodes[i].v.phase.Late?;
            assert i != trans.1.dest;
          }
          reveal Partition.SubOver();
        }

        Partition.LessEq(hc', lpart);

        assert Partition.Count(lpart) > 0;
        Partition.Count1(lpart);

        reveal Right.SomeNodeLate();

        assert Right.SomeNodeLate(st.1);
      }
    }
  }

  lemma RefinesDischargeRightConcreteInvar<Value(!new), Sig(!new,00), C(!new)>(sign: Concrete.Signer, delay: nat, duration0: nat)
    ensures Inductive.Refines(Inductive.IdentityRefinementT(Fn.Identity<C>).(invar := InternalInvarForRight), Ref12.CSpec(sign, delay, duration0), Pair.Spec(LeftC.Composite(Monolith.Sign0(sign), delay, duration0), RightC.New(Monolith.Sign1(sign), delay, duration0)))
  {
    var ref := Inductive.IdentityRefinementT(Fn.Identity<C>).(invar := InternalInvarForRight);
    var cspec := Ref12.CSpec(sign, delay, duration0);
    var aspec := Pair.Spec(LeftC.Composite(Monolith.Sign0(sign), delay, duration0), RightC.New(Monolith.Sign1(sign), delay, duration0));

    forall st: (LeftC.State, RightC.State)
      ensures Inductive.RefinesInit(Inductive.SafeCore(ref), cspec, aspec, st)
    {
      reveal API2.SplitNodes0();
      reveal API2.SplitNodes1();

      var nodes0 := API2.SplitNodes0(st.0.nodes);
      var nodes1 := API2.SplitNodes1(st.0.nodes);

      if cspec.init(st) {
        reveal Parallel.HonestNodesMatch();

        assert InternalInvarForRightNodes(st) by {
          reveal InternalInvarForRightNodes();
          forall i: nat | i < |st.1.nodes| && st.1.nodes[i].Some?
            ensures (st.1.nodes[i].v.phase == st.0.nodes[i].v.1.phase)
            ensures st.1.nodes[i].Some? ==> 
              && (st.1.nodes[i].v.duration0 == st.0.nodes[i].v.1.duration0)
              && (st.1.nodes[i].v.view == st.0.nodes[i].v.1.view)
              && (|st.1.nodes[i].v.votes| == |st.0.nodes[i].v.1.cert.reports|)
          {
            reveal ByzantineEphemeralVotingRoundImplementation.NodeConfig();
            reveal ByzantineEphemeralVotingRoundImplementation.NodeConfigAt();
            reveal ImplLeftRight.NodeConfig();
            reveal ImplLeftRight.NodeConfigAt();


            reveal API2.SplitNodes0();
            reveal API2.SplitNodes1();

            assert ByzantineCompoundVotingRoundImplementation.Program(duration0).init(st.0.nodes);

            assert ByzantineEphemeralVotingRoundImplementation.Init(duration0)(nodes0);
            assert ImplLeftRight.Init(duration0)(nodes1);

            assert ByzantineEphemeralVotingRoundImplementation.NodeConfigAtView(|st.1.nodes|, duration0, st.1.nodes[i].v, st.1.nodes[i].v.view);

            assert nodes0[i].v == st.0.nodes[i].v.0;
            assert nodes1[i].v == st.0.nodes[i].v.1;

            reveal Parallel.MergeNodesHelper();
            reveal Impl.ViewsMatch();
            reveal ByzantineCompoundVotingRoundImplementation.ViewsMatch();

            assert Parallel.MergeNodes(st.0.nodes, st.1.nodes)[i].v == (st.0.nodes[i].v, st.1.nodes[i].v);
          }
        }

        assert InternalInvarForRightCerts(st) by {
          reveal InternalInvarForRightCerts();
          forall i: nat | i < |st.1.nodes| && st.1.nodes[i].Some?
            ensures InternalInvarForRightCertsAt(st, i)
          {
            reveal ByzantineEphemeralVotingRoundImplementation.NodeConfig();
            reveal ByzantineEphemeralVotingRoundImplementation.NodeConfigAt();
            reveal ImplLeftRight.NodeConfig();
            reveal ImplLeftRight.NodeConfigAt();

            reveal API2.SplitNodes0();
            reveal API2.SplitNodes1();

            assert ByzantineCompoundVotingRoundImplementation.Program(duration0).init(st.0.nodes);

            assert ByzantineEphemeralVotingRoundImplementation.Init(duration0)(nodes0);
            assert ImplLeftRight.Init(duration0)(nodes1);

            assert ByzantineEphemeralVotingRoundImplementation.NodeConfigAtView(|st.1.nodes|, duration0, st.1.nodes[i].v, st.1.nodes[i].v.view);

            assert nodes0[i].v == st.0.nodes[i].v.0;
            assert nodes1[i].v == st.0.nodes[i].v.1;
          }
        }

        assert InternalInvarForRightMessages(st) by {
          reveal InternalInvarForRightMessages();
        }

        assert InternalInvarForRight(st);
      }
    }

    forall st, trans
      ensures Inductive.RefinesLocal(Inductive.SafeCore(ref), cspec, aspec, st, trans)
    {
      RefinesDischargeRightConcreteInvarLocal<Value, Sig, C>(sign, delay, duration0, st, trans);
    }

    forall less, atask, st, st', trans, trans', mu, mu'
      ensures Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu')
    {
    }
    reveal Inductive.Refines();

    assert Inductive.Refines(ref, cspec, aspec);
  }

  lemma Soundness<Value(!new), Sig(!new,00), Carrier(!new), A(!new)>(sign: Concrete.Signer, delay: nat, duration0: nat)
    requires LeftPkg.Sound<Value, Sig, Carrier, A>(Monolith.Sign0(sign), delay, duration0)
    requires RightPkg.Sound<Value, Sig, Carrier, A>(Monolith.Sign1(sign), delay, duration0)
    ensures Pkg.Sound<Value, Sig, Carrier, Copair.T<A, A>>(sign, delay, duration0)
  {
    var rspec := Concrete.Composite(sign, delay, duration0);

    var cspec := Ref12.CSpec(sign, delay, duration0);
    var aspec := Abstract.New<Value>(delay, duration0);

    var cspec0 := LeftC.Composite(Monolith.Sign0(sign), delay, duration0);
    var aspec0 := LeftA.New<Value>(delay, duration0);

    var cspec1 := RightC.New(Monolith.Sign1(sign), delay, duration0);
    var aspec1 := RightA.New(delay, duration0);

    Decomposes<Value, Sig, Carrier>(sign, delay, duration0);
    assert Parallel2.RefinesT(delay, sign, Impl.Coupling(duration0), Concrete.DecomposeLabeler(sign, delay, duration0), Ref12.Merge, Fn.Identity<Carrier>);

    var lessf := Fn.Identity<Order.T<Carrier>>;
    var refx0: Inductive.Refinement :|
      && (refx0.lessf == lessf || refx0.lessf != lessf)
      && Inductive.Refines(refx0, rspec, cspec)
      && Parallel2.SplitStateEquiv(refx0.interp.st)
      && (refx0.interp.trans == Parallel2.Second);

    forall st | rspec.init(st)
      ensures cspec0.init(refx0.interp.st(st).0)
      ensures cspec1.init(refx0.interp.st(st).1)
    {
      reveal Inductive.Refines();
      assert Inductive.RefinesInit(Inductive.SafeCore(refx0), rspec, cspec, st);
    }

    var lessf01a: Order.T<Carrier> -> Order.T<A> :| true;
    var ref01a: Inductive.Refinement :|
      && (ref01a.lessf == lessf01a || true)
      && Inductive.Refines(ref01a, cspec0, aspec0)
      && LeftPkg.Init(Monolith.Sign0(sign), delay, duration0, ref01a.interp.st)
      && ref01a.interp.trans == LeftPkg.Interpret;

    var lessf01b: Order.T<Carrier> -> Order.T<A> :| true;
    var ref01b: Inductive.Refinement :|
      && (ref01b.lessf == lessf01b || true)
      && Inductive.Refines(ref01b, cspec1, aspec1)
      && RightPkg.Init(Monolith.Sign1(sign), delay, duration0, ref01b.interp.st)
      && ref01b.interp.trans == RightPkg.Interpret;

    var ref01m := Pair.Refinement(ref01a, ref01b);
    Pair.Refines(ref01a, ref01b, cspec0, cspec1, aspec0, aspec1);
    assert Inductive.Refines(ref01m, Pair.Spec(cspec0, cspec1), Pair.Spec(aspec0, aspec1));

    var refid0 := Inductive.IdentityRefinementT(Fn.Identity<Carrier>).(invar := InternalInvarForRight);
    RefinesDischargeRightConcreteInvar<Value, Sig, Carrier>(sign, delay, duration0);
    assert Inductive.Refines(refid0, cspec, Pair.Spec(cspec0, cspec1));

    Inductive.Transitivity(refid0, ref01m, cspec, Pair.Spec(cspec0, cspec1), Pair.Spec(aspec0, aspec1));
    var refx := Inductive.Compose(refid0, ref01m);
    assert Inductive.Refines(refx, cspec, Pair.Spec(aspec0, aspec1));
    assert refx.interp.st == Fn.Compose(refid0.interp.st, Pair.InterpretFn(ref01a.interp.st, ref01b.interp.st));
    assert refx.interp.trans == Fn.Compose(refid0.interp.trans, Pair.InterpretFn(LeftPkg.Interpret, RightPkg.Interpret));

    var refy := refx.(interp := Abstraction.T(
      st := Pair.InterpretFn(ref01a.interp.st, ref01b.interp.st),
      trans := Pair.InterpretFn(LeftPkg.Interpret, RightPkg.Interpret)));
    assert Inductive.Refines(refy, cspec, Pair.Spec(aspec0, aspec1)) by {
      reveal Fn.Equiv();
      Inductive.Congruence(refx, refy, cspec, Pair.Spec(aspec0, aspec1));
    }

    var lblr := Concrete.DecomposeLabeler(sign, delay, duration0);
    var prog := API2.Program(Impl.Coupling(duration0), lblr.v.interface);
    NodeSoundness(sign, delay, duration0);
    NodeInvar2.Lift(Impl.Coupling(duration0), CrossNodeInvar, delay, sign, lblr, Ref12.Merge);
    var refid := Inductive.IdentityRefinementT(Fn.Identity<()>).(invar := NodeInvar2.Seq(CrossNodeInvar));
    var cspec' := cspec.(invar := NodeInvar2.Attach(cspec.invar, CrossNodeInvar));
    assert Inductive.Refines(refid, cspec, cspec');

    var pinvar := st => refy.invar(st) && CrossInvar(st) && NodeInvar2.Seq(CrossNodeInvar)(st);
    var ref01 := refy.(invar := pinvar);
    assert Inductive.Refines(ref01, cspec, Pair.Spec(aspec0, aspec1)) by {
      forall st | Ref12.CSpec(sign, delay, duration0).init(st)
        ensures CrossInvar(st)
        ensures NodeInvar2.Seq(CrossNodeInvar)(st)
      {
        assert Inductive.RefinesInit(Inductive.SafeCore(refid), cspec, cspec', st) by { reveal Inductive.Refines(); }
        CrossInvarInit(sign, delay, duration0, st);
      }
      forall st, trans | CrossInvar(st) && NodeInvar2.Seq(CrossNodeInvar)(st) && Ref12.CSpec(sign, delay, duration0).invar(st, trans) && refy.invar(Ref12.CSpec(sign, delay, duration0).next(st, trans))
        ensures NodeInvar2.Seq(CrossNodeInvar)(Ref12.CSpec(sign, delay, duration0).next(st, trans))
        ensures CrossInvar(Ref12.CSpec(sign, delay, duration0).next(st, trans))
        ensures refy.invar(Ref12.CSpec(sign, delay, duration0).next(st, trans))
      {
        assert Inductive.RefinesLocal(Inductive.SafeCore(refid), cspec, cspec', st, trans) by { reveal Inductive.Refines(); }

        assert Inductive.SafeCore(refid).invar(st);
        assert cspec.invar(st, trans);
        assert Inductive.SafeCore(refid).invar(cspec.next(st, trans));
        assert Inductive.RefinesLocal(Inductive.SafeCore(refid), cspec, cspec', st, trans) by { reveal Inductive.Refines(); }
        CrossInvarNext(sign, delay, duration0, st, trans);
      }
      Strength.Invar(refy, cspec, Pair.Spec(aspec0, aspec1), ref01.invar);
    }

    Strengthen(sign, delay, duration0, refy, ref01a.interp.st, ref01b.interp.st);
    assert Inductive.Refines(ref01, cspec, aspec);

    var refx1 := Inductive.Compose(refx0, ref01);
    Inductive.Transitivity(refx0, ref01, rspec, cspec, aspec);
    assert Inductive.Refines(refx1, rspec, aspec);

    var ref := refx1.(interp := refx1.interp.(trans := Pkg.Interpret));
    reveal Fn.Equiv();
    Inductive.Congruence(refx1, ref, rspec, aspec);
    assert Inductive.Refines(ref, rspec, aspec);

    assert Parallel2.SplitStateEquiv(refx0.interp.st);
    SoundnessInit(sign, delay, duration0, ref.interp.st, refx0.interp.st, ref01a.interp.st, ref01b.interp.st);
  }
}
