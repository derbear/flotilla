include "std.dfy"
include "api.dfy"
include "net.dfy"
include "net2.dfy"
include "spec.dfy"
include "pbft.dfy"
include "label.dfy"
include "principle.dfy"

include "gref.h.dfy" 

include "vref.h.dfy"
include "pref.h.dfy"

module ParallelGradecastRefinement {
  import Fn = Function
  import Option
  import Copair

  import API

  import BaseSpec = SimpleSpec

  import Concrete = ConcreteGradecast
  import Abstract = PreGradecast

  import Parallel = DecoratedNet2Parallel
  import Parallel2 = MonolithDecomposition2

  import Left = ConcreteProposal
  import Right = ConcreteVoterPoll

  import Impl = ByzantineGradecastImplementation

  import Monolith = DecoratedNet2Monolith

  type Signer<!Value, !Sig> = Concrete.Signer

  function Merge<Value, Sig>(xtrans: (Left.Transition<Value, Sig>, Right.Transition2<Option.T<Value>, Sig>)) : Concrete.Transition {
    var trans := (xtrans.0, xtrans.1.0);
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

  ghost function CSpec<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, leader0: nat, duration0: nat) : BaseSpec.T<(Left.State<Value, Sig>, Right.State<Option.T<Value>, Sig>), (Left.Transition<Value, Sig>, Right.Transition2<Option.T<Value>, Sig>), Copair.T<Left.Task<Value, Sig>, Right.Task<Option.T<Value>, Sig>>> {
    Parallel2.ASpec(delay, sign, Impl.Coupling(leader0, duration0), Concrete.DecomposeLabeler(sign, delay, leader0, duration0), Merge)
  }
}

module GradecastDecomposition {
  import Fn = Function
  import Option
  import Copair
  import Partition
  import Quorum
  import Seq

  import Spec = SimpleSpec

  import API
  import API2
  import Net = Network
  import NetS = SimpleNetwork
  import NetD = DecoratedNetwork

  import Decor = Decoration

  import Inductive = SimpleInductive
  import Order

  import Shared = SharedCode
  import Impl = ByzantineGradecastImplementation
  import ImplLeft = ProposalImplementation
  import ImplRight = ByzantineGradedVoterImplementation
  import ProposalImplementation
  import ByzantineEphemeralVotingRoundImplementation
  import ByzantineCompoundVotingRoundImplementation

  import Concrete = ConcreteGradecast
  import Abstract = PreGradecast

  import Ref12 = ParallelGradecastRefinement

  import Decompose = MonolithDecomposition
  import Monolith = DecoratedNet2Monolith
  import MonolithD = DecoratedNet2Monolith
  import Parallel = DecoratedNet2Parallel
  import Parallel2 = MonolithDecomposition2
  import Spec4 = HelperNet2ProductRefit
  import NodeInvar
  import NodeInvar2

  import RightC = ConcreteVoterPoll
  import RightA = VoterQuorum

  import LeftC = ConcreteProposal
  import LeftA = Proposal

  import ConcreteProposal

  import ConcreteEphemeralPoll
  import ConcreteEphemeralPollBase

  import ConcreteLatentPoll
  import ConcreteLatentPollBase

  import ConcreteCompoundPoll
  import ConcreteCompoundPollBase

  import LeftPkg = ProposalPackage
  import RightPkg = VoterPollPackage
  import Pkg100 = EphemeralPollPackage
  import Pkg = PreGradecastPackage

  import Pair = SpecPair
  import Strength = SpecStrength

  lemma MergeInvertsHelper<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, leader0: nat, duration0: nat, st: Concrete.State, trans: (Concrete.Transition, (LeftC.Transition<Value, Sig>, RightC.Transition2<Option.T<Value>, Sig>)))
    requires Monolith.Spec(delay, sign, Impl.Coupling(leader0, duration0), Concrete.DecomposeLabeler(sign, delay, leader0, duration0)).invar(st, trans)
    ensures trans.0 == Ref12.Merge(trans.1)
  {
      var stx := Monolith.SplitState(st);

      var lblr2 := Monolith.Labeler(
        v := Concrete.Labeler(sign, delay, leader0, duration0),
        0 := LeftC.Labeler(Monolith.Sign0(sign), delay, leader0),
        1 := Monolith.Embed(Monolith.Sign1(sign), ImplRight.Coupling(duration0), RightC.DecomposeLabeler(Monolith.Sign1(sign), delay, duration0)));

      var strans := Monolith.SplitTransition(Impl.Coupling(leader0, duration0).joint.dispatch, sign, lblr2.v.decor.base(trans.0), lblr2.v.localize(trans.0));

      assert ((lblr2.0.decor.base(trans.1.0), lblr2.1.decor.base(trans.1.1)) == strans);

      assert
  && (trans.0 == lblr2.v.decor.relabel(st, lblr2.v.decor.base(trans.0)))
  && (trans.1.0 == lblr2.0.decor.relabel(stx.0, lblr2.0.decor.base(trans.1.0)))
  && (trans.1.1 == lblr2.1.decor.relabel(stx.1, lblr2.1.decor.base(trans.1.1)));

      assert Spec4.ValidTransition(sign, Impl.Coupling(leader0, duration0).joint.dispatch, lblr2, st, trans.0, trans.1.0, trans.1.1);

    reveal API2.SplitNodes0();
    reveal API2.SplitNodes1();

  }

  lemma MergeInverts<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, leader0: nat, duration0: nat)
    ensures Spec4.MergeInverts(delay, sign, Impl.Coupling(leader0, duration0), Concrete.DecomposeLabeler(sign, delay, leader0, duration0), Ref12.Merge)
  {
    reveal Spec4.MergeInverts();

    var merge := Ref12.Merge;

    var lblr := Concrete.DecomposeLabeler(sign, delay, leader0, duration0);
    var cspec := Monolith.Spec(delay, sign, Impl.Coupling(leader0, duration0), lblr);

    forall st, trans: (Concrete.Transition, (LeftC.Transition<Value, Sig>, RightC.Transition2<Option.T<Value>, Sig>)) | cspec.invar(st, trans)
      ensures trans.0 == merge(trans.1)
    {
      MergeInvertsHelper(sign, delay, leader0, duration0, st, trans);
    }
  }

  lemma Decomposes<Value(!new), Sig(!new,00), Carrier(!new)>(sign: Concrete.Signer, delay: nat, leader0: nat, duration0: nat)
    ensures Parallel2.RefinesT(delay, sign, Impl.Coupling(leader0, duration0), Concrete.DecomposeLabeler(sign, delay, leader0, duration0), Ref12.Merge, Fn.Identity<Carrier>)
  {
    var lblr := Concrete.DecomposeLabeler(sign, delay, leader0, duration0);
    MergeInverts(sign, delay, leader0, duration0);
    SignatureCorrectness(sign, delay, leader0, duration0);
    ComponentsRefine(sign, delay, leader0, duration0);
    Parallel2.Refinement(delay, sign, Impl.Coupling(leader0, duration0), lblr, Ref12.Merge, Fn.Constant(true), Fn.Identity<Carrier>);
  }

  lemma SignatureCorrectness<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, leader0: nat, duration0: nat)
    ensures Monolith.StateInvarRefines(Fn.Constant(true), Monolith.RefInvar(sign, Impl.Coupling(leader0, duration0), Concrete.DecomposeLabeler(sign, delay, leader0, duration0)), NetS.New(delay, sign, API2.Program(Impl.Coupling(leader0, duration0), Concrete.DecomposeLabeler(sign, delay, leader0, duration0).v.interface)))
  {
    var cspec := NetS.New(delay, sign, API2.Program(Impl.Coupling(leader0, duration0), Concrete.DecomposeLabeler(sign, delay, leader0, duration0).v.interface));
    var cspec' := Spec.Embed(cspec);
    var minvar := Fn.Constant(true);
    var invar := Monolith.RefInvar(sign, Impl.Coupling(leader0, duration0), Concrete.DecomposeLabeler(sign, delay, leader0, duration0));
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

  lemma ComponentsRefine0<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, leader0: nat, duration0: nat)
    ensures NetD.Refines(Monolith.Sign0(sign), NetS.New(delay, Monolith.Sign0(sign), Impl.Coupling(leader0, duration0).0), Concrete.DecomposeLabeler(sign, delay, leader0, duration0).0)
  {
    reveal NetD.ConsistentInterface();
    reveal NetD.Refines();
  }

  lemma ComponentsRefine1<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, leader0: nat, duration0: nat)
    ensures NetD.Refines(Monolith.Sign1(sign), NetS.New(delay, Monolith.Sign1(sign), Impl.Coupling(leader0, duration0).1), Concrete.DecomposeLabeler(sign, delay, leader0, duration0).1)
  {
    reveal NetD.ConsistentInterface();
    reveal NetD.Refines();
  }

  lemma ComponentsRefine2<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, leader0: nat, duration0: nat)
    ensures NetD.Refines(sign, NetS.New(delay, sign, API2.Program(Impl.Coupling(leader0, duration0), Concrete.DecomposeLabeler(sign, delay, leader0, duration0).v.interface)), Concrete.DecomposeLabeler(sign, delay, leader0, duration0).v)
  {
    reveal NetD.ConsistentInterface();
    reveal NetD.Refines();
  }

  lemma ComponentsRefine<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, leader0: nat, duration0: nat)
    ensures NetD.Refines(sign, NetS.New(delay, sign, API2.Program(Impl.Coupling(leader0, duration0), Concrete.DecomposeLabeler(sign, delay, leader0, duration0).v.interface)), Concrete.DecomposeLabeler(sign, delay, leader0, duration0).v)
    ensures NetD.Refines(Monolith.Sign0(sign), NetS.New(delay, Monolith.Sign0(sign), Impl.Coupling(leader0, duration0).0), Concrete.DecomposeLabeler(sign, delay, leader0, duration0).0)
    ensures NetD.Refines(Monolith.Sign1(sign), NetS.New(delay, Monolith.Sign1(sign), Impl.Coupling(leader0, duration0).1), Concrete.DecomposeLabeler(sign, delay, leader0, duration0).1)
  {
    ComponentsRefine0(sign, delay, leader0, duration0);
    ComponentsRefine1(sign, delay, leader0, duration0);
    ComponentsRefine2(sign, delay, leader0, duration0);
  }

  type Refinement<!Value, !Sig, !Carrier, !AbstractCarrier> = Inductive.Refinement<
    (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>),
    (LeftC.Transition<Value, Sig>, RightC.Transition2<Option.T<Value>, Sig>),
    Copair.T<LeftC.Task<Value, Sig>, RightC.Task<Option.T<Value>, Sig>>,
    Carrier,
    (LeftA.State<Value>, RightA.State<Option.T<Value>>),
    (LeftA.Transition<Value>, RightA.Transition<Option.T<Value>>),
    Copair.T<LeftA.Task, RightA.Task>,
    AbstractCarrier>

  lemma NextConsistent10<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, st: (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>), trans: (LeftC.Transition<Value, Sig>, RightC.Transition2<Option.T<Value>, Sig>))
    requires Ref12.CSpec(sign, delay, leader0, duration0).invar(st, trans)
    ensures NextConsistency10(sign, delay, leader0, duration0, st, trans)
  {
    reveal API2.SplitNodes0();
    reveal API2.SplitNodes1();
    reveal Monolith.SplitMessages0();
    reveal Monolith.SplitMessages1();
  }

  lemma NextConsistent11<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, st: (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>), trans: (LeftC.Transition<Value, Sig>, RightC.Transition2<Option.T<Value>, Sig>))
    requires Ref12.CSpec(sign, delay, leader0, duration0).invar(st, trans)
    ensures NextConsistency11(sign, delay, leader0, duration0, st, trans)
  {
    reveal API2.SplitNodes0();
    reveal API2.SplitNodes1();
    reveal Monolith.SplitMessages0();
    reveal Monolith.SplitMessages1();
  }

  ghost predicate NextConsistency100Helper<Value(!new), Sig(!new,00)>(sign1: Net.Signer<ImplRight.Message<Value, Sig>, Sig>, delay: nat, leader0: nat, duration0: nat, st1: RightC.State, trans1: RightC.Transition2) {
    var sign10: ConcreteCompoundPoll.Signer := MonolithD.Sign0(sign1);
    var sign100 := MonolithD.Sign0(sign10);
    var vtrans1 := RightC.Relabel(sign1, delay, duration0)(st1, RightC.Base(trans1.0));
    var vtrans10 := ConcreteCompoundPoll.Relabel(sign10, delay, duration0)(Monolith.SplitState(st1).0, ConcreteCompoundPoll.Base(trans1.1.0.0));
    var strans1 := Monolith.SplitTransition(ImplRight.Split, sign1, RightC.Base(trans1.0), RightC.Localize(vtrans1));
    var st0' := ConcreteCompoundPollBase.New(sign10, delay, duration0).next(Monolith.SplitState(st1).0, strans1.0);
    var st0'' := ConcreteEphemeralPollBase.New(sign100, delay, duration0).next(Monolith.SplitState(Monolith.SplitState(st1).0).0, ConcreteEphemeralPoll.InvertT(trans1.1.0.1.0));

    st0''.nodes == Monolith.SplitState(st0').0.nodes
  }

  ghost predicate NextConsistency101Helper<Value(!new), Sig(!new,00)>(sign1: Net.Signer<ImplRight.Message<Value, Sig>, Sig>, delay: nat, leader0: nat, duration0: nat, st1: RightC.State, trans1: RightC.Transition2) {
    var sign10: ConcreteCompoundPoll.Signer := MonolithD.Sign0(sign1);
    var sign101 := MonolithD.Sign1(sign10);
    var vtrans1 := RightC.Relabel(sign1, delay, duration0)(st1, RightC.Base(trans1.0));
    var vtrans10 := ConcreteCompoundPoll.Relabel(sign10, delay, duration0)(Monolith.SplitState(st1).0, ConcreteCompoundPoll.Base(trans1.1.0.0));
    var strans1 := Monolith.SplitTransition(ImplRight.Split, sign1, RightC.Base(trans1.0), RightC.Localize(vtrans1));
    var st0' := ConcreteCompoundPollBase.New(sign10, delay, duration0).next(Monolith.SplitState(st1).0, strans1.0);
    var st1'' := ConcreteLatentPollBase.New(sign101, delay, duration0).next(Monolith.SplitState(Monolith.SplitState(st1).0).1, ConcreteLatentPoll.Base(trans1.1.0.1.1));

    st1''.nodes == Monolith.SplitState(st0').1.nodes
  }

  lemma NextConsistent100Helper<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, st: (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>), trans: (LeftC.Transition<Value, Sig>, RightC.Transition2<Option.T<Value>, Sig>))
    requires RightC.Composite(Monolith.Sign1(sign), delay, duration0).invar(st.1, trans.1)
    requires TransitionLabeling(sign, trans)
    ensures NextConsistency100Helper(MonolithD.Sign1(sign), delay, leader0, duration0, st.1, trans.1)
  {
    reveal API2.SplitNodes0();
    reveal API2.SplitNodes1();
    reveal Monolith.SplitMessages0();
    reveal Monolith.SplitMessages1();
    reveal TransitionLabeling();
  }

  lemma NextConsistent101Helper<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, st: (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>), trans: (LeftC.Transition<Value, Sig>, RightC.Transition2<Option.T<Value>, Sig>))
    requires RightC.Composite(Monolith.Sign1(sign), delay, duration0).invar(st.1, trans.1)
    requires TransitionLabeling(sign, trans)
    ensures NextConsistency101Helper(MonolithD.Sign1(sign), delay, leader0, duration0, st.1, trans.1)
  {
    reveal API2.SplitNodes0();
    reveal API2.SplitNodes1();
    reveal Monolith.SplitMessages0();
    reveal Monolith.SplitMessages1();
    reveal TransitionLabeling();
  }

  lemma NextConsistent10Eq<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, st0': ConcreteCompoundPoll.State<Option.T<Value>, Sig>, x0': ConcreteCompoundPoll.State<Option.T<Value>, Sig>)
    requires st0'.nodes == x0'.nodes
    ensures Monolith.SplitState(x0').0.nodes == Monolith.SplitState(st0').0.nodes
  {
    reveal API2.SplitNodes0();
    reveal API2.SplitNodes1();
    reveal Monolith.SplitMessages0();
    reveal Monolith.SplitMessages1();
  }

  lemma NextConsistent100<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, st: (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>), trans: (LeftC.Transition<Value, Sig>, RightC.Transition2<Option.T<Value>, Sig>))
    requires Ref12.CSpec(sign, delay, leader0, duration0).invar(st, trans)
    ensures NextConsistency100(sign, delay, leader0, duration0, st, trans)
  {
    NextConsistent10(sign, delay, leader0, duration0, st, trans);

    var st' := Ref12.CSpec(sign, delay, leader0, duration0).next(st, trans);

    var sign1 := MonolithD.Sign1(sign);
    var sign10: ConcreteCompoundPoll.Signer := MonolithD.Sign0(sign1);
    var sign100 := MonolithD.Sign0(sign10);
    var vtrans1 := RightC.Relabel(sign1, delay, duration0)(st.1, RightC.Base(trans.1.0));
    var vtrans10 := ConcreteCompoundPoll.Relabel(sign10, delay, duration0)(Monolith.SplitState(st.1).0, ConcreteCompoundPoll.Base(trans.1.1.0.0));
    var strans1 := Monolith.SplitTransition(ImplRight.Split, sign1, RightC.Base(trans.1.0), RightC.Localize(vtrans1));
    var strans10 := Monolith.SplitTransition(ByzantineCompoundVotingRoundImplementation.Split, sign10, ConcreteCompoundPoll.Base(trans.1.1.0.0), ConcreteCompoundPoll.Localize(vtrans10));
    var st0': ConcreteCompoundPoll.State := ConcreteCompoundPollBase.New(sign10, delay, duration0).next(Monolith.SplitState(st.1).0, strans1.0);
    var st0'' := ConcreteEphemeralPollBase.New(sign100, delay, duration0).next(Monolith.SplitState(Monolith.SplitState(st.1).0).0, ConcreteEphemeralPoll.InvertT(trans.1.1.0.1.0));

    var x0' := Monolith.SplitState(st'.1).0;
    assert st0'.nodes == x0'.nodes;

    NextConsistent10Eq(sign, delay, leader0, duration0, x0', st0');
    assert Monolith.SplitState(x0').0.nodes == Monolith.SplitState(st0').0.nodes;

    var t10: ConcreteCompoundPoll.State := Monolith.SplitState(st.1).0;
    EstablishTransitionLabeling(sign, delay, leader0, duration0, st, trans);
    NextConsistent100Helper(sign, delay, leader0, duration0, st, trans);
    assert ConcreteEphemeralPollBase.New(MonolithD.Sign0(sign10), delay, duration0).next(Monolith.SplitState(t10).0, ConcreteEphemeralPoll.InvertT(trans.1.1.0.1.0)).nodes == Monolith.SplitState(ConcreteCompoundPollBase.New(sign10, delay, duration0).next(t10, strans1.0)).0.nodes;

    assert st0''.nodes == Monolith.SplitState(st0').0.nodes;

    assert st0''.nodes == Monolith.SplitState(x0').0.nodes;
  }

  lemma NextConsistent101<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, st: (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>), trans: (LeftC.Transition<Value, Sig>, RightC.Transition2<Option.T<Value>, Sig>))
    requires Ref12.CSpec(sign, delay, leader0, duration0).invar(st, trans)
    ensures NextConsistency101(sign, delay, leader0, duration0, st, trans)
  {
    NextConsistent10(sign, delay, leader0, duration0, st, trans);

    var st' := Ref12.CSpec(sign, delay, leader0, duration0).next(st, trans);

    var sign1 := MonolithD.Sign1(sign);
    var sign10: ConcreteCompoundPoll.Signer := MonolithD.Sign0(sign1);
    var sign101 := MonolithD.Sign1(sign10);
    var vtrans1 := RightC.Relabel(sign1, delay, duration0)(st.1, RightC.Base(trans.1.0));
    var vtrans10 := ConcreteCompoundPoll.Relabel(sign10, delay, duration0)(Monolith.SplitState(st.1).0, ConcreteCompoundPoll.Base(trans.1.1.0.0));
    var strans1 := Monolith.SplitTransition(ImplRight.Split, sign1, RightC.Base(trans.1.0), RightC.Localize(vtrans1));
    var strans10 := Monolith.SplitTransition(ByzantineCompoundVotingRoundImplementation.Split, sign10, ConcreteCompoundPoll.Base(trans.1.1.0.0), ConcreteCompoundPoll.Localize(vtrans10));
    var st0': ConcreteCompoundPoll.State := ConcreteCompoundPollBase.New(sign10, delay, duration0).next(Monolith.SplitState(st.1).0, strans1.0);
    var st1'' := ConcreteLatentPollBase.New(sign101, delay, duration0).next(Monolith.SplitState(Monolith.SplitState(st.1).0).1, ConcreteLatentPoll.Base(trans.1.1.0.1.1));

    var x0' := Monolith.SplitState(st'.1).0;
    assert st0'.nodes == x0'.nodes;

    NextConsistent10Eq(sign, delay, leader0, duration0, x0', st0');
    assert Monolith.SplitState(x0').0.nodes == Monolith.SplitState(st0').0.nodes;

    var t10: ConcreteCompoundPoll.State := Monolith.SplitState(st.1).0;
    EstablishTransitionLabeling(sign, delay, leader0, duration0, st, trans);
    NextConsistent101Helper(sign, delay, leader0, duration0, st, trans);
    assert ConcreteLatentPollBase.New(MonolithD.Sign1(sign10), delay, duration0).next(Monolith.SplitState(t10).1, ConcreteLatentPoll.Base(trans.1.1.0.1.1)).nodes == Monolith.SplitState(ConcreteCompoundPollBase.New(sign10, delay, duration0).next(t10, strans1.0)).1.nodes;

    assert st1''.nodes == Monolith.SplitState(st0').1.nodes;
    assert st1''.nodes == Monolith.SplitState(x0').1.nodes;
  }

  ghost predicate NextConsistency10<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, st: (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>), trans: (LeftC.Transition<Value, Sig>, RightC.Transition2<Option.T<Value>, Sig>)) {
    var st' := Ref12.CSpec(sign, delay, leader0, duration0).next(st, trans);

    var sign1 := MonolithD.Sign1(sign);
    var sign10 := MonolithD.Sign0(sign1);
    var vtrans1 := RightC.Relabel(sign1, delay, duration0)(st.1, RightC.Base(trans.1.0));
    var strans1 := Monolith.SplitTransition(ImplRight.Split, sign1, RightC.Base(trans.1.0), RightC.Localize(vtrans1));
    var st0' := ConcreteCompoundPollBase.New(sign10, delay, duration0).next(Monolith.SplitState(st.1).0, strans1.0);

    st0'.nodes == Monolith.SplitState(st'.1).0.nodes
  }

  ghost predicate NextConsistency11<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, st: (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>), trans: (LeftC.Transition<Value, Sig>, RightC.Transition2<Option.T<Value>, Sig>)) {
    var st' := Ref12.CSpec(sign, delay, leader0, duration0).next(st, trans);

    var sign1 := MonolithD.Sign1(sign);
    var sign11 := MonolithD.Sign1(sign1);
    var vtrans1 := RightC.Relabel(sign1, delay, duration0)(st.1, RightC.Base(trans.1.0));
    var strans1 := Monolith.SplitTransition(ImplRight.Split, sign1, RightC.Base(trans.1.0), RightC.Localize(vtrans1));
    var st1' := ConcreteEphemeralPollBase.New(sign11, delay, duration0).next(Monolith.SplitState(st.1).1, strans1.1);

    st1'.nodes == Monolith.SplitState(st'.1).1.nodes
  }

  ghost predicate NextConsistency100<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, st: (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>), trans: (LeftC.Transition<Value, Sig>, RightC.Transition2<Option.T<Value>, Sig>)) {
    var st' := Ref12.CSpec(sign, delay, leader0, duration0).next(st, trans);

    var sign1 := MonolithD.Sign1(sign);
    var sign10 := MonolithD.Sign0(sign1);
    var sign100 := MonolithD.Sign0(sign10);
    var vtrans1 := RightC.Relabel(sign1, delay, duration0)(st.1, RightC.Base(trans.1.0));
    var vtrans10 := ConcreteCompoundPoll.Relabel(sign10, delay, duration0)(Monolith.SplitState(st.1).0, ConcreteCompoundPoll.Base(trans.1.1.0.0));
    var strans1 := Monolith.SplitTransition(ImplRight.Split, sign1, RightC.Base(trans.1.0), RightC.Localize(vtrans1));
    var strans10 := Monolith.SplitTransition(ByzantineCompoundVotingRoundImplementation.Split, sign10, ConcreteCompoundPoll.Base(trans.1.1.0.0), ConcreteCompoundPoll.Localize(vtrans10));
    var st0' := ConcreteCompoundPollBase.New(sign10, delay, duration0).next(Monolith.SplitState(st.1).0, strans1.0);
    var st0'' := ConcreteEphemeralPollBase.New(sign100, delay, duration0).next(Monolith.SplitState(Monolith.SplitState(st.1).0).0, ConcreteEphemeralPoll.InvertT(trans.1.1.0.1.0));

    st0''.nodes == Monolith.SplitState(Monolith.SplitState(st'.1).0).0.nodes
  }

  ghost predicate NextConsistency101<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, st: (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>), trans: (LeftC.Transition<Value, Sig>, RightC.Transition2<Option.T<Value>, Sig>)) {
    var st' := Ref12.CSpec(sign, delay, leader0, duration0).next(st, trans);

    var sign1 := MonolithD.Sign1(sign);
    var sign10 := MonolithD.Sign0(sign1);
    var sign101 := MonolithD.Sign1(sign10);
    var vtrans1 := RightC.Relabel(sign1, delay, duration0)(st.1, RightC.Base(trans.1.0));
    var vtrans10 := ConcreteCompoundPoll.Relabel(sign10, delay, duration0)(Monolith.SplitState(st.1).0, ConcreteCompoundPoll.Base(trans.1.1.0.0));
    var strans1 := Monolith.SplitTransition(ImplRight.Split, sign1, RightC.Base(trans.1.0), RightC.Localize(vtrans1));
    var strans10 := Monolith.SplitTransition(ByzantineCompoundVotingRoundImplementation.Split, sign10, ConcreteCompoundPoll.Base(trans.1.1.0.0), ConcreteCompoundPoll.Localize(vtrans10));
    var st1'' := ConcreteLatentPollBase.New(sign101, delay, duration0).next(Monolith.SplitState(Monolith.SplitState(st.1).0).1, ConcreteLatentPoll.Base(trans.1.1.0.1.1));

    st1''.nodes == Monolith.SplitState(Monolith.SplitState(st'.1).0).1.nodes
  }

  lemma NodeComponent100<Value, Sig>(st: (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>), i: nat)
    ensures |Monolith.SplitState(st.1).0.nodes| == |st.1.nodes|
    ensures Net.Honest(Monolith.SplitState(st.1).0, i) == Net.Honest(st.1, i)
    ensures Net.Honest(Monolith.SplitState(Monolith.SplitState(st.1).0).0, i) == Net.Honest(st.1, i)
    ensures Net.Honest(st.1, i) ==> (Monolith.SplitState(st.1).0.nodes[i].v == st.1.nodes[i].v.0)
    ensures Net.Honest(st.1, i) ==> (Monolith.SplitState(Monolith.SplitState(st.1).0).0.nodes[i].v == st.1.nodes[i].v.0.0)
  {
    reveal API2.SplitNodes0();
    reveal API2.SplitNodes1();
  }

  lemma NodeComponent10<Value, Sig>(st: (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>), i: nat)
    ensures |Monolith.SplitState(st.1).0.nodes| == |st.1.nodes|
    ensures Net.Honest(Monolith.SplitState(st.1).0, i) == Net.Honest(st.1, i)
    ensures Net.Honest(st.1, i) ==> (Monolith.SplitState(st.1).0.nodes[i].v == st.1.nodes[i].v.0)
  {
    reveal API2.SplitNodes0();
    reveal API2.SplitNodes1();
  }

  lemma NodeComponent11<Value, Sig>(st: (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>), i: nat)
    ensures |Monolith.SplitState(st.1).1.nodes| == |st.1.nodes|
    ensures Net.Honest(Monolith.SplitState(st.1).1, i) == Net.Honest(st.1, i)
    ensures Net.Honest(st.1, i) ==> (Monolith.SplitState(st.1).1.nodes[i].v == st.1.nodes[i].v.1)
  {
    reveal API2.SplitNodes0();
    reveal API2.SplitNodes1();
  }

  ghost predicate {:opaque} TransitionLabeling<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, trans: (LeftC.Transition<Value, Sig>, RightC.Transition2<Option.T<Value>, Sig>)) {
    var strans := Monolith.SplitTransition(ImplRight.Split, Monolith.Sign1(sign), RightC.Base(trans.1.0), RightC.Localize(trans.1.0));
    var sstrans := Monolith.SplitTransition(ByzantineCompoundVotingRoundImplementation.Split, Monolith.Sign0(Monolith.Sign1(sign)), ConcreteCompoundPoll.Base(trans.1.1.0.0), ConcreteCompoundPoll.Localize(trans.1.1.0.0));

    && (ConcreteEphemeralPoll.InvertT(trans.1.1.0.1.0) == sstrans.0)
    && (ConcreteLatentPoll.Base(trans.1.1.0.1.1) == sstrans.1)

    && (ConcreteCompoundPoll.Base(trans.1.1.0.0) == strans.0)
    && (ConcreteEphemeralPoll.InvertT(trans.1.1.1) == strans.1)
    && ((LeftC.InvertT(trans.0), RightC.Base(trans.1.0)) == Monolith.SplitTransition(Impl.Split, sign, Concrete.Base(Ref12.Merge(trans)), Concrete.Localize(Ref12.Merge(trans))))
  }

  lemma EstablishTransitionLabeling10<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, duration0: nat, st: RightC.State<Option.T<Value>, Sig>, trans: RightC.Transition2<Option.T<Value>, Sig>)
    requires RightC.Composite(Monolith.Sign1(sign), delay, duration0).invar(st, trans)
    ensures 
      var sstrans := Monolith.SplitTransition(ByzantineCompoundVotingRoundImplementation.Split, Monolith.Sign0(Monolith.Sign1(sign)), ConcreteCompoundPoll.Base(trans.1.0.0), ConcreteCompoundPoll.Localize(trans.1.0.0));
      && (ConcreteEphemeralPoll.InvertT(trans.1.0.1.0) == sstrans.0)
      && (ConcreteLatentPoll.Base(trans.1.0.1.1) == sstrans.1)
  {
  }

  lemma EstablishTransitionLabeling1<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, duration0: nat, st: RightC.State<Option.T<Value>, Sig>, trans: RightC.Transition2<Option.T<Value>, Sig>)
    requires RightC.Composite(Monolith.Sign1(sign), delay, duration0).invar(st, trans)
    ensures 
      var strans := Monolith.SplitTransition(ImplRight.Split, Monolith.Sign1(sign), RightC.Base(trans.0), RightC.Localize(trans.0));
      && (ConcreteCompoundPoll.Base(trans.1.0.0) == strans.0)
      && (ConcreteEphemeralPoll.InvertT(trans.1.1) == strans.1)
  {
  }

  lemma EstablishTransitionLabeling<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, st: (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>), trans: (LeftC.Transition<Value, Sig>, RightC.Transition2<Option.T<Value>, Sig>))
    requires Ref12.CSpec(sign, delay, leader0, duration0).invar(st, trans)
    ensures TransitionLabeling(sign, trans)
  {
    EstablishTransitionLabeling10(sign, delay, duration0, st.1, trans.1);
    EstablishTransitionLabeling1(sign, delay, duration0, st.1, trans.1);
    reveal TransitionLabeling();
  }

  ghost predicate {:opaque} LabelFacts<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, st: (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>), trans: (LeftC.Transition<Value, Sig>, RightC.Transition2<Option.T<Value>, Sig>)) {
    var st' := Ref12.CSpec(sign, delay, leader0, duration0).next(st, trans);

    var st10 := Monolith.SplitState(st.1).0;
    var st11 := Monolith.SplitState(st.1).1;
    var st100 := Monolith.SplitState(Monolith.SplitState(st.1).0).0;
    var st101 := Monolith.SplitState(Monolith.SplitState(st.1).0).1;
    var st10' := Monolith.SplitState(st'.1).0;
    var st11' := Monolith.SplitState(st'.1).1;
    var st100' := Monolith.SplitState(Monolith.SplitState(st'.1).0).0;
    var st101' := Monolith.SplitState(Monolith.SplitState(st'.1).0).1;

    && (trans.1.1.0.1.0 == ConcreteEphemeralPoll.InterpretAt(Monolith.Sign0(Monolith.Sign0(Monolith.Sign1(sign))), delay, st100, st100', ConcreteEphemeralPoll.InvertT(trans.1.1.0.1.0)))
    && (trans.1.1.0.1.1 == ConcreteLatentPoll.RelabelFor(Monolith.Sign1(Monolith.Sign0(Monolith.Sign1(sign))), delay, st101, st101', ConcreteLatentPoll.Base(trans.1.1.0.1.1)))
    && (trans.1.1.0.0 == ConcreteCompoundPoll.RelabelFor(Monolith.Sign0(Monolith.Sign1(sign)), delay, st10, st10', ConcreteCompoundPoll.Base(trans.1.1.0.0)))
    && (trans.1.1.1 == ConcreteEphemeralPoll.InterpretAt(Monolith.Sign1(Monolith.Sign1(sign)), delay, st11, st11', ConcreteEphemeralPoll.InvertT(trans.1.1.1)))
    && (trans.1.0 == RightC.RelabelFor(Monolith.Sign1(sign), delay, st.1, st'.1, RightC.Base(trans.1.0)))
    && (trans.0 == ConcreteProposal.InterpretAt(Monolith.Sign0(sign), delay, st.0, st'.0, LeftC.InvertT(trans.0)))
  }

  ghost predicate NextConsistency100Part<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, duration0: nat, st: RightC.State<Option.T<Value>, Sig>, trans: RightC.Transition2<Option.T<Value>, Sig>) {
    var st' := RightC.Composite(Monolith.Sign1(sign), delay, duration0).next(st, trans);

    var sign1 := MonolithD.Sign1(sign);
    var sign10 := MonolithD.Sign0(sign1);
    var sign100 := MonolithD.Sign0(sign10);
    var vtrans1 := RightC.Relabel(sign1, delay, duration0)(st, RightC.Base(trans.0));
    var vtrans10 := ConcreteCompoundPoll.Relabel(sign10, delay, duration0)(Monolith.SplitState(st).0, ConcreteCompoundPoll.Base(trans.1.0.0));
    var strans1 := Monolith.SplitTransition(ImplRight.Split, sign1, RightC.Base(trans.0), RightC.Localize(vtrans1));
    var strans10 := Monolith.SplitTransition(ByzantineCompoundVotingRoundImplementation.Split, sign10, ConcreteCompoundPoll.Base(trans.1.0.0), ConcreteCompoundPoll.Localize(vtrans10));
    var st0' := ConcreteCompoundPollBase.New(sign10, delay, duration0).next(Monolith.SplitState(st).0, strans1.0);
    var st0'' := ConcreteEphemeralPollBase.New(sign100, delay, duration0).next(Monolith.SplitState(Monolith.SplitState(st).0).0, ConcreteEphemeralPoll.InvertT(trans.1.0.1.0));

    st0''.nodes == Monolith.SplitState(Monolith.SplitState(st').0).0.nodes
  }


  lemma EstablishLabelFacts100<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, st: RightC.State<Option.T<Value>, Sig>, trans: RightC.Transition2<Option.T<Value>, Sig>)
    requires RightC.Composite(Monolith.Sign1(sign), delay, duration0).invar(st, trans)
    requires NextConsistency100Part(sign, delay, duration0, st, trans)
    ensures
      var st' := RightC.Composite(Monolith.Sign1(sign), delay, duration0).next(st, trans);
      var st100 := Monolith.SplitState(Monolith.SplitState(st).0).0;
      var st100' := Monolith.SplitState(Monolith.SplitState(st').0).0;
      (trans.1.0.1.0 == ConcreteEphemeralPoll.InterpretAt(Monolith.Sign0(Monolith.Sign0(Monolith.Sign1(sign))), delay, st100, st100', ConcreteEphemeralPoll.InvertT(trans.1.0.1.0)))
  {
  }

  ghost predicate NextConsistency101Part<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, duration0: nat, st: RightC.State<Option.T<Value>, Sig>, trans: RightC.Transition2<Option.T<Value>, Sig>) {
    var st' := RightC.Composite(Monolith.Sign1(sign), delay, duration0).next(st, trans);

    var sign1 := MonolithD.Sign1(sign);
    var sign10 := MonolithD.Sign0(sign1);
    var sign101 := MonolithD.Sign1(sign10);
    var vtrans1 := RightC.Relabel(sign1, delay, duration0)(st, RightC.Base(trans.0));
    var vtrans10 := ConcreteCompoundPoll.Relabel(sign10, delay, duration0)(Monolith.SplitState(st).0, ConcreteCompoundPoll.Base(trans.1.0.0));
    var strans1 := Monolith.SplitTransition(ImplRight.Split, sign1, RightC.Base(trans.0), RightC.Localize(vtrans1));
    var strans10 := Monolith.SplitTransition(ByzantineCompoundVotingRoundImplementation.Split, sign10, ConcreteCompoundPoll.Base(trans.1.0.0), ConcreteCompoundPoll.Localize(vtrans10));
    var st1'' := ConcreteLatentPollBase.New(sign101, delay, duration0).next(Monolith.SplitState(Monolith.SplitState(st).0).1, ConcreteLatentPoll.Base(trans.1.0.1.1));

    st1''.nodes == Monolith.SplitState(Monolith.SplitState(st').0).1.nodes
  }

  lemma EstablishLabelFacts101<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, st: RightC.State<Option.T<Value>, Sig>, trans: RightC.Transition2<Option.T<Value>, Sig>)
    requires RightC.Composite(Monolith.Sign1(sign), delay, duration0).invar(st, trans)
    requires NextConsistency101Part(sign, delay, duration0, st, trans)
    ensures
      var st' := RightC.Composite(Monolith.Sign1(sign), delay, duration0).next(st, trans);
      var st101 := Monolith.SplitState(Monolith.SplitState(st).0).1;
      var st101' := Monolith.SplitState(Monolith.SplitState(st').0).1;
      (trans.1.0.1.1 == ConcreteLatentPoll.RelabelFor(Monolith.Sign1(Monolith.Sign0(Monolith.Sign1(sign))), delay, st101, st101', ConcreteLatentPoll.Base(trans.1.0.1.1)))
  {
    reveal ConcreteLatentPoll.AllCertsReceived();
  }

  ghost predicate NextConsistency10Part<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, st: RightC.State<Option.T<Value>, Sig>, trans: RightC.Transition2<Option.T<Value>, Sig>) {
    var st' := RightC.Composite(Monolith.Sign1(sign), delay, duration0).next(st, trans);

    var sign1 := MonolithD.Sign1(sign);
    var sign10 := MonolithD.Sign0(sign1);
    var vtrans1 := RightC.Relabel(sign1, delay, duration0)(st, RightC.Base(trans.0));
    var strans1 := Monolith.SplitTransition(ImplRight.Split, sign1, RightC.Base(trans.0), RightC.Localize(vtrans1));
    var st0' := ConcreteCompoundPollBase.New(sign10, delay, duration0).next(Monolith.SplitState(st).0, strans1.0);

    st0'.nodes == Monolith.SplitState(st').0.nodes
  }

  lemma EstablishLabelFacts10<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, st: RightC.State<Option.T<Value>, Sig>, trans: RightC.Transition2<Option.T<Value>, Sig>)
    requires RightC.Composite(Monolith.Sign1(sign), delay, duration0).invar(st, trans)
    requires NextConsistency10Part(sign, delay, leader0, duration0, st, trans)
    ensures
      var st' := RightC.Composite(Monolith.Sign1(sign), delay, duration0).next(st, trans);
      var st10 := Monolith.SplitState(st).0;
      var st10' := Monolith.SplitState(st').0;
      (trans.1.0.0 == ConcreteCompoundPoll.RelabelFor(Monolith.Sign0(Monolith.Sign1(sign)), delay, st10, st10', ConcreteCompoundPoll.Base(trans.1.0.0)))
  {
  }

  ghost predicate NextConsistency11Part<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, st: RightC.State<Option.T<Value>, Sig>, trans: RightC.Transition2<Option.T<Value>, Sig>) {
    var st' := RightC.Composite(Monolith.Sign1(sign), delay, duration0).next(st, trans);

    var sign1 := MonolithD.Sign1(sign);
    var sign11 := MonolithD.Sign1(sign1);
    var vtrans1 := RightC.Relabel(sign1, delay, duration0)(st, RightC.Base(trans.0));
    var strans1 := Monolith.SplitTransition(ImplRight.Split, sign1, RightC.Base(trans.0), RightC.Localize(vtrans1));
    var st1' := ConcreteEphemeralPollBase.New(sign11, delay, duration0).next(Monolith.SplitState(st).1, strans1.1);

    st1'.nodes == Monolith.SplitState(st').1.nodes
  }

  lemma EstablishLabelFacts11<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, st: RightC.State<Option.T<Value>, Sig>, trans: RightC.Transition2<Option.T<Value>, Sig>)
    requires RightC.Composite(Monolith.Sign1(sign), delay, duration0).invar(st, trans)
    requires NextConsistency11Part(sign, delay, leader0, duration0, st, trans)
    ensures
      var st' := RightC.Composite(Monolith.Sign1(sign), delay, duration0).next(st, trans);
      var st11 := Monolith.SplitState(st).1;
      var st11' := Monolith.SplitState(st').1;
      (trans.1.1 == ConcreteEphemeralPoll.InterpretAt(Monolith.Sign1(Monolith.Sign1(sign)), delay, st11, st11', ConcreteEphemeralPoll.InvertT(trans.1.1)))
  {
  }

  lemma EstablishLabelFacts1<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, st: (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>), trans: (LeftC.Transition<Value, Sig>, RightC.Transition2<Option.T<Value>, Sig>))
    requires Ref12.CSpec(sign, delay, leader0, duration0).invar(st, trans)
    ensures
      var st' := Ref12.CSpec(sign, delay, leader0, duration0).next(st, trans);
      (trans.1.0 == RightC.RelabelFor(Monolith.Sign1(sign), delay, st.1, st'.1, RightC.Base(trans.1.0)))
  {
  }

  lemma EstablishLabelFacts0<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, st: (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>), trans: (LeftC.Transition<Value, Sig>, RightC.Transition2<Option.T<Value>, Sig>))
    requires Ref12.CSpec(sign, delay, leader0, duration0).invar(st, trans)
    ensures
      var st' := Ref12.CSpec(sign, delay, leader0, duration0).next(st, trans);
      (trans.0 == ConcreteProposal.InterpretAt(Monolith.Sign0(sign), delay, st.0, st'.0, LeftC.InvertT(trans.0)))
  {
  }

  lemma EstablishLabelFacts<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, st: (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>), trans: (LeftC.Transition<Value, Sig>, RightC.Transition2<Option.T<Value>, Sig>))
    requires Ref12.CSpec(sign, delay, leader0, duration0).invar(st, trans)
    requires NextConsistency10(sign, delay, leader0, duration0, st, trans)
    requires NextConsistency11(sign, delay, leader0, duration0, st, trans)
    requires NextConsistency100(sign, delay, leader0, duration0, st, trans)
    requires NextConsistency101(sign, delay, leader0, duration0, st, trans)
    ensures LabelFacts(sign, delay, leader0, duration0, st, trans)
  {
    EstablishLabelFacts0(sign, delay, leader0, duration0, st, trans);
    EstablishLabelFacts1(sign, delay, leader0, duration0, st, trans);
    EstablishLabelFacts10(sign, delay, leader0, duration0, st.1, trans.1);
    EstablishLabelFacts11(sign, delay, leader0, duration0, st.1, trans.1);
    EstablishLabelFacts100(sign, delay, leader0, duration0, st.1, trans.1);
    EstablishLabelFacts101(sign, delay, leader0, duration0, st.1, trans.1);
    reveal LabelFacts();
  }

  ghost predicate {:opaque} CSpecInvar<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, st: (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>), trans: (LeftC.Transition<Value, Sig>, RightC.Transition2<Option.T<Value>, Sig>)) {
    Ref12.CSpec(sign, delay, leader0, duration0).invar(st, trans)
  }

  lemma EstablishTransInvarFacts<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, st: (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>), trans: (LeftC.Transition<Value, Sig>, RightC.Transition2<Option.T<Value>, Sig>))
    requires CSpecInvar(sign, delay, leader0, duration0, st, trans)
    ensures LabelFacts(sign, delay, leader0, duration0, st, trans)
    ensures TransitionLabeling(sign, trans)
  {
    reveal CSpecInvar();
    NextConsistent10(sign, delay, leader0, duration0, st, trans);
    NextConsistent11(sign, delay, leader0, duration0, st, trans);
    NextConsistent100(sign, delay, leader0, duration0, st, trans);
    NextConsistent101(sign, delay, leader0, duration0, st, trans);
    EstablishLabelFacts(sign, delay, leader0, duration0, st, trans);
    EstablishTransitionLabeling(sign, delay, leader0, duration0, st, trans);
  }

  lemma TransInvarUnanimousReceive<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, ref: ((LeftC.Transition<Value, Sig>, RightC.Transition2<Option.T<Value>, Sig>)) -> (LeftA.Transition<Value>, RightA.Transition<Option.T<Value>>), st: (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>), trans: (LeftC.Transition<Value, Sig>, RightC.Transition2<Option.T<Value>, Sig>))
    requires NodeInvar2.Seq(CrossNodeInvar(leader0))(st)
    requires NodeInvar2.Seq(CrossNodeInvar(leader0))(Ref12.CSpec(sign, delay, leader0, duration0).next(st, trans))
    requires CrossInvar(st)
    requires ref == Pair.InterpretFn(LeftPkg.Interpret, RightPkg.Interpret)
    requires CSpecInvar(sign, delay, leader0, duration0, st, trans)
    requires ref(trans).1.0.0.Decide?
    requires ref(trans).1.0.0.decision.Unanimous? || ref(trans).1.0.0.decision.Provisional?
    ensures ref(trans).0.Receive?
    ensures ref(trans).0.hasq
  {
    EstablishTransInvarFacts(sign, delay, leader0, duration0, st, trans);

    assert TransitionLabeling(sign, trans);
    reveal TransitionLabeling();

    assert LabelFacts(sign, delay, leader0, duration0, st, trans);
    reveal LabelFacts();

    var atrans := ref(trans);
    var trans100: ConcreteEphemeralPoll.Transition<Option.T<Value>, Sig> := trans.1.1.0.1.0;

    var st' := Ref12.CSpec(sign, delay, leader0, duration0).next(st, trans);

    assert trans100.Call?;
    assert trans100.arg.Claim?;
    assert trans100.hasq;

    NodeComponent100(st, trans100.dest);
    NodeComponent10(st, trans100.dest);
    NodeComponent11(st, trans100.dest);

    var nodes100 := API2.SplitNodes0(API2.SplitNodes0(st.1.nodes));
    var nodes100' := API2.SplitNodes0(API2.SplitNodes0(st'.1.nodes));

    var lhonest := Shared.MapSome(st.0.nodes);
    var lhonest' := Shared.MapSome(st'.0.nodes);
    var rhonest := Shared.MapSome(st.1.nodes);
    var rhonest' := Shared.MapSome(st'.1.nodes);

    assert lhonest == rhonest by {
      reveal Parallel.HonestNodesMatch();
    }
    assert lhonest' == rhonest' by {
      reveal Parallel.HonestNodesMatch();
    }

    var honest' := Shared.MapSome(nodes100');
    assert honest' == rhonest' by { reveal API2.SplitNodes0(); }

    forall i: nat | i < |nodes100|
      ensures nodes100[i].Some? == st.1.nodes[i].Some?
      ensures nodes100[i].Some? ==> nodes100[i].v == st.1.nodes[i].v.0.0
    {
      reveal API2.SplitNodes0();
    }
    forall i: nat | i < |nodes100'|
      ensures nodes100'[i].Some? == st'.1.nodes[i].Some?
      ensures nodes100'[i].Some? ==> nodes100'[i].v == st'.1.nodes[i].v.0.0
    {
      reveal API2.SplitNodes0();
    }

    assert CrossNodeInvar(leader0)((st.0.nodes[trans.0.dest].v, st.1.nodes[trans.0.dest].v)) by {
      reveal NodeInvar2.SeqAt();
    }
    assert st.0.nodes[trans.0.dest].v.leader0 == leader0;
    
    var leader := Shared.NewViewLeader(peers := |st.0.nodes|, leader0 := st.0.nodes[trans.0.dest].v.leader0, view := st.0.nodes[trans.0.dest].v.view);

    assert |st.0.nodes| == st.0.nodes[trans.0.dest].v.peers by {
      reveal CrossInvarPeers();
    }

    assert trans.0.meta.Some?;
    assert trans.0.meta.v.Receive?;
    assert trans.0.src == leader;
    assert trans.0.Message?;

    var eqpart' := ConcreteEphemeralPoll.MapEqVal(nodes100', trans100.arg.val);
    assert Quorum.Majority(Partition.Count(rhonest'), Partition.Count(eqpart'));

    var ldonev' := ConcreteProposal.MapDoneVal(st'.0.nodes, ImplLeft.PayloadValue(trans.0.msg.pay));
    assert Partition.Sub(eqpart', ldonev') by {
      forall i: nat | i < |eqpart'| && eqpart'[i]
        ensures ldonev'[i]
      {
        reveal ConcreteEphemeralPoll.MapEqVal();
        reveal ConcreteProposal.MapDoneVal();
        assert honest'[i] == rhonest'[i];
        assert CrossNodeInvar(leader0)((st'.0.nodes[i].v, st'.1.nodes[i].v)) by {
          reveal NodeInvar2.SeqAt();
        }
      }
      reveal Partition.SubOver();
    }
    Partition.LessEq(eqpart', ldonev');

    assert Quorum.Majority(Partition.Count(lhonest'), Partition.Count(ldonev'));

    assert trans.0.hasq;
  }

  lemma EstablishLeftInvar<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, st: (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>), trans: (LeftC.Transition<Value, Sig>, RightC.Transition2<Option.T<Value>, Sig>))
    requires CSpecInvar(sign, delay, leader0, duration0, st, trans)
    ensures LeftC.New(Monolith.Sign0(sign), delay, leader0).invar(st.0, trans.0)
  {
    reveal CSpecInvar();
  }

  lemma EstablishNextConsistency100<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, st: (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>), trans: (LeftC.Transition<Value, Sig>, RightC.Transition2<Option.T<Value>, Sig>))
    requires CSpecInvar(sign, delay, leader0, duration0, st, trans)
    ensures NextConsistency100(sign, delay, leader0, duration0, st, trans)
  {
    reveal CSpecInvar();
    NextConsistent100(sign, delay, leader0, duration0, st, trans);
  }    
  
  lemma TransInvarAllBlocked<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, st: (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>), trans: (LeftC.Transition<Value, Sig>, RightC.Transition2<Option.T<Value>, Sig>))
    requires NodeInvar2.Seq(CrossNodeInvar(leader0))(st)
    requires NodeInvar2.Seq(CrossNodeInvar(leader0))(Ref12.CSpec(sign, delay, leader0, duration0).next(st, trans))
    requires CrossInvar(st)
    requires CSpecInvar(sign, delay, leader0, duration0, st, trans)

    requires LeftPkg.Interpret(trans.0).Receive? && LeftPkg.Interpret(trans.0).allq
    requires RightPkg.Interpret(trans.1).0.0.Noop? || RightPkg.Interpret(trans.1).0.0.Decide?

    ensures RightPkg.Interpret(trans.1).0.0.Noop? ==> RightPkg.Interpret(trans.1).0.0.stopped
    ensures RightPkg.Interpret(trans.1).0.0.Decide? && RightPkg.Interpret(trans.1).0.0.decision.Provisional? ==> RightPkg.Interpret(trans.1).0.0.stopped
  {
    EstablishTransInvarFacts(sign, delay, leader0, duration0, st, trans);
    reveal TransitionLabeling();
    reveal LabelFacts();

    var st' := Ref12.CSpec(sign, delay, leader0, duration0).next(st, trans);

    EstablishNextConsistency100(sign, delay, leader0, duration0, st, trans);

    var lhonest := Shared.MapSome(st.0.nodes);
    var lhonest' := Shared.MapSome(st'.0.nodes);
    var rhonest := Shared.MapSome(st.1.nodes);
    var rhonest' := Shared.MapSome(st'.1.nodes);

    assert lhonest == rhonest by {
      reveal Parallel.HonestNodesMatch();
    }
    assert lhonest' == rhonest' by {
      reveal Parallel.HonestNodesMatch();
    }

    if !RightPkg.Interpret(trans.1).0.0.Noop? {
      if RightPkg.Interpret(trans.1).0.0.decision.Provisional? {
        var nodes100' := Monolith.SplitState(Monolith.SplitState(st'.1).0).0.nodes;
        assert !ConcreteEphemeralPoll.AllNodesSentVal(nodes100', trans.1.1.0.0.arg.val);
        reveal ConcreteEphemeralPoll.AllNodesSentVal();
        var i: nat :| i < |nodes100'| && nodes100'[i].Some? && nodes100'[i].v.claim != Option.Some(trans.1.1.0.0.arg.val);
        NodeComponent100(st', i);
        assert lhonest'[i] == rhonest'[i];
        assert lhonest' == LeftC.MapDoneVal(st'.0.nodes, ImplLeft.PayloadValue(trans.0.msg.pay));
        assert ImplLeft.PayloadValue(trans.0.msg.pay) == trans.1.1.0.0.arg.val;
        assert LeftC.MapDoneVal(st'.0.nodes, ImplLeft.PayloadValue(trans.0.msg.pay))[i];
        assert st'.0.nodes[i].Some? && (st'.0.nodes[i].v.proposal == Option.Some(ImplLeft.PayloadValue(trans.0.msg.pay))) by {
          reveal LeftC.MapDoneVal();
        }

        assert CrossNodeInvar(leader0)((st'.0.nodes[i].v, st'.1.nodes[i].v)) by {
          reveal NodeInvar2.SeqAt();
        }
        assert st'.1.nodes[i].v.0.0.phase.Late?;
        reveal ConcreteEphemeralPoll.NoNodesLate();
        assert RightPkg.Interpret(trans.1).0.0.stopped;
      }
    } else {
      NodeComponent100(st, trans.0.dest);
      NodeComponent100(st', trans.0.dest);

      assert lhonest[trans.0.dest] == rhonest[trans.0.dest];
      assert lhonest'[trans.0.dest] == rhonest'[trans.0.dest];

      var nodes100 := Monolith.SplitState(Monolith.SplitState(st.1).0).0.nodes;
      var nodes100' := Monolith.SplitState(Monolith.SplitState(st'.1).0).0.nodes;

      if ConcreteEphemeralPoll.Unblocked(nodes100') {
        assert ConcreteEphemeralPoll.Unblocked(nodes100) by {
          reveal ConcreteEphemeralPoll.NoNodesLate();
          forall i: nat | i < |nodes100| && nodes100[i].Some?
            ensures !nodes100[i].v.phase.Late?
          {
            assert !nodes100'[i].v.phase.Late?;
          }
        }
      }

      var newset := Net.Honest(st.1, trans.0.dest) && st.1.nodes[trans.0.dest].v.0.0.claim.None? && !st.1.nodes[trans.0.dest].v.0.0.phase.Late?;
      var honest100' := Shared.MapSome(nodes100');
      assert trans.1.1.0.1.0.hasq == (newset && Quorum.Majority(Partition.Count(honest100'), Partition.Count(ConcreteEphemeralPoll.MapEqVal(nodes100', trans.1.1.0.0.arg.val))));
      assert lhonest' == honest100' by {
        reveal Parallel.HonestNodesMatch();
        reveal API2.SplitNodes0();
        reveal API2.SplitNodes1();
      }

      assert LeftC.MapDoneVal(st'.0.nodes, ImplLeft.PayloadValue(trans.0.msg.pay))[trans.0.dest];
      assert CrossNodeInvar(leader0)((st'.0.nodes[trans.0.dest].v, st'.1.nodes[trans.0.dest].v)) by {
        reveal NodeInvar2.SeqAt();
      }
      assert CrossNodeInvar(leader0)((st.0.nodes[trans.0.dest].v, st.1.nodes[trans.0.dest].v)) by {
        reveal NodeInvar2.SeqAt();
      }

      EstablishLeftInvar(sign, delay, leader0, duration0, st, trans);

      assert st.0.nodes[trans.0.dest].v.proposal.None?;
      assert st'.0.nodes[trans.0.dest].v.proposal.Some?;

      if ConcreteEphemeralPoll.Unblocked(nodes100') {
        var eqpart := ConcreteEphemeralPoll.MapEqVal(nodes100', trans.1.1.0.0.arg.val);
        assert lhonest' == eqpart by {
          reveal ConcreteEphemeralPoll.MapEqVal();
          forall i: nat | i < |lhonest'|
            ensures lhonest'[i] == eqpart[i]
          {
            NodeComponent100(st, i);
            NodeComponent100(st', i);
            assert rhonest'[i] == lhonest'[i];
            if lhonest'[i] {
              assert LeftC.MapDoneVal(st'.0.nodes, ImplLeft.PayloadValue(trans.0.msg.pay))[i];
              assert st'.0.nodes[i].v.proposal == Option.Some(ImplLeft.PayloadValue(trans.0.msg.pay)) by {
                reveal LeftC.MapDoneVal();
              }

              assert CrossNodeInvar(leader0)((st'.0.nodes[i].v, st'.1.nodes[i].v)) by {
                reveal NodeInvar2.SeqAt();
              }
              reveal ConcreteEphemeralPoll.NoNodesLate();
              if i == trans.0.dest {
                assert eqpart[i];
              } else {
                assert eqpart[i];
              }
            }
          }
        }
        Partition.Count1(lhonest');
        assert Quorum.Majority(Partition.Count(lhonest'), Partition.Count(eqpart));
        assert ConcreteEphemeralPoll.AllNodesSentVal(nodes100', trans.1.1.0.0.arg.val) by {
          assert lhonest' == Shared.MapSome(nodes100');
          reveal ConcreteEphemeralPoll.AllNodesSentVal();
          reveal ConcreteEphemeralPoll.MapEqVal();
        }

        assert newset by {
          reveal LeftC.MapDoneVal();
          reveal ConcreteEphemeralPoll.MapEqVal();
          assert Net.Honest(st.1, trans.0.dest);
          assert st.1.nodes[trans.0.dest].v.0.0.claim.None?;
          assert !st.1.nodes[trans.0.dest].v.0.0.phase.Late?;
        }

        assert trans.1.1.0.0.Call? && trans.1.1.0.0.arg.Claim? && trans.1.1.0.1.0.hasq && trans.1.1.0.1.0.allq;
        assert false;
      }

      assert RightPkg.Interpret(trans.1).0.0.stopped;
    }
  }

  lemma TransInvar<Value(!new), Sig(!new,00)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, st: (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>), trans: (LeftC.Transition<Value, Sig>, RightC.Transition2<Option.T<Value>, Sig>))
    requires NodeInvar2.Seq(CrossNodeInvar(leader0))(st)
    requires NodeInvar2.Seq(CrossNodeInvar(leader0))(Ref12.CSpec(sign, delay, leader0, duration0).next(st, trans))
    requires CrossInvar(st)
    requires Ref12.CSpec(sign, delay, leader0, duration0).invar(st, trans)
    ensures Abstract.TransInvar(Pair.InterpretFn(LeftPkg.Interpret, RightPkg.Interpret)(trans))
  {
    var atrans := Pair.InterpretFn(LeftPkg.Interpret, RightPkg.Interpret)(trans);
    if atrans.1.0.0.Decide? && (atrans.1.0.0.decision.Unanimous? || atrans.1.0.0.decision.Provisional?) {
      reveal CSpecInvar();
      TransInvarUnanimousReceive(sign, delay, leader0, duration0, Pair.InterpretFn(LeftPkg.Interpret, RightPkg.Interpret), st, trans);
      assert atrans.0.Receive? && atrans.0.hasq;
    }

    if atrans.0.Receive? && atrans.0.allq {
      assert atrans.1.0.0.Noop? || atrans.1.0.0.Decide?;
      reveal CSpecInvar();
      TransInvarAllBlocked(sign, delay, leader0, duration0, st, trans);
    }

    assert Abstract.TransInvar(atrans);
  }

  lemma Strengthen<Value(!new), Sig(!new,00), C(!new), A(!new)>(sign: Ref12.Signer, delay: nat, leader0: nat, duration0: nat, ref: Refinement, lst: LeftC.State<Value, Sig> -> LeftA.State<Value>, rst: RightC.State<Option.T<Value>, Sig> -> RightA.State<Option.T<Value>>)
    requires ref.interp.st == Pair.InterpretFn(lst, rst)
    requires LeftPkg.Init(Monolith.Sign0(sign), delay, leader0, lst)
    requires RightPkg.Init(Monolith.Sign1(sign), delay, duration0, rst)
    requires ref.interp.trans == Pair.InterpretFn(LeftPkg.Interpret, RightPkg.Interpret)
    requires
      var refid := Inductive.IdentityRefinementT(Fn.Identity<()>).(invar := NodeInvar2.Seq(CrossNodeInvar(leader0)));
      var cspec := Ref12.CSpec(sign, delay, leader0, duration0);
      var cspec' := cspec.(invar := NodeInvar2.Attach(cspec.invar, CrossNodeInvar(leader0)));
      Inductive.Refines(refid, cspec, cspec')
    requires
      var pinvar := st => ref.invar(st) && CrossInvar(st) && NodeInvar2.Seq(CrossNodeInvar(leader0))(st);
      Inductive.Refines(ref.(invar := pinvar), Ref12.CSpec(sign, delay, leader0, duration0), Pair.Spec(LeftA.New<Value>(delay, leader0), RightA.New(delay, duration0)))
    ensures 
      var pinvar := st => ref.invar(st) && CrossInvar(st) && NodeInvar2.Seq(CrossNodeInvar(leader0))(st);
      Inductive.Refines(ref.(invar := pinvar), Ref12.CSpec(sign, delay, leader0, duration0), Abstract.New<Value>(delay, leader0, duration0))
  {
    var cspec := Ref12.CSpec(sign, delay, leader0, duration0);
    var aspec := Abstract.New<Value>(delay, leader0, duration0);

    var cspec0 := LeftC.New(Monolith.Sign0(sign), delay, leader0);
    var aspec0 := LeftA.New<Value>(delay, leader0);

    var cspec1 := RightC.Composite(Monolith.Sign1(sign), delay, duration0);
    var aspec1 := RightA.New(delay, duration0);

    var pinvar := st => ref.invar(st) && CrossInvar(st) && NodeInvar2.Seq(CrossNodeInvar(leader0))(st);
    var ref' := ref.(invar := pinvar);

    forall st | cspec.init(st) && ref'.invar(st) && Pair.Spec(aspec0, aspec1).init(ref'.interp.st(st))
      ensures aspec.init(ref'.interp.st(st))
    {
      var ast := ref'.interp.st(st);

      assert LeftC.New(Monolith.Sign0(sign), delay, leader0).init(st.0);
      assert RightC.Composite(Monolith.Sign1(sign), delay, duration0).init(st.1);
      assert ast.0 == lst(st.0);
      assert ast.1 == rst(st.1);
      assert LeftPkg.MatchSome(st.0, ast.0) by { reveal LeftPkg.Init(); }
      assert RightPkg.MatchSome(st.1, ast.1) by { reveal RightPkg.Init(); }

      reveal Shared.MatchSome();
      reveal Abstract.HonestMatch();
      reveal Parallel.HonestNodesMatch();

      Partition.Count1(Shared.MapSome(API2.SplitNodes1(st.1.nodes)));
      var i: nat :| i < |API2.SplitNodes1(st.1.nodes)| && Shared.MapSome(API2.SplitNodes1(st.1.nodes))[i];

      reveal API2.SplitNodes1();
      assert st.1.nodes[i].Some?;
      assert ast.1.0.0.nodes[i].Some?;
      reveal Abstract.SomeHonest();

      assert Abstract.SomeHonest(ast);

      reveal Impl.ViewsMatch();
      reveal ByzantineCompoundVotingRoundImplementation.ViewsMatch();

      var nodes10 := API2.SplitNodes0(st.1.nodes);
      var nodes11 := API2.SplitNodes1(st.1.nodes);
      var nodes100 := API2.SplitNodes0(nodes10);

      assert ast.0.view == LeftPkg.ComputeView(st.0.nodes) by { reveal LeftPkg.Init(); }
      assert ast.1.0.0.view == Pkg100.ComputeView(nodes100) by {
        reveal RightPkg.Init();
        reveal Pkg100.Init();
      }
      assert ast.1.1.view == Pkg100.ComputeView(nodes11) by {
        reveal RightPkg.Init();
        reveal Pkg100.Init();
      }

      reveal Pkg100.ComputeView();
      reveal LeftPkg.ComputeView();

      reveal API2.SplitNodes0();
      reveal API2.SplitNodes1();

      assert Shared.MapSome(st.0.nodes) == Shared.MapSome(nodes100);
      assert Shared.MapSome(st.0.nodes) == Shared.MapSome(nodes11);

      var idx := Seq.Find(Shared.MapSome(st.0.nodes));
      if idx < |Shared.MapSome(st.0.nodes)| {
        assert ast.0.view == st.0.nodes[idx].v.view;
      }

      reveal Parallel.MergeNodesHelper();
      reveal Impl.ViewsMatch();
      reveal ByzantineCompoundVotingRoundImplementation.ViewsMatch();
      reveal ImplRight.ViewsMatch();

      if idx < |Shared.MapSome(st.0.nodes)| {
        assert Parallel.MergeNodes(st.0.nodes, st.1.nodes)[idx].v == (st.0.nodes[idx].v, st.1.nodes[idx].v);
      }
      assert ast.0.view == ast.1.1.view;

      assert ast.1.0.0.duration0 == ast.1.1.duration0;
    }

    var refid := Inductive.IdentityRefinementT(Fn.Identity<()>).(invar := NodeInvar2.Seq(CrossNodeInvar(leader0)));
    var cspec' := cspec.(invar := NodeInvar2.Attach(cspec.invar, CrossNodeInvar(leader0)));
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
      if cspec.invar(st, trans) && CrossInvar(st) && NodeInvar2.Seq(CrossNodeInvar(leader0))(st) {
        assert Inductive.RefinesLocal(Inductive.SafeCore(refid), cspec, cspec', st, trans) by { reveal Inductive.Refines(); }

        assert Inductive.SafeCore(refid).invar(st);
        assert cspec.invar(st, trans);
        assert Inductive.SafeCore(refid).invar(cspec.next(st, trans));

        TransInvar(sign, delay, leader0, duration0, st, trans);
      }
    }

    reveal Strength.StrengtheningInit();
    reveal Strength.StrengtheningInvar();
    Strength.Strengthening(ref', cspec, Pair.Spec(aspec0, aspec1), aspec.init, aspec.invar);
  }

  lemma SoundnessInit<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, leader0: nat, duration0: nat, interp: Concrete.State -> Abstract.State, xst: Concrete.State -> (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>), lst: LeftC.State<Value, Sig> -> LeftA.State<Value>, rst: RightC.State<Option.T<Value>, Sig> -> RightA.State<Option.T<Value>>)
    requires LeftPkg.Init(Monolith.Sign0(sign), delay, leader0, lst)
    requires RightPkg.Init(Monolith.Sign1(sign), delay, duration0, rst)
    requires Parallel2.SplitStateEquiv(xst)
    requires forall st | Concrete.Composite(sign, delay, leader0, duration0).init(st) :: LeftC.New(Monolith.Sign0(sign), delay, leader0).init(xst(st).0)
    requires forall st | Concrete.Composite(sign, delay, leader0, duration0).init(st) :: RightC.New(Monolith.Sign1(sign), delay, duration0).init(xst(st).1)
    requires forall st :: interp(st) == (lst(xst(st).0), rst(xst(st).1))
    ensures Pkg.Init(sign, delay, leader0, duration0, interp)
  {
    reveal LeftPkg.Init();
    reveal RightPkg.Init();
    reveal Parallel2.SplitStateEquiv();
    reveal Shared.MatchSome();
    reveal Pkg.Init();
    reveal Pkg.ComputeView();
    reveal API2.SplitNodes0();
    reveal API2.SplitNodes1();

    forall st, ast | Concrete.Composite(sign, delay, leader0, duration0).init(st) && ast == interp(st)
      ensures Pkg.MatchSome(st, ast)
      ensures ast.0.view == Pkg.ComputeView(st.nodes)
    {
      assert RightPkg.MatchSome(xst(st).1, ast.1);
      assert LeftPkg.MatchSome(xst(st).0, ast.0);
      assert Shared.MapSome(API2.SplitNodes0(st.nodes)) == Shared.MapSome(st.nodes);
      reveal LeftPkg.ComputeView();
    }
  }

  lemma CrossInvarInit<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, leader0: nat, duration0: nat, st: (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>))
    requires Ref12.CSpec(sign, delay, leader0, duration0).init(st)
    ensures CrossInvar(st)
  {
    reveal CrossInvarPeers();
    reveal ImplLeft.NodeConfigAt();
    reveal ImplLeft.NodeConfig();
  }

  lemma CrossInvarNext<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, leader0: nat, duration0: nat, st: (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>), trans: (LeftC.Transition<Value, Sig>, RightC.Transition2<Option.T<Value>, Sig>))
    requires CrossInvar(st)
    requires Ref12.CSpec(sign, delay, leader0, duration0).invar(st, trans)
    ensures CrossInvar(Ref12.CSpec(sign, delay, leader0, duration0).next(st, trans))
  {
    reveal CrossInvarPeers();
  }

  ghost predicate {:opaque} CrossInvarPeers<Value(!new), Sig>(st: (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>)) {
    forall id: nat | id < |st.0.nodes| && st.0.nodes[id].Some? :: st.0.nodes[id].v.peers == |st.0.nodes|
  }

  ghost predicate CrossInvar<Value(!new), Sig>(st: (LeftC.State<Value, Sig>, RightC.State<Option.T<Value>, Sig>)) {
    CrossInvarPeers(st)
  }

  ghost function CrossNodeInvar<Value(!new), Sig>(leader0: nat) : Impl.Node -> bool {
    (node: Impl.Node) =>
      && (node.0.leader0 == leader0)
      && (node.1.0.0.claim.Some? ==> node.0.proposal == node.1.0.0.claim)
      && (node.0.proposal.None? ==> node.1.0.0.claim.None?)
      && (node.0.proposal.Some? ==> (node.0.proposal == node.1.0.0.claim) || node.1.0.0.phase.Late?)
  }

  lemma NodeSoundnessInit<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, leader0: nat, duration0: nat, nodes: seq<Option.T<Impl.Node>>, i: nat)
    ensures 
      var lblr := Concrete.DecomposeLabeler(sign, delay, leader0, duration0);
      var prog := API2.Program(Impl.Coupling(leader0, duration0), lblr.v.interface);
      NodeInvar.InitAt(prog.init, CrossNodeInvar(leader0), nodes, i)
  {
    reveal API2.SplitNodes0();
    reveal API2.SplitNodes1();

    var lblr := Concrete.DecomposeLabeler(sign, delay, leader0, duration0);
    var prog := API2.Program(Impl.Coupling(leader0, duration0), lblr.v.interface);

    if prog.init(nodes) && i < |nodes| && nodes[i].Some? {
      var nodes0 := API2.SplitNodes0(nodes);
      var nodes1 := API2.SplitNodes1(nodes);
      var nodes10 := API2.SplitNodes0(nodes1);
      var nodes100 := API2.SplitNodes0(nodes10);

      assert ProposalImplementation.Init(leader0)(nodes0);
      assert ByzantineEphemeralVotingRoundImplementation.Init(duration0)(nodes100);

      reveal ImplLeft.NodeConfigAt();
      reveal ImplLeft.NodeConfig();

      reveal ByzantineEphemeralVotingRoundImplementation.NodeConfigAt();
      reveal ByzantineEphemeralVotingRoundImplementation.NodeConfig();

      assert ProposalImplementation.NodeConfigAtView(nodes0, leader0, i, nodes0[i].v.view);
      assert ByzantineEphemeralVotingRoundImplementation.NodeConfigAtView(|nodes100|, duration0, nodes100[i].v, nodes100[i].v.view);

      assert CrossNodeInvar(leader0)(nodes[i].v);
    }
  }

  lemma NodeSoundnessNext<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, leader0: nat, duration0: nat, node: Impl.Node, recv: API.Receive<Impl.Message, Impl.Argument, Sig>)
    ensures
      var lblr := Concrete.DecomposeLabeler(sign, delay, leader0, duration0);
      var prog := API2.Program(Impl.Coupling(leader0, duration0), lblr.v.interface);
      NodeInvar.NextAt(prog.run, CrossNodeInvar(leader0), node, recv)
  {
  }

  lemma NodeSoundness<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, leader0: nat, duration0: nat)
    ensures
      var lblr := Concrete.DecomposeLabeler(sign, delay, leader0, duration0);
      var prog := API2.Program(Impl.Coupling(leader0, duration0), lblr.v.interface);
      NodeInvar.Refines(prog.init, prog.run, CrossNodeInvar(leader0))
  {
    var lblr := Concrete.DecomposeLabeler(sign, delay, leader0, duration0);
    var prog := API2.Program(Impl.Coupling(leader0, duration0), lblr.v.interface);
    forall nodes, i
      ensures NodeInvar.InitAt(prog.init, CrossNodeInvar(leader0), nodes, i)
    {
      NodeSoundnessInit(sign, delay, leader0, duration0, nodes, i);
    }
    assert NodeInvar.Init(prog.init, CrossNodeInvar(leader0)) by { reveal NodeInvar.Init(); }
    forall node, recv
      ensures NodeInvar.NextAt(prog.run, CrossNodeInvar(leader0), node, recv)
    {
      NodeSoundnessNext(sign, delay, leader0, duration0, node, recv);
    }
    assert NodeInvar.Next(prog.run, CrossNodeInvar(leader0)) by { reveal NodeInvar.Next(); }
  }

  lemma Soundness<Value(!new), Sig(!new,00), Carrier(!new), A(!new)>(sign: Concrete.Signer, delay: nat, leader0: nat, duration0: nat)
    requires LeftPkg.Sound<Value, Sig, Carrier, A>(Monolith.Sign0(sign), delay, leader0)
    requires RightPkg.Sound<Option.T<Value>, Sig, Carrier, A>(Monolith.Sign1(sign), delay, duration0)
    ensures Pkg.Sound<Value, Sig, Carrier, Copair.T<A, A>>(sign, delay, leader0, duration0)
  {
    var rspec := Concrete.Composite(sign, delay, leader0, duration0);

    var cspec := Ref12.CSpec(sign, delay, leader0, duration0);
    var aspec := Abstract.New<Value>(delay, leader0, duration0);

    var cspec0 := LeftC.New(Monolith.Sign0(sign), delay, leader0);
    var aspec0 := LeftA.New<Value>(delay, leader0);

    var cspec1 := RightC.Composite(Monolith.Sign1(sign), delay, duration0);
    var aspec1 := RightA.New(delay, duration0);

    Decomposes<Value, Sig, Carrier>(sign, delay, leader0, duration0);
    assert Parallel2.RefinesT(delay, sign, Impl.Coupling(leader0, duration0), Concrete.DecomposeLabeler(sign, delay, leader0, duration0), Ref12.Merge, Fn.Identity<Carrier>);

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
      && LeftPkg.Init(Monolith.Sign0(sign), delay, leader0, ref01a.interp.st)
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

    Strength.Weakening(ref01m, Pair.Spec(cspec0, cspec1), Pair.Spec(aspec0, aspec1), cspec.init, cspec.invar);
    assert Inductive.Refines(ref01m, cspec, Pair.Spec(aspec0, aspec1));

    var lblr := Concrete.DecomposeLabeler(sign, delay, leader0, duration0);
    var prog := API2.Program(Impl.Coupling(leader0, duration0), lblr.v.interface);
    NodeSoundness(sign, delay, leader0, duration0);
    NodeInvar2.Lift(Impl.Coupling(leader0, duration0), CrossNodeInvar(leader0), delay, sign, lblr, Ref12.Merge);
    var refid := Inductive.IdentityRefinementT(Fn.Identity<()>).(invar := NodeInvar2.Seq(CrossNodeInvar(leader0)));
    var cspec' := cspec.(invar := NodeInvar2.Attach(cspec.invar, CrossNodeInvar(leader0)));
    assert Inductive.Refines(refid, cspec, cspec');

    var pinvar := st => ref01m.invar(st) && CrossInvar(st) && NodeInvar2.Seq(CrossNodeInvar(leader0))(st);
    var ref01 := ref01m.(invar := pinvar);
    assert Inductive.Refines(ref01, cspec, Pair.Spec(aspec0, aspec1)) by {
      forall st | Ref12.CSpec(sign, delay, leader0, duration0).init(st)
        ensures CrossInvar(st)
        ensures NodeInvar2.Seq(CrossNodeInvar(leader0))(st)
      {
        assert Inductive.RefinesInit(Inductive.SafeCore(refid), cspec, cspec', st) by { reveal Inductive.Refines(); }
        CrossInvarInit(sign, delay, leader0, duration0, st);
      }
      forall st, trans | CrossInvar(st) && NodeInvar2.Seq(CrossNodeInvar(leader0))(st) && Ref12.CSpec(sign, delay, leader0, duration0).invar(st, trans) && ref01m.invar(Ref12.CSpec(sign, delay, leader0, duration0).next(st, trans))
        ensures NodeInvar2.Seq(CrossNodeInvar(leader0))(Ref12.CSpec(sign, delay, leader0, duration0).next(st, trans))
        ensures CrossInvar(Ref12.CSpec(sign, delay, leader0, duration0).next(st, trans))
        ensures ref01m.invar(Ref12.CSpec(sign, delay, leader0, duration0).next(st, trans))
      {
        assert Inductive.RefinesLocal(Inductive.SafeCore(refid), cspec, cspec', st, trans) by { reveal Inductive.Refines(); }

        assert Inductive.SafeCore(refid).invar(st);
        assert cspec.invar(st, trans);
        assert Inductive.SafeCore(refid).invar(cspec.next(st, trans));
        assert Inductive.RefinesLocal(Inductive.SafeCore(refid), cspec, cspec', st, trans) by { reveal Inductive.Refines(); }
        CrossInvarNext(sign, delay, leader0, duration0, st, trans);
      }
      Strength.Invar(ref01m, cspec, Pair.Spec(aspec0, aspec1), ref01.invar);
    }

    Strengthen(sign, delay, leader0, duration0, ref01m, ref01a.interp.st, ref01b.interp.st);
    assert Inductive.Refines(ref01, cspec, aspec);

    var refx1 := Inductive.Compose(refx0, ref01);
    Inductive.Transitivity(refx0, ref01, rspec, cspec, aspec);
    assert Inductive.Refines(refx1, rspec, aspec);

    var ref := refx1.(interp := refx1.interp.(trans := Pkg.Interpret));
    reveal Fn.Equiv();
    Inductive.Congruence(refx1, ref, rspec, aspec);
    assert Inductive.Refines(ref, rspec, aspec);

    assert Parallel2.SplitStateEquiv(refx0.interp.st);
    SoundnessInit(sign, delay, leader0, duration0, ref.interp.st, refx0.interp.st, ref01a.interp.st, ref01b.interp.st);
  }
}

module GradecastQuorumTopLevel {
  import Copair
  import Fn = Function

  import Inductive = SimpleInductive
  import Order

  import Shared = SharedCode

  import Concrete = ConcreteGradecast
  import Abstract = GradecastQuorum

  import Layer = PreGradecast
  import Top = RefineToGradecastQuorum

  import PrivatePkg = PreGradecastPackage
  import Pkg = GradecastPackage

  lemma Soundness<Value(!new), Sig(!new,00), Carrier(!new), A(!new)>(sign: Concrete.Signer, delay: nat, leader0: nat, duration0: nat)
    requires PrivatePkg.Sound<Value, Sig, Carrier, A>(sign, delay, leader0, duration0)
    ensures Pkg.Sound<Value, Sig, Carrier, (nat, nat, A)>(sign, delay, leader0, duration0)
  {
    var cspec := Concrete.Composite(sign, delay, leader0, duration0);
    var aspec := Abstract.New(delay, leader0, duration0);
    var lessf: Order.T<Carrier> -> Order.T<A> :| true;

    var ref: Inductive.Refinement :|
      && (ref.lessf == lessf || true)
      && Inductive.Refines(ref, cspec, Layer.New(delay, leader0, duration0))
      && PrivatePkg.Init(sign, delay, leader0, duration0, ref.interp.st)
      && ref.interp.trans == PrivatePkg.Interpret;

    Top.Soundness<Value, A>(delay, leader0, duration0);
    var ref' := Top.New<Value, A>(delay);
    assert Inductive.Refines(ref', Layer.New(delay, leader0, duration0), aspec);

    Inductive.Transitivity(ref, ref', cspec, Layer.New(delay, leader0, duration0), aspec);
    var refm := Inductive.Compose(ref, ref');
    assert Inductive.Refines(refm, cspec, aspec);

    var refq: Pkg.Refinement<Value, Sig, Carrier, (nat, nat, A)> := refm.(interp := refm.interp.(trans := Pkg.Interpret));
    reveal Fn.Equiv();
    Inductive.Congruence(refm, refq, cspec, aspec);
    assert Inductive.Refines(refq, cspec, aspec);

    assert Pkg.Init(sign, delay, leader0, duration0, refq.interp.st) by {
      reveal PrivatePkg.Init();
      reveal Pkg.Init();
      reveal Top.InterpretNodes();
      reveal Shared.MatchSome();
      reveal PrivatePkg.ComputeView();
      reveal Pkg.ComputeView();

      forall st, ast | Concrete.New(sign, delay, leader0, duration0).init(st) && ast == refq.interp.st(st)
        ensures Pkg.MatchSome(st, ast)
        ensures ast.view == Pkg.ComputeView(st.nodes)
      {
        var astx := ref.interp.st(st);
        assert PrivatePkg.MatchSome(st, astx);
        assert ast == Top.InterpretState(astx);
        assert Pkg.MatchSome(st, ast);
        assert ref.interp.st(st).0.view == PrivatePkg.ComputeView(st.nodes);
      }
    }

    var lessfq: Order.T<Carrier> -> Order.T<(nat, nat, A)> := refq.lessf;
    assert 
      && (refq.lessf == lessfq || true)
      && Inductive.Refines(refq, cspec, Abstract.New(delay, leader0, duration0))
      && Pkg.Init(sign, delay, leader0, duration0, refq.interp.st)
      && refq.interp.trans == Pkg.Interpret;
    assert Pkg.SoundRefinement<Value, Sig, Carrier, (nat, nat, A)>(sign, delay, leader0, duration0, refq);
  }
}
