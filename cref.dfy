include "std.dfy"
include "api.dfy"
include "net.dfy"
include "net2.dfy"
include "spec.dfy"
include "pbft.dfy"
include "label.dfy"
include "principle.dfy"

include "cref.h.dfy"

include "eref.h.dfy"
include "lref.h.dfy"

module ParallelCompoundPollRefinement {
  import Fn = Function
  import Copair
  import Option
  import Seq

  import Quorum
  import Partition

  import Concrete = ConcreteCompoundPoll

  import Left = ConcreteEphemeralPoll
  import Right = ConcreteLatentPoll

  import LeftA = EphemeralQuorum

  import Monolith = DecoratedNet2Monolith
  import Parallel = DecoratedNet2Parallel

  import BaseSpec = SimpleSpec
  import Inductive = SimpleInductive
  import Pair = SpecPair
  import Strength = SpecStrength
  import Order

  import MSpec = ConcreteLatentPollWithRegister

  import API
  import Impl = ByzantineCompoundVotingRoundImplementation
  import ImplLeft = ByzantineEphemeralVotingRoundImplementation
  import ImplRight = ByzantineLatentVotingRoundImplementation

  import LeftPkg = EphemeralPollPackage
  import RightPkg = CompoundPollPackage

  import Net = Network
  import NetH = NetworkHelper
  import NetS = SimpleNetwork
  import NetD = DecoratedNetwork
  import Net2T = HelperNet2ProductReimplement

  import Shared = SharedCode

  type Signer<!Value, !Sig> = Concrete.Signer

  function Merge(trans: (Left.Transition, Right.Transition)) : Concrete.Transition {
    if trans.0.Noop? && trans.1.Noop? then
      Concrete.Noop(dest := trans.0.dest)
    else if trans.0.Stabilize? then
      Concrete.Stabilize
    else if trans.0.Tick? then
      Concrete.Tick
    else if trans.1.Timeout? then
      var meta1 := if trans.1.meta.Some? then Option.Some(Copair.I1(trans.1.meta.v)) else Option.None;
      Concrete.Timeout(dest := trans.0.dest, time := trans.1.time, meta := meta1)
    else if trans.0.Fault? then
      Concrete.Fault(dest := trans.0.dest, tx := API.Transmit(dest := trans.0.tx.dest, msg := Copair.I0(trans.0.tx.msg)))
    else if trans.1.Fault? then
      Concrete.Fault(dest := trans.0.dest, tx := API.Transmit(dest := trans.1.tx.dest, msg := Copair.I1(trans.1.tx.msg)))
    else if trans.0.Message? then
      var meta0 := if trans.0.meta.Some? then Option.Some(Copair.I0(trans.0.meta.v)) else Option.None;
      Concrete.Message(dest := trans.0.dest, created := trans.0.created, src := trans.0.src, msg := Copair.I0(trans.0.msg), presig := trans.0.presig, meta := meta0)
    else if trans.1.Message? then
      var meta1 := if trans.1.meta.Some? then Option.Some(Copair.I1(trans.1.meta.v)) else Option.None;
      Concrete.Message(dest := trans.1.dest, created := trans.1.created, src := trans.1.src, msg := Copair.I1(trans.1.msg), presig := trans.1.presig, meta := meta1)
    else if trans.0.Call? && !trans.0.arg.EarlyTimeout? && ((trans.1.Call? && trans.1.arg.Start?) || trans.0.arg.Claim?) then
      var meta0 := if trans.0.meta.Some? then Option.Some(Copair.I0(trans.0.meta.v)) else Option.None;
      var arg := if trans.1.Call? && trans.1.arg.Start? then Impl.Start(trans.1.arg.prev) else Impl.Claim(trans.0.arg.val);
      Concrete.Call(dest := trans.0.dest, arg := arg, meta := meta0)
    else
      Concrete.Noop(0)
  }

  ghost function CSpec<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, duration0: nat) : BaseSpec.T<(Left.State, Right.State), (Left.Transition, Right.Transition), Copair.T<Left.Task, Right.Task>> {
    Parallel.Spec(delay, sign, Impl.Coupling(duration0), Left.Labeler(Monolith.Sign0(sign), delay, duration0), Right.Labeler(Monolith.Sign1(sign), delay, duration0), Concrete.Base, Concrete.Localize, Merge)
  }

  ghost predicate LeftMatchSome(st: Left.State, ast: LeftA.State) {
    Shared.MatchSome(st.nodes, ast.nodes)
  }

  ghost predicate LRefines<Value(!new), Sig(!new,00), ConcreteCarrier(!new), AbstractCarrier(!new)>(sign: Signer, delay: nat, duration0: nat) {
    exists ref: Inductive.Refinement :: 
      var lessf: Order.T<ConcreteCarrier> -> Order.T<AbstractCarrier> :| true;
      && (ref.lessf == lessf || true)
      && Inductive.Refines(ref, Left.New(Monolith.Sign0(sign), delay, duration0), LeftA.New(delay, duration0))
      && (forall st, ast | Left.New(Monolith.Sign0(sign), delay, duration0).init(st) && ast == ref.interp.st(st) :: LeftMatchSome(st, ast))
      && ref.interp.trans == LeftPkg.Interpret
  }

  ghost function Refinement1<Value(!new), Sig(!new,00)>(trans: (Left.Transition, Right.Transition)) : (LeftA.Transition, Right.Transition) {
    (LeftPkg.Interpret(trans.0), trans.1)
  }

  ghost predicate {:opaque} LeftPkgInit<Value(!new), Sig(!new,00)>(sign: Left.Signer, delay: nat, duration0: nat, lst: ((Left.State, Right.State)) -> (LeftA.State, Right.State)) {
    forall st: (Left.State, Right.State), ast: (LeftA.State, Right.State) | Left.New(sign, delay, duration0).init(st.0) && ast == lst(st) ::
      && LeftMatchSome(st.0, ast.0)
      && LeftPkg.PreserveView(st.0, ast.0)
      && st.1 == ast.1
  }

  ghost predicate MRefines<Value(!new), Sig(!new,00), ConcreteCarrier(!new), AbstractCarrier(!new)>(sign: Signer, delay: nat, duration0: nat) {
    exists ref: Inductive.Refinement :: 
      var lessf: Order.T<ConcreteCarrier> -> Order.T<AbstractCarrier> :| true;
      && (ref.lessf == lessf || true)
      && Inductive.Refines(ref, CSpec(sign, delay, duration0), MSpec.New(Monolith.Sign1(sign), delay, duration0))
      && LeftPkgInit(Monolith.Sign0(sign), delay, duration0, ref.interp.st)
      && ref.interp.trans == Refinement1
  }

  ghost predicate {:opaque} LeftMessagesMatchClaims<Value(!new), Sig(!new,00)>(st: Left.State) {
    forall i: nat, val: Value | Net.Honest(st, i) && Net.PendingSource(st.sched.pendingm, i, ImplLeft.Message(val)) :: st.nodes[i].v.claim == Option.Some(val)
  }

  lemma ProofPendingSource<Value(!new), Sig(!new,00)>(st: (Left.State, Right.State), evt: Net.MessageEvent<Copair.T<Left.Message, Right.Message>>, src: nat)
    requires evt in Net2T.MergeMessages(st.0.sched.pendingm, st.1.sched.pendingm)
    requires evt.msg.I1?
    requires evt.msg.1.slot.AuthEntry?
    requires src < |evt.msg.1.slot.proof|
    requires evt.msg.1.slot.proof[src].Some?
    requires NetH.PendingAuth(Impl.Auth, Net2T.MergeMessages(st.0.sched.pendingm, st.1.sched.pendingm), evt)
    ensures Net.PendingSource(Net2T.MergeMessages(st.0.sched.pendingm, st.1.sched.pendingm), src, Copair.I0(ImplLeft.Message(evt.msg.1.slot.val)))
  {
    reveal Net2T.MergeMessages0();
    reveal Net2T.MergeMessages1();

    var subs := Impl.Auth(evt.msg);

    var proof := evt.msg.1.slot.proof;
    var msg := Copair.I0(ImplLeft.Message(evt.msg.1.slot.val));
    var all:seq<(nat, Impl.Message, Option.T<Sig>)> := seq(|proof|, (i:nat) requires i < |proof| => (i, msg, proof[i]));
    var select := (x:(nat, Impl.Message, Option.T<Sig>)) => x.0 < |proof| && proof[x.0].Some?;
    var pick := Impl.SeqFilter(select, all);
    assert subs == seq(|pick|, (i:nat) requires i < |pick| => assert pick[i] in pick && pick[i].2.Some?; (pick[i].0, pick[i].1, pick[i].2.v));

    assert all[src] == (src, msg, proof[src]);
    assert all[src] in all;
    assert select(all[src]);
    assert all[src] in pick;
    var k: nat :| k < |subs| && all[src] == pick[k];

    assert subs[k] == (pick[k].0, pick[k].1, pick[k].2.v);

    reveal NetH.PendingAuth();
    assert Net.PendingSource(Net2T.MergeMessages(st.0.sched.pendingm, st.1.sched.pendingm), subs[k].0, subs[k].1);
  }

  ghost predicate {:opaque} NodeReportsInvar(st: Right.State) {
    forall dest: nat | Net.Honest(st, dest) :: |st.nodes[dest].v.cert.reports| == |st.nodes|
  }

  ghost predicate {:opaque} PhaseEqInvar(st: (Left.State, Right.State)) {
    forall i: nat | Net.Honest(st.0, i) && Net.Honest(st.1, i) :: 
      && (st.0.nodes[i].v.phase == st.1.nodes[i].v.phase)
      && (|st.0.nodes[i].v.votes| == |st.1.nodes[i].v.cert.reports|)
      && (st.0.nodes[i].v.view == st.1.nodes[i].v.view)
      && (st.0.nodes[i].v.duration0 == st.1.nodes[i].v.duration0)
  }

  predicate ValidProofInCertAt(cert: Shared.ViewCert, k: nat) {
    && k < |cert.reports|
    && cert.reports[k].Some?
    && cert.reports[k].v.ReportEntry?
    && |cert.reports[k].v.proof| == |cert.reports|
    && Shared.CheckProof(cert.reports[k].v.proof)
  }

  predicate {:opaque} ValidProofInCert(st: Right.State, cert: Shared.ViewCert, id: nat) {
    exists k: nat, mevt ::
      && k < |cert.reports|
      && ValidProofInCertAt(cert, k)
      && cert.val.Some?
      && mevt in st.sched.donem
      && mevt.dest == id
      && mevt.src == k
      && mevt.msg.slot == Shared.AuthEntry(cert.val.v, cert.reports[k].v.proof)
  }

  predicate NodeCertValInvar(st: Right.State, node: ImplRight.Node, id: nat) {
    node.cert.val.Some? ==> ValidProofInCert(st, node.cert, id)
  }

  predicate {:opaque} NodesCertValInvar(st: Right.State) {
    forall id: nat | id < |st.nodes| && st.nodes[id].Some? :: NodeCertValInvar(st, st.nodes[id].v, id)
  }

  predicate {:opaque} AllDonePending(st: Right.State) {
    forall mevt | mevt in st.sched.donem :: mevt in st.sched.pendingm
  }

  ghost predicate CrossInvar<Value(!new), Sig(!new,00)>(st: (Left.State, Right.State)) {
    var honest := Shared.MapSome(st.0.nodes);

    && (|st.0.nodes| == |st.1.nodes|)
    && Parallel.HonestNodesMatch(st.0.nodes, st.1.nodes)
    && Quorum.Supermajority(|honest|, Partition.Count(honest))

    && PhaseEqInvar(st)
    && NodeReportsInvar(st.1)
    && LeftMessagesMatchClaims(st.0)
    && NodesCertValInvar(st.1)
    && AllDonePending(st.1)
  }

  lemma CertRegAgree<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, duration0: nat, st: (Left.State, Right.State), trans: (Left.Transition, Right.Transition), mevt: Net.MessageEvent<ImplRight.Message<Value, Sig>>)
    requires CrossInvar(st)
    requires CSpec(sign, delay, duration0).invar(st, trans)
    requires trans.0.Call? || trans.0.Noop?
    requires Net.Honest(st.1, mevt.dest)
    requires mevt in st.1.sched.pendingm
    requires mevt.msg.slot.AuthEntry?
    requires |mevt.msg.slot.proof| == |st.1.nodes|
    requires Shared.CheckProof(mevt.msg.slot.proof)
    ensures trans.0.Call? ==> !(LeftPkg.Interpret(trans.0).Decide? && LeftPkg.Interpret(trans.0).decision.Failed?)
    ensures LeftPkg.Interpret(trans.0).Noop? || LeftPkg.Interpret(trans.0).Timeout? ==> LeftPkg.Interpret(trans.0).reg.Some? && (mevt.msg.slot.val == LeftPkg.Interpret(trans.0).reg.v)
  {
    CrossInvarNext(sign, delay, duration0, st, trans);
    var st' := CSpec(sign, delay, duration0).next(st, trans);
    var atrans := Refinement1(trans);

      var pendingm := Net2T.MergeMessages(st.0.sched.pendingm, st.1.sched.pendingm);
      assert Parallel.MessagesPendingAuth(Impl.Auth, st);
      assert NetH.MessagesPendingAuth(Impl.Auth, pendingm);

      var mevt1 := Net.MessageEvent(mevt.created, mevt.dest, mevt.src, Copair.I1(mevt.msg));
      assert mevt1 in pendingm by {
        reveal Net2T.MergeMessages0();
        reveal Net2T.MergeMessages1();
      }
      assert NetH.PendingAuth(Impl.Auth, pendingm, mevt1) by { reveal NetH.MessagesPendingAuth(); }

      assert |st.1.nodes[mevt.dest].v.cert.reports| == |st.1.nodes| by {
        reveal NodeReportsInvar();
      }
      assert |mevt.msg.slot.proof| == |st.1.nodes|;
      assert |st.0.nodes| == |st.1.nodes|;

      assert Shared.CheckProof(mevt.msg.slot.proof);

      var honest := Shared.MapSome(st.0.nodes);
      assert Quorum.Supermajority(|honest|, Partition.Count(honest));

      var part := Shared.ProofPartition(mevt.msg.slot.proof);
      assert Quorum.Supermajority(|part|, Partition.Count(part));

      var hp := Partition.And(honest, part);

      assert Quorum.Majority(Partition.Count(honest), Partition.Count(hp)) by {
        Partition.SubAllN(honest);
        Partition.SubAllN(part);
        Partition.Multiply(honest, part, Partition.AllN(|honest|));
        Partition.AndSub(honest, part);
        Partition.Negate(hp, honest);
        Partition.Negate(hp, part);
      }

      assert LeftMessagesMatchClaims(st.0);

      forall i: nat | i < |mevt.msg.slot.proof| && hp[i]
        ensures Net.Honest(st.0, i)
        ensures st.0.nodes[i].v.claim == Option.Some(mevt.msg.slot.val)
      {
        assert honest[i] by { reveal Partition.And(); }
        assert part[i] by { reveal Partition.And(); }
        assert Net.Honest(st.0, i);

        var msg0 := ImplLeft.Message(mevt.msg.slot.val);
        assert Net.PendingSource(pendingm, i, Copair.I0(msg0)) by {
          reveal Shared.ProofPartition();
          ProofPendingSource(st, mevt1, i);
        }
        assert Net.PendingSource(st.0.sched.pendingm, i, msg0) by {
          var evt :| Net.EventWithMessageFromSource(evt, pendingm, i, Copair.I0(msg0));

          reveal Net2T.MergeMessages0();
          reveal Net2T.MergeMessages1();

          var evt0 := Net.MessageEvent(created := evt.created, dest := evt.dest, src := evt.src, msg := msg0);
          assert Net.EventWithMessageFromSource(evt0, st.0.sched.pendingm, i, msg0);
        }
        reveal LeftMessagesMatchClaims();
      }

      var eqv := Left.MapEqVal(st.0.nodes, mevt.msg.slot.val);
      assert Partition.Sub(hp, eqv) by {
        reveal Partition.SubOver();
        reveal Left.MapEqVal();
      }

      Partition.LessEq(hp, eqv);
      assert Quorum.Majority(Partition.Count(honest), Partition.Count(eqv));

      Partition.Count1(eqv);
      var k: nat :| k < |eqv| && eqv[k];

      assert Left.QuorumMatcher(st.0.nodes, k) by { reveal Left.MapEqVal(); }
      var matches := Left.QuorumMatches(st.0.nodes);
      assert matches[k] by { reveal Left.QuorumMatches(); }
      Seq.FindFirstTrueAt(matches, k);

      var id := Seq.Find(matches);
      assert id < |st.0.nodes|;
      assert matches[id];
      assert Left.QuorumMatcher(st.0.nodes, id) by { reveal Left.QuorumMatches(); }

      if trans.0.Call? && atrans.0.Decide? && atrans.0.decision.Failed? {
        assert trans.0.arg.EarlyTimeout?;
        assert trans.0.hasq;

        var nvpart' := Left.MapTimedOut(st'.0.nodes);
        var honest' := Shared.MapSome(st'.0.nodes);

        assert Quorum.Majority(Partition.Count(honest'), Partition.Count(nvpart'));

        assert honest == honest';

        var eqv' := Left.MapEqVal(st'.0.nodes, mevt.msg.slot.val);
        assert Partition.Sub(eqv, eqv') by {
          reveal Partition.SubOver();
          reveal Left.MapEqVal();
        }
        Partition.LessEq(eqv, eqv');
        assert Quorum.Majority(Partition.Count(honest'), Partition.Count(eqv'));

        assert Partition.Sub(eqv', honest') by {
          reveal Partition.SubOver();
          reveal Left.MapEqVal();
        }

        Partition.Negate(eqv', honest');
        assert Partition.Sub(nvpart', Partition.Compl(eqv', honest')) by {
          reveal Partition.Compl();
          reveal Partition.SubOver();
          reveal Left.MapEqVal();
          reveal Left.MapTimedOut();
        }
        Partition.LessEq(nvpart', Partition.Compl(eqv', honest'));

        assert false;
      }

      if atrans.0.Noop? || atrans.0.Timeout? {
        assert atrans.0.reg == Left.QuorumClaim(st.0.nodes);
        assert atrans.0.reg.Some? by { reveal Left.QuorumMatches(); }

        if mevt.msg.slot.val != atrans.0.reg.v {
          var eqq := Left.MapEqVal(st.0.nodes, atrans.0.reg.v);
          assert Quorum.Majority(Partition.Count(honest), Partition.Count(eqq));

          assert Partition.Sub(eqq, honest) by {
            reveal Partition.SubOver();
            reveal Left.MapEqVal();
          }
          Partition.Negate(eqq, honest);

          assert Partition.Sub(eqv, Partition.Compl(eqq, honest)) by {
            reveal Left.MapEqVal();
            reveal Partition.Compl();
            reveal Partition.SubOver();
          }

          Partition.LessEq(eqv, Partition.Compl(eqq, honest));

          assert false;
        }

        assert (mevt.msg.slot.val == atrans.0.reg.v);
      }
  }

  lemma AllDonePendingFor(st: Right.State, mevt: Net.MessageEvent<ImplRight.Message>)
    requires AllDonePending(st)
    requires mevt in st.sched.donem
    ensures mevt in st.sched.pendingm
  {
    reveal AllDonePending();
  }

  lemma MTransInvar<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, duration0: nat, st: (Left.State, Right.State), trans: (Left.Transition, Right.Transition))
    requires CrossInvar(st)
    requires CSpec(sign, delay, duration0).invar(st, trans)
    ensures MSpec.TransInvar(Refinement1(trans))
  {
    CrossInvarNext(sign, delay, duration0, st, trans);

    var atrans := Refinement1(trans);

    var st' := CSpec(sign, delay, duration0).next(st, trans);

    if atrans.1.Message? && atrans.1.meta.Some? && atrans.1.meta.v.Receive? && atrans.1.meta.v.cert.Some? && atrans.1.meta.v.cert.v.val.Some? {
      assert atrans.1 == trans.1;

      var cert := atrans.1.meta.v.cert.v;
      var certval := cert.val.v;
      assert Shared.CheckViewCertNoProofs(cert);
      assert cert == st'.1.nodes[trans.1.dest].v.cert;

      assert NodesCertValInvar(st'.1);

      assert NodeCertValInvar(st'.1, st'.1.nodes[trans.1.dest].v, trans.1.dest) by {
        reveal NodesCertValInvar();
      }
      assert exists k: nat, mevt :: ValidProofInCertAt(cert, k) && cert.val.Some? && mevt in st'.1.sched.donem && mevt.dest == trans.1.dest && mevt.src == k && mevt.msg.slot == Shared.AuthEntry(cert.val.v, cert.reports[k].v.proof) by {
        reveal ValidProofInCert();
      }
      var k: nat, mevt :| ValidProofInCertAt(cert, k) && cert.val.Some? && mevt in st'.1.sched.donem && mevt.dest == trans.1.dest && mevt.src == k && mevt.msg.slot == Shared.AuthEntry(cert.val.v, cert.reports[k].v.proof);
      var sigk := cert.reports[k].v.sig;
      var proofk := cert.reports[k].v.proof;

      var msg := ImplRight.Message(Shared.AuthEntry(certval, proofk));

      assert |st'.1.nodes[trans.1.dest].v.cert.reports| == |st'.1.nodes| by {
        reveal NodeReportsInvar();
      }
      assert |st.1.nodes| == |st'.1.nodes|;
      assert |st'.1.nodes[trans.1.dest].v.cert.reports| == |cert.reports|;
      assert |cert.reports| == |cert.reports[k].v.proof|;
      assert |cert.reports[k].v.proof| == |proofk|;
      assert |proofk| == |msg.slot.proof|;
      assert |mevt.msg.slot.proof| == |msg.slot.proof|;

      assert mevt in st'.1.sched.donem;

      if mevt in st.1.sched.donem {
        AllDonePendingFor(st.1, mevt);
        assert mevt in st.1.sched.pendingm;
      } else {
        assert trans.1.Message?;
        assert mevt in st.1.sched.pendingm;
      }

      assert trans.0.Call? || trans.0.Noop?;

      CertRegAgree(sign, delay, duration0, st, trans, mevt);

      assert !atrans.0.Decide? && (atrans.1.meta.v.cert.v.val == atrans.0.reg);
    }

    if atrans.0.Decide? && atrans.0.decision.Failed? {
      assert (trans.1.Timeout?) || (trans.1.Message?);
      assert trans.0.Call? || trans.0.Timeout?;
      assert (trans.0.Call? && trans.0.arg.EarlyTimeout? && trans.0.hasq) || (trans.0.Timeout? && trans.0.hasq);

      assert trans.0.hasq;
      var lhonest := Shared.MapSome(st'.0.nodes);
      var nvpart := Left.MapTimedOut(st'.0.nodes);

      var rhonest := Shared.MapSome(st'.1.nodes);
      var timeouts := Right.MapTimedOut(st'.1.nodes);

      assert lhonest == rhonest by {
        reveal Parallel.HonestNodesMatch();
      }
      assert Partition.Sub(nvpart, timeouts) by {
        forall i: nat | i < |nvpart| && nvpart[i]
          ensures timeouts[i]
        {
          assert Left.NoVote(st'.0.nodes, i) by {
            reveal Left.MapTimedOut();
          }
          assert lhonest[i];
          assert rhonest[i];
          assert (st'.0.nodes[i].v.phase == st'.1.nodes[i].v.phase) by {
            reveal PhaseEqInvar();
          }
          reveal Right.MapTimedOut();
        }
        reveal Partition.SubOver();
      }
      Partition.LessEq(nvpart, timeouts);
    }

    if (trans.1.Message? && !trans.1.openm) {
      assert trans.0.Call? || trans.0.Noop?;

      assert Shared.MapSome(st.1.nodes) == Shared.MapSome(st'.1.nodes);
      assert Right.InterpretOpen(st.1.nodes) != Right.InterpretOpen(st'.1.nodes);
      reveal Right.MapTimedOut();
      if Right.MapTimedOut(st.1.nodes) == Right.MapTimedOut(st'.1.nodes) {
        assert false;
      }

      assert trans.0.arg.EarlyTimeout?;
      assert (atrans.0.Decide? && atrans.0.decision.Failed?) || (atrans.0.Timeout? && atrans.0.deadline.None?);
    }

    if trans.1.Timeout? && trans.1.openq {
      var lhonest' := Shared.MapSome(st'.0.nodes);
      var rhonest' := Shared.MapSome(st'.1.nodes);

      assert lhonest' == rhonest' by {
        reveal Parallel.HonestNodesMatch();
      }

      assert trans.0.Timeout?;
      if atrans.0.Timeout? {
        var timeouts := Right.MapTimedOut(st'.1.nodes);
        Partition.Count1(timeouts);
        var i: nat :| i < |timeouts| && timeouts[i];
        assert lhonest'[i] == rhonest'[i];
        reveal Right.MapTimedOut();
        assert st'.1.nodes[i].v.phase.Late?;
        assert st'.0.nodes[i].v.phase.Late? by {
          reveal PhaseEqInvar();
        }
        reveal Left.NoNodesLate();
        assert !Left.Unblocked(st'.0.nodes);
        assert atrans.0.deadline.None?;
      }
      assert (atrans.0.Decide? && atrans.0.decision.Failed?) || (atrans.0.Timeout? && atrans.0.deadline.None?);
    }

    if (trans.1.Message? && !trans.1.openm) || (trans.1.Timeout? && trans.1.openq) {
      assert (atrans.0.Decide? && atrans.0.decision.Failed?) || (atrans.0.Timeout? && atrans.0.deadline.None?);
    }

    if atrans.0.Decide? && atrans.0.decision.Failed? {
      var lhonest' := Shared.MapSome(st'.0.nodes);
      var rhonest' := Shared.MapSome(st'.1.nodes);
      var ltimeout' := Left.MapTimedOut(st'.0.nodes);
      var rtimeout' := Right.MapTimedOut(st'.1.nodes);
      var rnvpart' := Right.MapNullVote(st'.1.nodes);

      assert Quorum.Majority(Partition.Count(lhonest'), Partition.Count(ltimeout'));

      assert Parallel.HonestNodesMatch(st'.0.nodes, st'.1.nodes);
      assert lhonest' == rhonest' by {
        reveal Parallel.HonestNodesMatch();
      }
      assert PhaseEqInvar(st');
      assert Partition.Sub(Left.MapTimedOut(st'.0.nodes), Right.MapTimedOut(st'.1.nodes)) by {
        reveal Left.MapTimedOut();
        reveal Right.MapTimedOut();
        reveal PhaseEqInvar();

        var left := Left.MapTimedOut(st'.0.nodes);
        var right := Right.MapTimedOut(st'.1.nodes);

        forall i: nat | i < |left| && left[i]
          ensures right[i]
        {
          assert lhonest'[i];
          assert rhonest'[i];
          assert Net.Honest(st'.0, i);
          assert Net.Honest(st'.1, i);
          assert Left.NoVote(st'.0.nodes, i);
          assert st'.0.nodes[i].v.phase.Late?;
          assert st'.1.nodes[i].v.phase.Late?;
        }

        reveal Partition.SubOver();
      }
      Partition.LessEq(Left.MapTimedOut(st'.0.nodes), Right.MapTimedOut(st'.1.nodes));
      
      assert (atrans.1.Timeout? || atrans.1.Message?) && atrans.1.openq;
    }

    if atrans.0.Decide? && atrans.0.decision.Unanimous? {
      var lhonest' := Shared.MapSome(st'.0.nodes);
      var rhonest' := Shared.MapSome(st'.1.nodes);

      assert Parallel.HonestNodesMatch(st'.0.nodes, st'.1.nodes);
      assert lhonest' == rhonest' by {
        reveal Parallel.HonestNodesMatch();
      }

      assert Left.AllNodesSentVal(st'.0.nodes, trans.0.arg.val);

      var active' := Right.MapActive(st'.1.nodes);

      assert PhaseEqInvar(st');

      assert trans.1.Noop?;
      assert atrans.1.Noop?;
    }

    if atrans.1.Message? && atrans.1.msg.slot.AuthEntry? && atrans.1.meta.Some? && atrans.1.meta.v.Receive? {
      var mevt := Net.MessageEvent(trans.1.created, trans.1.dest, trans.1.src, trans.1.msg);
      assert mevt in st.1.sched.pendingm;

      assert |st.1.nodes[trans.1.dest].v.cert.reports| == |st.1.nodes| by {
        reveal NodeReportsInvar();
      }

      CertRegAgree(sign, delay, duration0, st, trans, mevt);
      assert (atrans.1.msg.slot.val == atrans.0.reg.v);
    }
  }

  lemma CrossInvarInit<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, duration0: nat, st: (Left.State, Right.State))
    requires CSpec(sign, delay, duration0).init(st)
    ensures CrossInvar(st)
  {
    reveal NodeReportsInvar();
    reveal LeftMessagesMatchClaims();
    reveal PhaseEqInvar();
    reveal NodesCertValInvar();
    reveal AllDonePending();

    reveal ImplLeft.NodeConfigAt();
    reveal ImplLeft.NodeConfig();
    reveal ImplRight.NodeConfigAt();
    reveal ImplRight.NodeConfig();

    forall i: nat | Net.Honest(st.0, i) && Net.Honest(st.1, i)
      ensures (st.0.nodes[i].v.view == st.1.nodes[i].v.view)
    {
      reveal Parallel.MergeNodesHelper();
      reveal Impl.ViewsMatch();

      assert Impl.ViewsMatch(Parallel.MergeNodes(st.0.nodes, st.1.nodes));
      assert (st.0.nodes[i].v, st.1.nodes[i].v) == Parallel.MergeNodes(st.0.nodes, st.1.nodes)[i].v;
    }
  }

  lemma CrossInvarNext<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, duration0: nat, st: (Left.State, Right.State), trans: (Left.Transition, Right.Transition))
    requires CrossInvar(st)
    requires CSpec(sign, delay, duration0).invar(st, trans)
    ensures CrossInvar(CSpec(sign, delay, duration0).next(st, trans))
  {
    var st' := CSpec(sign, delay, duration0).next(st, trans);

    var honest := Shared.MapSome(st.0.nodes);
    var honest' := Shared.MapSome(st'.0.nodes);
    assert honest == honest';

    assert Parallel.HonestNodesMatch(st'.0.nodes, st'.1.nodes) by {
      reveal Parallel.HonestNodesMatch();
    }

    assert PhaseEqInvar(st') by {
      assert PhaseEqInvar(st);
      reveal PhaseEqInvar();
    }

    assert NodeReportsInvar(st'.1) by {
      reveal NodeReportsInvar();
    }

    assert AllDonePending(st'.1) by {
      reveal AllDonePending();
    }

    assert NodesCertValInvar(st'.1) by {
      forall id: nat | id < |st'.1.nodes| && st'.1.nodes[id].Some?
        ensures NodeCertValInvar(st'.1, st'.1.nodes[id].v, id)
      {
        assert NodeCertValInvar(st.1, st.1.nodes[id].v, id) by {
          reveal NodesCertValInvar();
        }
        var node := st.1.nodes[id].v;
        var node' := st'.1.nodes[id].v;
        if node'.cert.val.Some? {
          if node.cert.val.Some? && node.cert.val.v == node'.cert.val.v {
            if node.cert.val.Some? {
              assert ValidProofInCert(st.1, node.cert, id);

              assert exists k: nat, mevt ::
                && k < |node.cert.reports|
                && ValidProofInCertAt(node.cert, k)
                && node.cert.val.Some?
                && mevt in st.1.sched.donem
                && mevt.dest == id
                && mevt.src == k
                && mevt.msg.slot == Shared.AuthEntry(node.cert.val.v, node.cert.reports[k].v.proof) by {
                  reveal ValidProofInCert();
              }

              var k: nat, mevt :|
                && k < |node.cert.reports|
                && ValidProofInCertAt(node.cert, k)
                && node.cert.val.Some?
                && mevt in st.1.sched.donem
                && mevt.dest == id
                && mevt.src == k
                && mevt.msg.slot == Shared.AuthEntry(node.cert.val.v, node.cert.reports[k].v.proof);

              assert k < |node'.cert.reports|;
              assert ValidProofInCertAt(node'.cert, k);
              assert node'.cert.val.Some?;
              assert mevt in st'.1.sched.donem;
              assert mevt.dest == id;
              assert mevt.src == k;

              assert node.cert.val.v == node'.cert.val.v;
              assert node.cert.reports[k].v.proof == node'.cert.reports[k].v.proof;

              assert mevt.msg.slot == Shared.AuthEntry(node'.cert.val.v, node'.cert.reports[k].v.proof);


              assert ValidProofInCert(st'.1, node'.cert, id) by {
                reveal ValidProofInCert();
              }
            } else {
              assert false;
              assert ValidProofInCert(st'.1, node'.cert, id);
            }
          } else {
            var mevt := Net.MessageEvent(created := trans.1.created, dest := trans.1.dest, src := trans.1.src, msg := trans.1.msg);
            assert trans.1.src < |node'.cert.reports|;
            assert ValidProofInCertAt(node'.cert, trans.1.src);
            assert node'.cert.val.Some?;
            assert mevt in st'.1.sched.donem;
            assert mevt.dest == id;
            assert mevt.src == trans.1.src;
            assert ValidProofInCert(st'.1, node'.cert, id) by {
              reveal ValidProofInCert();
            }
          }
        }
      }
      reveal NodesCertValInvar();
    }

    // efficiency note: below only needs CrossInvar; can factor out & remove premise to optimize
    assert LeftMessagesMatchClaims(st'.0) by {
      reveal LeftMessagesMatchClaims();

      forall i: nat, val: Value | Net.Honest(st'.0, i) && Net.PendingSource(st'.0.sched.pendingm, i, ImplLeft.Message(val))
        ensures st'.0.nodes[i].v.claim == Option.Some(val)
      {
        assert Net.Honest(st.0, i);
        if Net.PendingSource(st.0.sched.pendingm, i, ImplLeft.Message(val)) {
          assert st.0.nodes[i].v.claim == Option.Some(val);
          assert st'.0.nodes[i].v.claim == Option.Some(val);
        } else {
          var pendingm := Net2T.MergeMessages(st'.0.sched.pendingm, st'.1.sched.pendingm);
          var evt :| Net.EventWithMessageFromSource(evt, st'.0.sched.pendingm, i, ImplLeft.Message(val));
          if evt in st.0.sched.pendingm {
            assert Net.EventWithMessageFromSource(evt, st.0.sched.pendingm, i, ImplLeft.Message(val));
            assert Net.PendingSource(st.0.sched.pendingm, i, ImplLeft.Message(val));
            assert false;
          }
          assert evt !in st.0.sched.pendingm;

          assert st'.0.nodes[i].v.claim == Option.Some(val);
        }
      }
    }
  }

  predicate InternalInvarForLeftCertsAt(st: (Left.State, Right.State), i: nat) {
    && i < |st.1.nodes|
    && st.1.nodes[i].Some?
    && (|st.1.nodes[i].v.cert.reports| == |st.1.nodes|)
    && (forall j: nat | j < |st.1.nodes| && st.1.nodes[j].Some? ::
      && (st.1.nodes[i].v.cert.reports[j].Some? ==> st.1.nodes[j].v.phase.Late?)
      && (st.1.nodes[i].v.cert.reports[j].Some? ==> exists mevt :: mevt in st.1.sched.pendingm && mevt.src == j))
  }

  predicate {:opaque} InternalInvarForLeftCerts(st: (Left.State, Right.State)) {
    forall i: nat | i < |st.1.nodes| && st.1.nodes[i].Some? :: InternalInvarForLeftCertsAt(st, i)
  }

  predicate {:opaque} InternalInvarForLeftNodes(st: (Left.State, Right.State)) {
    && (|st.0.nodes| == |st.1.nodes|)
    && (forall i: nat | i < |st.0.nodes| ::
      && (st.0.nodes[i].Some? == st.1.nodes[i].Some?)
      && (st.0.nodes[i].Some? ==> (st.0.nodes[i].v.phase == st.1.nodes[i].v.phase))
      && (st.0.nodes[i].Some? ==>
        && (|st.0.nodes[i].v.votes| == |st.1.nodes[i].v.cert.reports|)
        && (st.0.nodes[i].v.view == st.1.nodes[i].v.view)
        && (st.0.nodes[i].v.duration0 == st.1.nodes[i].v.duration0)))
  }

  predicate {:opaque} InternalInvarForLeftMessages(st: (Left.State, Right.State)) {
    forall mevt | mevt in st.1.sched.pendingm :: Net.Honest(st.1, mevt.src) ==> st.1.nodes[mevt.src].v.phase.Late?
  }

  predicate InternalInvarForLeft(st: (Left.State, Right.State)) {
    var lhonest := Shared.MapSome(st.0.nodes);
    var rhonest := Shared.MapSome(st.1.nodes);
    && (lhonest == rhonest)
    && Quorum.Supermajority(|lhonest|, Partition.Count(lhonest))
    && InternalInvarForLeftCerts(st)
    && InternalInvarForLeftNodes(st)
    && InternalInvarForLeftMessages(st)
  }

  lemma InternalInvarForLeftPreserved<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, duration0: nat, st: (Left.State, Right.State), trans: (Left.Transition, Right.Transition))
    requires InternalInvarForLeft(st)
    requires CSpec(sign, delay, duration0).invar(st, trans)
    ensures InternalInvarForLeft(CSpec(sign, delay, duration0).next(st, trans))
  {
    var cspec := CSpec(sign, delay, duration0);
    var st' := cspec.next(st, trans);

    var lhonest := Shared.MapSome(st.0.nodes);
    var lhonest' := Shared.MapSome(st'.0.nodes);
    var rhonest := Shared.MapSome(st.1.nodes);
    var rhonest' := Shared.MapSome(st'.1.nodes);

    assert lhonest == lhonest';
    assert rhonest == rhonest';

    assert InternalInvarForLeftMessages(st') by {
      reveal InternalInvarForLeftMessages();
    }

    assert InternalInvarForLeftCerts(st') by {
      reveal InternalInvarForLeftCerts();

      forall i: nat | i < |st'.1.nodes| && st'.1.nodes[i].Some?
        ensures InternalInvarForLeftCertsAt(st', i)
      {
        assert InternalInvarForLeftCertsAt(st, i);

        forall j: nat | j < |st'.1.nodes| && st'.1.nodes[j].Some?
          ensures st'.1.nodes[i].v.cert.reports[j].Some? ==> st'.1.nodes[j].v.phase.Late?
          ensures st'.1.nodes[i].v.cert.reports[j].Some? ==> exists mevt :: mevt in st'.1.sched.pendingm && mevt.src == j
        {
          assert st.1.nodes[i].v.cert.reports[j].Some? ==> st.1.nodes[j].v.phase.Late?;
          if st'.1.nodes[i].v.cert.reports[j].Some? {
            if st.1.nodes[i].v.cert.reports[j].None? {
              assert exists mevt :: mevt in st'.1.sched.pendingm && mevt.src == j;
              assert st'.1.nodes[j].v.phase.Late? by {
                reveal InternalInvarForLeftMessages();
              }
            }
          }
        }
      }
    }

    assert InternalInvarForLeftNodes(st') by {
      reveal InternalInvarForLeftNodes();

      forall i: nat | i < |st.0.nodes|
        ensures st'.0.nodes[i].Some? == st'.1.nodes[i].Some?
        ensures st'.0.nodes[i].Some? ==> (st'.0.nodes[i].v.phase == st'.1.nodes[i].v.phase)
        ensures st'.0.nodes[i].Some? ==> 
          && (|st'.0.nodes[i].v.votes| == |st'.1.nodes[i].v.cert.reports|)
          && (st'.0.nodes[i].v.view == st'.1.nodes[i].v.view)
          && (st'.0.nodes[i].v.duration0 == st'.1.nodes[i].v.duration0)
      {
        assert st.0.nodes[i].Some? ==> (st.0.nodes[i].v.phase == st.1.nodes[i].v.phase);
        assert st.0.nodes[i].Some? ==>
          && (|st.0.nodes[i].v.votes| == |st.1.nodes[i].v.cert.reports|)
          && (st.0.nodes[i].v.view == st.1.nodes[i].v.view)
          && (st.0.nodes[i].v.duration0 == st.1.nodes[i].v.duration0);
      }
    }
  }

  lemma RefinesDischargeLeftConcreteInvar<Value(!new), Sig(!new,00), C(!new)>(sign: Signer, delay: nat, duration0: nat)
    ensures Inductive.Refines(Inductive.IdentityRefinementT(Fn.Identity<C>).(invar := InternalInvarForLeft), CSpec(sign, delay, duration0), Pair.Spec(Left.New(Monolith.Sign0(sign), delay, duration0), Right.New(Monolith.Sign1(sign), delay, duration0)))
  {
    var ref := Inductive.IdentityRefinementT(Fn.Identity<C>).(invar := InternalInvarForLeft);
    var cspec := CSpec(sign, delay, duration0);
    var aspec := Pair.Spec(Left.New(Monolith.Sign0(sign), delay, duration0), Right.New(Monolith.Sign1(sign), delay, duration0));

    forall st
      ensures Inductive.RefinesInit(Inductive.SafeCore(ref), cspec, aspec, st)
    {
      if cspec.init(st) {
        reveal Parallel.HonestNodesMatch();

        assert InternalInvarForLeftNodes(st) by {
          reveal ImplLeft.NodeConfigAt();
          reveal ImplLeft.NodeConfig();
          reveal ImplRight.NodeConfigAt();
          reveal ImplRight.NodeConfig();

          reveal InternalInvarForLeftNodes();

          forall i: nat | Net.Honest(st.0, i) && Net.Honest(st.1, i)
            ensures (st.0.nodes[i].v.view == st.1.nodes[i].v.view)
          {
            reveal Parallel.MergeNodesHelper();
            reveal Impl.ViewsMatch();

            assert Impl.ViewsMatch(Parallel.MergeNodes(st.0.nodes, st.1.nodes));
            assert (st.0.nodes[i].v, st.1.nodes[i].v) == Parallel.MergeNodes(st.0.nodes, st.1.nodes)[i].v;
          }
        }

        assert InternalInvarForLeftCerts(st) by {
          reveal ImplLeft.NodeConfigAt();
          reveal ImplLeft.NodeConfig();
          reveal ImplRight.NodeConfigAt();
          reveal ImplRight.NodeConfig();

          reveal InternalInvarForLeftCerts();
        }

        assert InternalInvarForLeftMessages(st) by {
          reveal InternalInvarForLeftMessages();
        }

        assert InternalInvarForLeft(st);
      }
    }
    forall st, trans
      ensures Inductive.RefinesLocal(Inductive.SafeCore(ref), cspec, aspec, st, trans)
    {
      var st' := cspec.next(st, trans);

      var lblr0 := Left.Labeler(Monolith.Sign0(sign), delay, duration0);
      var base0 := NetS.New(delay, Monolith.Sign0(sign), Impl.Coupling(duration0).0);
      var spec0 := NetD.Spec(Monolith.Sign0(sign), base0, lblr0);

      if Inductive.SafeCore(ref).invar(st) && cspec.invar(st, trans) {
        assert InternalInvarForLeft(st);
        InternalInvarForLeftPreserved(sign, delay, duration0, st, trans);
        assert InternalInvarForLeft(st');

        if trans.0.Call? && trans.0.arg.EarlyTimeout? {
          assert trans.1.Message?;
          assert trans.1.meta.Some?;
          assert trans.1.meta.v.Receive?;
          assert trans.1.meta.v.timeout;

          assert Shared.CheckMinorViewCertNoProofs(st'.1.nodes[trans.1.dest].v.cert);

          var honest' := Shared.MapSome(st'.0.nodes);

          var cpart' := Shared.ViewCertPartition(st'.1.nodes[trans.1.dest].v.cert);
          var hc' := Partition.And(honest', cpart');

          assert Quorum.Superminority(|cpart'|, Partition.Count(cpart'));

          assert Quorum.Supermajority(|honest'|, Partition.Count(honest'));
          assert InternalInvarForLeftCertsAt(st, trans.1.dest) by {
            reveal InternalInvarForLeftCerts();
          }
          assert InternalInvarForLeftCertsAt(st', trans.1.dest) by {
            reveal InternalInvarForLeftCerts();
          }
          assert |honest'| == |cpart'|;
          Partition.SubAllN(cpart');
          Partition.SubAllN(honest');
          Partition.Multiply(honest', cpart', Partition.AllN(|cpart'|));
          assert Partition.Count(hc') > 0;

          var lpart := seq(|st.0.nodes|, (i: nat) requires i < |st.0.nodes| => st.0.nodes[i].Some? && st.0.nodes[i].v.phase.Late?);

          assert Partition.Sub(hc', lpart) by {
            assert st.1.nodes[trans.1.dest].v.cert.reports[trans.1.dest].Some? ==> st.1.nodes[trans.1.dest].v.phase.Late?;

            forall i: nat | i < |hc'| && hc'[i]
              ensures lpart[i]
            {
              reveal Partition.And();
              assert honest'[i];
              assert cpart'[i];

              assert st'.1.nodes[trans.1.dest].v.cert.reports[i].Some? by { reveal Shared.ViewCertPartition(); }

              assert i < |st'.1.nodes| && st'.1.nodes[i].Some?;
              
              assert st'.1.nodes[trans.1.dest].v.cert.reports[i].Some? ==> st'.1.nodes[i].v.phase.Late?;

              assert st'.0.nodes[i].v.phase == st'.1.nodes[i].v.phase by {
                reveal InternalInvarForLeftNodes();
              }
              assert st.0.nodes[i].v.phase == st.1.nodes[i].v.phase by {
                reveal InternalInvarForLeftNodes();
              }
              assert Shared.MapSome(st'.0.nodes)[trans.1.dest] == Shared.MapSome(st'.1.nodes)[trans.1.dest];
              assert st.0.nodes[trans.1.dest].v.phase == st.1.nodes[trans.1.dest].v.phase by {
                reveal InternalInvarForLeftNodes();
              }

              assert !st.1.nodes[trans.1.dest].v.phase.Late?;
              assert !st.0.nodes[trans.1.dest].v.phase.Late?;
              assert st'.0.nodes[i].v.phase.Late?;

              if i == trans.1.src {
                var mevt := Net.MessageEvent(created := trans.1.created, dest := trans.1.dest, src := trans.1.src, msg := trans.1.msg);
                assert mevt in st.1.sched.pendingm;
                reveal InternalInvarForLeftMessages();
                assert st.1.nodes[i].v.phase.Late?;
                assert st.0.nodes[i].v.phase.Late?;
              } else {
                assert st.0.nodes[i].v.phase.Late?;
              }
              assert st.0.nodes[i].v.phase.Late?;
              assert i != trans.1.dest;
            }
            reveal Partition.SubOver();
          }

          Partition.LessEq(hc', lpart);

          assert Partition.Count(lpart) > 0;
          Partition.Count1(lpart);

          reveal Left.SomeNodeLate();

          assert Left.SomeNodeLate(st.0);
        }
        assert spec0.invar(st.0, trans.0);
      }
    }
    forall less, atask, st, st', trans, trans', mu, mu'
      ensures Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu')
    {
    }
    reveal Inductive.Refines();
  }

  lemma Refines1<Value(!new), Sig(!new,00), C(!new), A(!new)>(sign: Signer, delay: nat, duration0: nat)
    requires LeftPkg.Sound<Value, Sig, C, A>(Monolith.Sign0(sign), delay, duration0)
    ensures MRefines<Value, Sig, C, Copair.T<A, C>>(sign, delay, duration0)
  {
    var lessf: Order.T<C> -> Order.T<A> :| true;
    var ref: Inductive.Refinement :|
      && (ref.lessf == lessf || true)
      && Inductive.Refines(ref, Left.New(Monolith.Sign0(sign), delay, duration0), LeftA.New(delay, duration0))
      && LeftPkg.Init(Monolith.Sign0(sign), delay, duration0, ref.interp.st)
      && ref.interp.trans == LeftPkg.Interpret;

    var lcspec := Left.New(Monolith.Sign0(sign), delay, duration0);
    var laspec := LeftA.New(delay, duration0);

    assert Inductive.Refines(ref, lcspec, laspec);

    var rcspec := Right.New(Monolith.Sign1(sign), delay, duration0);
    Inductive.IdentityRefines(rcspec, Fn.Identity<C>);

    var id := Inductive.IdentityRefinementT(Fn.Identity<C>);
    assert Inductive.Refines(id, rcspec, rcspec);

    var pref0 := Pair.Refinement(ref, id);

    assert LeftPkgInit(Monolith.Sign0(sign), delay, duration0, pref0.interp.st) by {
      reveal LeftPkgInit();
      reveal LeftPkg.Init();

      forall st: (Left.State, Right.State), ast: (LeftA.State, Right.State) | lcspec.init(st.0) && ast == pref0.interp.st(st)
        ensures LeftMatchSome(st.0, ast.0) && st.1 == ast.1
      {
        assert ast.0 == ref.interp.st(st.0);
        assert LeftPkg.MatchSome(st.0, ref.interp.st(st.0));
      }
    }

    Pair.Refines(ref, id, lcspec, rcspec, laspec, rcspec);
    assert Inductive.Refines(pref0, Pair.Spec(lcspec, rcspec), Pair.Spec(laspec, rcspec));

    var cspec := CSpec(sign, delay, duration0);

    RefinesDischargeLeftConcreteInvar<Value, Sig, C>(sign, delay, duration0);
    var refid := Inductive.IdentityRefinementT(Fn.Identity<C>).(invar := InternalInvarForLeft);
    assert Inductive.Refines(refid, cspec, Pair.Spec(lcspec, rcspec));

    Inductive.Transitivity(refid, pref0, cspec, Pair.Spec(lcspec, rcspec), Pair.Spec(laspec, rcspec));
    var prefx := Inductive.Compose(refid, pref0);
    assert Inductive.Refines(prefx, cspec, Pair.Spec(laspec, rcspec));

    var pref0b := prefx.(interp := pref0.interp);

    Inductive.CongruenceIdentityElimL(pref0b, prefx, cspec, Pair.Spec(laspec, rcspec));
    assert Inductive.Refines(pref0b, cspec, Pair.Spec(laspec, rcspec));

    var pinvar := st => pref0b.invar(st) && CrossInvar(st);
    var pref := pref0b.(invar := pinvar);

    assert Inductive.Refines(pref, cspec, Pair.Spec(laspec, rcspec)) by {
      forall st | CSpec(sign, delay, duration0).init(st)
        ensures CrossInvar(st)
      {
        CrossInvarInit(sign, delay, duration0, st);
      }
      forall st, trans | CrossInvar(st) && CSpec(sign, delay, duration0).invar(st, trans) && pref0b.invar(CSpec(sign, delay, duration0).next(st, trans))
        ensures CrossInvar(CSpec(sign, delay, duration0).next(st, trans)) && pref0b.invar(CSpec(sign, delay, duration0).next(st, trans))
      {
        CrossInvarNext(sign, delay, duration0, st, trans);
      }
      Strength.Invar(pref0b, cspec, Pair.Spec(laspec, rcspec), pref.invar);
    }

    var aspec := MSpec.New(Monolith.Sign1(sign), delay, duration0);
    assert Inductive.Refines(pref, cspec, aspec) by {
      forall st
        ensures cspec.init(st) && Pair.Spec(laspec, rcspec).init(pref.interp.st(st)) && pref.invar(st) ==> aspec.init(pref.interp.st(st))
      {
        reveal LeftPkg.Init();
        if cspec.init(st) {
          assert MSpec.HonestMatch(pref.interp.st(st)) by {
            assert LeftPkg.MatchSome(st.0, ref.interp.st(st.0));
            reveal Shared.MatchSome();
            reveal MSpec.HonestMatch();
            assert Parallel.HonestNodesMatch(st.0.nodes, st.1.nodes);
            reveal Parallel.HonestNodesMatch();
          }
          var ast := pref.interp.st(st);
          assert (|ast.0.nodes| == |ast.1.nodes|) by {
            reveal MSpec.HonestMatch();
          }
        }
      }

      forall st, trans
        ensures
          var ast := pref.interp.st(st);
          var atrans := pref.interp.trans(trans);
          var st' := cspec.next(st, trans);
          var ast' := aspec.next(ast, atrans);
          pref.invar(st) && cspec.invar(st, trans) && Pair.Spec(laspec, rcspec).invar(ast, atrans) && ast' == pref.interp.st(st') ==> aspec.invar(ast, atrans)
      {
        var ast := pref.interp.st(st);
        var atrans := pref.interp.trans(trans);
        var st' := cspec.next(st, trans);
        var ast' := aspec.next(ast, atrans);
        if pref.invar(st) && cspec.invar(st, trans) && Pair.Spec(laspec, rcspec).invar(ast, atrans) && ast' == pref.interp.st(st') {
          MTransInvar(sign, delay, duration0, st, trans);
          assert MSpec.TransInvar(pref.interp.trans(trans));
        }
      }

      reveal Strength.StrengtheningInit();
      reveal Strength.StrengtheningInvar();
      Strength.Strengthening(pref, cspec, Pair.Spec(laspec, rcspec), aspec.init, aspec.invar);
    }

    var pref' := pref.(interp := pref.interp.(trans := Refinement1));
    assert pref.interp.st == pref'.interp.st;
    assert Fn.Equiv(pref.interp.st, pref'.interp.st) by {
      reveal Fn.Equiv();
    }
    assert Fn.Equiv(pref.interp.trans, pref'.interp.trans) by {
      reveal Fn.Equiv();
    }
    Inductive.Congruence(pref, pref', cspec, aspec);
    assert Inductive.Refines(pref', cspec, aspec) && pref'.interp.trans == Refinement1;

    assert LeftPkgInit(Monolith.Sign0(sign), delay, duration0, pref'.interp.st);

    var test: Order.T<C> -> Order.T<Copair.T<A, C>> := pref'.lessf;
  }
}

module CompoundPollDecomposition {
  import Decor = Decoration
  import Encapsulate

  import Concrete = ConcreteCompoundPoll
  import Abstract = CompoundQuorum
  import Impl = ByzantineCompoundVotingRoundImplementation

  import Fn = Function
  import Copair
  import Option

  import Left = ConcreteEphemeralPoll
  import LeftA = EphemeralQuorum
  import LeftB = ConcreteEphemeralPollBase
  import Right = ConcreteLatentPoll
  
  import Spec = SimpleSpec

  import Inductive = SimpleInductive
  import Order

  import ImplLeft = ByzantineEphemeralVotingRoundImplementation
  import ImplRight = ByzantineLatentVotingRoundImplementation
  import Shared = SharedCode

  import LeftPkg = EphemeralPollPackage
  import RightPkg = CompoundPollPackage
  import Pkg = CompoundPollPackagePlus

  import API
  import API2
  import Decompose = MonolithDecomposition
  import Monolith = DecoratedNet2Monolith
  import Parallel = DecoratedNet2Parallel
  import Spec4 = HelperNet2ProductRefit
  import Net = Network
  import NetS = SimpleNetwork
  import NetD = DecoratedNetwork

  import Ref12 = ParallelCompoundPollRefinement

  import MSpec = ConcreteLatentPollWithRegister

  // TODO replace Labeler, DecomposeLabeler, and Monolith.Decorated(...) with counterparts from Concrete
  type Labeler<!Value(==), !Sig(==)> = Monolith.Labeler<
    Left.Node, Right.Node,
    Left.Message<Value>, Right.Message<Value, Sig>,
    Concrete.Argument, Left.Argument<Value>, Right.Argument<Value, Sig>,
    Sig,
    Concrete.Transition, Left.Transition, Right.Transition,
    Concrete.Interface<Value, Sig>, Left.Interface<Sig>, Right.Interface<Value, Sig>>

  ghost function DecomposeLabeler<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, duration: nat) : Labeler {
    Monolith.Labeler(
      v := Concrete.Labeler(sign, delay, duration),
      0 := Left.Labeler(Monolith.Sign0(sign), delay, duration),
      1 := Right.Labeler(Monolith.Sign1(sign), delay, duration))
  }

  ghost predicate {:opaque} Node1StateAuthentic<Value(!new), Sig(!new,00)>(pendingm: set<Net.MessageEvent<Copair.T<Left.Message, Right.Message>>>, sign: Concrete.Signer, node: (Left.Node, Right.Node)) {
    node.1.claim.AuthEntry? ==>
      && (forall k: nat | k < |node.1.claim.proof| && node.1.claim.proof[k].Some? :: 
        && Net.Verify(sign, k, Copair.I0(ImplLeft.Message(node.1.claim.val)), node.1.claim.proof[k].v)
        && Net.PendingSource(pendingm, k, Copair.I0(ImplLeft.Message(node.1.claim.val))))
  }

  ghost predicate Node0StateMessagesInvar<Value(!new), Sig(!new,00)>(pendingm: set<Net.MessageEvent<Copair.T<Left.Message, Right.Message>>>, sign: Concrete.Signer, node: (Left.Node, Right.Node), k: nat) {
    && k < |node.0.votes|
    && node.0.votes[k].Some?
    && Net.Verify(sign, k, Copair.I0(ImplLeft.Message(node.0.votes[k].v.cand)), node.0.votes[k].v.sig)
    && Net.PendingSource(pendingm, k, Copair.I0(ImplLeft.Message(node.0.votes[k].v.cand)))
  }

  ghost predicate Invar1<Value(!new), Sig(!new,00)>(pendingm: set<Net.MessageEvent<Copair.T<Left.Message, Right.Message>>>, sign: Concrete.Signer, node: (Left.Node, Right.Node)) {
    && (forall k: nat | k < |node.0.votes| && node.0.votes[k].Some? :: Node0StateMessagesInvar(pendingm, sign, node, k))
  }

  ghost predicate Invar2<Value(!new), Sig(!new,00)>(pendingm: set<Net.MessageEvent<Copair.T<Left.Message, Right.Message>>>, sign: Concrete.Signer, node: (Left.Node, Right.Node)) {
    && (node.1.claim.AuthEntry? ==> 
      && (|node.1.claim.proof| == |node.0.votes|)
      && (forall k: nat | k < |node.1.claim.proof| && node.1.claim.proof[k].Some? :: 
          && node.0.votes[k].Some?
          && (node.0.votes[k].v.cand == node.1.claim.val)))
  }

  ghost predicate {:opaque} InternalInvariant<Value(!new), Sig(!new,00)>(pendingm: set<Net.MessageEvent<Copair.T<Left.Message, Right.Message>>>, sign: Concrete.Signer, node: (Left.Node, Right.Node)) {
    && Invar1(pendingm, sign, node)
    && Invar2(pendingm, sign, node)
  }

  ghost predicate NodeInvariant<Value(!new), Sig(!new,00)>(pendingm: set<Net.MessageEvent<Copair.T<Left.Message, Right.Message>>>, sign: Concrete.Signer, node: (Left.Node, Right.Node)) {
    && Node1StateAuthentic(pendingm, sign, node)
    && InternalInvariant(pendingm, sign, node)
  }

  ghost function SigInvar<Value(!new), Sig(!new,00)>(sign: Concrete.Signer) : Net.State<(Left.Node, Right.Node), Copair.T<Left.Message, Right.Message>> -> bool {
    (st: Net.State<(Left.Node, Right.Node), Copair.T<Left.Message, Right.Message>>) =>
      forall id: nat | Net.Honest(st, id) :: NodeInvariant(st.sched.pendingm, sign, st.nodes[id].v)
  }

  lemma SignatureCorrectness<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, duration0: nat)
    ensures Monolith.StateInvarRefines(SigInvar(sign), Monolith.RefInvar(sign, Impl.Coupling(duration0), DecomposeLabeler(sign, delay, duration0)), NetS.New(delay, sign, API2.Program(Impl.Coupling(duration0), DecomposeLabeler(sign, delay, duration0).v.interface)))
  {
    var cspec := NetS.New(delay, sign, API2.Program(Impl.Coupling(duration0), DecomposeLabeler(sign, delay, duration0).v.interface));
    var cspec' := Spec.Embed(cspec);
    var minvar := SigInvar(sign);
    var invar := Monolith.RefInvar(sign, Impl.Coupling(duration0), DecomposeLabeler(sign, delay, duration0));
    forall st
      ensures cspec.init(st) ==> minvar(st)
    {
      if cspec.init(st) {
        forall id: nat | Net.Honest(st, id)
          ensures NodeInvariant(st.sched.pendingm, sign, st.nodes[id].v)
        {
          reveal API2.SplitNodes0();
          reveal API2.SplitNodes1();
          var nodes0 := API2.SplitNodes0(st.nodes);
          var nodes1 := API2.SplitNodes1(st.nodes);

          reveal ImplLeft.NodeConfigAt();
          reveal ImplLeft.NodeConfig();
          reveal ImplRight.NodeConfigAt();
          reveal ImplRight.NodeConfig();

          assert ImplLeft.NodeConfigAtView(|nodes0|, duration0, nodes0[id].v, nodes0[id].v.view);
          assert ImplRight.NodeConfigAtView(|nodes1|, duration0, nodes1[id].v, nodes1[id].v.view);

          assert st.nodes[id].v.1.claim.AuthNull?;

          forall k: nat | k < |st.nodes[id].v.0.votes|
            ensures st.nodes[id].v.0.votes[k].None?
          {
          }

          reveal Node1StateAuthentic();

          reveal InternalInvariant();

        }
      }
    }

    forall st, trans
      ensures 
      && (minvar(st) ==> invar(st, trans))
      && (minvar(st) ==> minvar(cspec'.next(st, trans)))
    {
      if minvar(st) {
        var st' := cspec'.next(st, trans);

        forall id: nat | Net.Honest(st', id)
          ensures NodeInvariant(st'.sched.pendingm, sign, st'.nodes[id].v)
        {

          assert NodeInvariant(st.sched.pendingm, sign, st.nodes[id].v);
          assert Node1StateAuthentic(st.sched.pendingm, sign, st.nodes[id].v);
          assert InternalInvariant(st.sched.pendingm, sign, st.nodes[id].v);

          reveal InternalInvariant();

          reveal Node1StateAuthentic();

          var node0 := st.nodes[id].v.0;
          var node0' := st'.nodes[id].v.0;
          var node1 := st.nodes[id].v.1;
          var node1' := st'.nodes[id].v.1;

          forall k: nat | k < |node0'.votes| && node0'.votes[k].Some?
            ensures Node0StateMessagesInvar(st'.sched.pendingm, sign, st'.nodes[id].v, k)
          {
            if node0.votes[k].Some? {
              assert Node0StateMessagesInvar(st.sched.pendingm, sign, st.nodes[id].v, k);

              var msg := Copair.I0(ImplLeft.Message(node0.votes[k].v.cand));
              assert Net.PendingSource(st.sched.pendingm, k, msg);
              var evt :| Net.EventWithMessageFromSource(evt, st.sched.pendingm, k, msg);
              assert Net.EventWithMessageFromSource(evt, st'.sched.pendingm, k, msg);
              
              assert Node0StateMessagesInvar(st'.sched.pendingm, sign, st'.nodes[id].v, k);
            } else {

              assert trans.l.Message?;
              var evt := Net.MessageEvent(
                created := trans.l.created,
                dest := trans.dest,
                src := trans.l.src,
                msg := trans.l.msg);

              assert Net.EventWithMessageFromSource(evt, st.sched.pendingm, k, trans.l.msg);

              assert Net.EventWithMessageFromSource(evt, st'.sched.pendingm, k, trans.l.msg);

              assert Node0StateMessagesInvar(st'.sched.pendingm, sign, st'.nodes[id].v, k);
            }
          }
          assert Invar1(st'.sched.pendingm, sign, st'.nodes[id].v);

          if st'.nodes[id].v.1.claim.AuthEntry? {
            forall k: nat | k < |node1'.claim.proof| && node1'.claim.proof[k].Some?
              ensures node0'.votes[k].Some?
              ensures (node0'.votes[k].v.cand == node1'.claim.val)
            {
              if node1.claim.AuthEntry? && node1.claim.proof[k].Some? {
                assert node0'.votes[k].Some?;
              } else {
                reveal Shared.MakeProof();
                assert node0'.votes[k].Some?;
              }
            }

            forall k: nat | k < |node1'.claim.proof| && node1'.claim.proof[k].Some?
              ensures Net.Verify(sign, k, Copair.I0(ImplLeft.Message(node1'.claim.val)), node1'.claim.proof[k].v)
              ensures Net.PendingSource(st'.sched.pendingm, k, Copair.I0(ImplLeft.Message(node1'.claim.val)))
            {
              var goal := Net.PendingSource(st'.sched.pendingm, k, Copair.I0(ImplLeft.Message(node1'.claim.val)));
              if st.nodes[id].v.1.claim.AuthEntry? {
                var msg := Copair.I0(ImplLeft.Message(node1.claim.val));
                assert Net.Verify(sign, k, msg, node1.claim.proof[k].v);
                assert Net.PendingSource(st.sched.pendingm, k, msg);

                var evt :| Net.EventWithMessageFromSource(evt, st.sched.pendingm, k, msg);
                assert Net.EventWithMessageFromSource(evt, st'.sched.pendingm, k, msg);

                assert goal;
              } else {
                reveal Shared.MakeProof();
                assert node1'.claim.proof[k].Some? ==> node0'.votes[k].Some?;
                assert node0'.votes[k].Some?;
                assert node0'.votes[k].v.cand == node1'.claim.val;

                assert k < |node0'.votes| && node0'.votes[k].Some?;

                if node0.votes[k].Some? {
                  assert Node0StateMessagesInvar(st.sched.pendingm, sign, st.nodes[id].v, k);
                  var msg := Copair.I0(ImplLeft.Message(node1'.claim.val));
                  var evt :| Net.EventWithMessageFromSource(evt, st.sched.pendingm, k, msg);
                  assert Net.EventWithMessageFromSource(evt, st'.sched.pendingm, k, msg);
                  assert goal;
                } else {
                  assert goal;
                }
              }
            }
          }
          assert Invar2(st'.sched.pendingm, sign, st'.nodes[id].v);
        }

        assert minvar(st');

        if (trans.Local? && Net.Receivable(trans.l) && Net.Honest(st, trans.dest)) {
          var node := st.nodes[trans.dest].v;
          var recv := Net.AsReceive(sign, trans.l);
          var lblr := DecomposeLabeler(sign, delay, duration0);
          var txs := API2.Program(Impl.Coupling(duration0), lblr.v.interface).run(node, recv).1;
          forall i: nat | i < |txs|
            ensures Net.ValidAuth(sign, Impl.Coupling(duration0).joint.auth, st.sched.pendingm, txs[i])
          {
            var goal := Net.ValidAuth(sign, Impl.Coupling(duration0).joint.auth, st.sched.pendingm, txs[i]);
            if trans.l.Call? {
              assert goal;
            } else {
              var auth := Impl.Coupling(duration0).joint.auth;
              var subs := auth(txs[i].msg);
              forall j: nat | j < |subs|
                ensures Net.Verify(sign, subs[j].0, subs[j].1, subs[j].2)
                ensures Net.PendingSource(st.sched.pendingm, subs[j].0, subs[j].1)
              {
                assert auth == Impl.Auth;

                assert txs[i].msg.I1?;
                assert txs[i].msg.1.slot.AuthEntry?;
                assert txs[i].dest == i;

                var proof := txs[i].msg.1.slot.proof;
                var msg := Copair.I0(ImplLeft.Message(txs[i].msg.1.slot.val));
                var all := seq(|proof|, (i:nat) requires i < |proof| => (i, msg, proof[i]));

                var select := (x:(nat, Impl.Message<Value, Sig>, Option.T<Sig>)) => x.0 < |proof| && proof[x.0].Some?;
                var pick := Impl.SeqFilter(select, all);

                assert pick[j] in all;
                assert pick[j].1.I0?;

                assert subs[j].1.I0?;
                assert subs[j].1.0.val == txs[i].msg.1.slot.val;
                assert subs[j].1 == msg;

                var k: nat :| k < |all| && all[k] == pick[j];
                assert proof[k].Some?;
                assert subs[j].0 == k;

                assert subs[j].2 == proof[k].v;

                assert txs[i].msg.1.slot == node.1.claim;

                assert NodeInvariant(st.sched.pendingm, sign, st.nodes[trans.dest].v);

                reveal Node1StateAuthentic();

              }
              assert goal;
            }
          }
        }
      }
    }

    reveal Monolith.StateInvarRefines();
  }

  lemma Decomposes<Value(!new), Sig(!new,00), Carrier(!new)>(sign: Concrete.Signer, delay: nat, duration0: nat)
    ensures Decompose.RefinesT(delay, sign, Impl.Coupling(duration0), DecomposeLabeler(sign, delay, duration0), Ref12.Merge, Fn.Identity<Carrier>)
  {
    var lblr := DecomposeLabeler(sign, delay, duration0);

    assert Spec4.MergeInverts(delay, sign, Impl.Coupling(duration0), lblr, Ref12.Merge) by {
      reveal Spec4.MergeInverts();
      reveal API2.SplitNodes0();
      reveal API2.SplitNodes1();

      var merge := Ref12.Merge;

      var cspec := Monolith.Spec(delay, sign, Impl.Coupling(duration0), lblr);

      forall st, trans | cspec.invar(st, trans)
        ensures trans.0 == merge(trans.1)
      {
        var stx := Monolith.SplitState(st);

        var lblr2 := Monolith.Labeler(
          v := Concrete.Labeler(sign, delay, duration0),
          0 := Left.Labeler(Monolith.Sign0(sign), delay, duration0),
          1 := Right.Labeler(Monolith.Sign1(sign), delay, duration0));
        
        var strans := Monolith.SplitTransition(Impl.Coupling(duration0).joint.dispatch, sign, lblr2.v.decor.base(trans.0), lblr2.v.localize(trans.0));
        assert ((lblr2.0.decor.base(trans.1.0), lblr2.1.decor.base(trans.1.1)) == strans);

        assert
    && (trans.0 == lblr2.v.decor.relabel(st, lblr2.v.decor.base(trans.0)))
    && (trans.1.0 == lblr2.0.decor.relabel(stx.0, lblr2.0.decor.base(trans.1.0)))
    && (trans.1.1 == lblr2.1.decor.relabel(stx.1, lblr2.1.decor.base(trans.1.1)));

        assert Spec4.ValidTransition(sign, Impl.Coupling(duration0).joint.dispatch, lblr2, st, trans.0, trans.1.0, trans.1.1);
      }
    }

    SignatureCorrectness(sign, delay, duration0);

    var sign0 := Monolith.Sign0(sign);
    var sign1 := Monolith.Sign1(sign);

    ComponentsRefine(sign, delay, duration0);

    Decompose.Refinement(delay, sign, Impl.Coupling(duration0), lblr, Ref12.Merge, SigInvar(sign), Fn.Identity<Carrier>);
  }

  lemma ComponentsRefine<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, duration0: nat)
    ensures NetD.Refines(sign, NetS.New(delay, sign, API2.Program(Impl.Coupling(duration0), DecomposeLabeler(sign, delay, duration0).v.interface)), DecomposeLabeler(sign, delay, duration0).v)
    ensures NetD.Refines(Monolith.Sign0(sign), NetS.New(delay, Monolith.Sign0(sign), Impl.Coupling(duration0).0), DecomposeLabeler(sign, delay, duration0).0)
    ensures NetD.Refines(Monolith.Sign1(sign), NetS.New(delay, Monolith.Sign1(sign), Impl.Coupling(duration0).1), DecomposeLabeler(sign, delay, duration0).1)
  {
    assert NetD.Refines(sign, NetS.New(delay, sign, API2.Program(Impl.Coupling(duration0), DecomposeLabeler(sign, delay, duration0).v.interface)), DecomposeLabeler(sign, delay, duration0).v) by {
      reveal NetD.ConsistentInterface();
      reveal NetD.Refines();
    }
    Left.NetDecorates(Monolith.Sign0(sign), delay, duration0);
    Right.NetDecorates(Monolith.Sign1(sign), delay, duration0);
  }

  lemma SoundnessInit<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, duration0: nat, interp: Concrete.State -> Abstract.State, xst: Concrete.State -> (Left.State, Right.State), lst: ((Left.State, Right.State)) -> (LeftA.State, Right.State), rst: ((LeftA.State, Right.State)) -> Abstract.State)
    requires Ref12.LeftPkgInit(Monolith.Sign0(sign), delay, duration0, lst)
    requires RightPkg.Init(Monolith.Sign1(sign), delay, duration0, rst)
    requires Decompose.SplitStateEquiv(xst)
    requires forall st: Concrete.State | Concrete.Composite(sign, delay, duration0).init(st) :: Left.New(Monolith.Sign0(sign), delay, duration0).init(xst(st).0)
    requires forall st: Concrete.State | Concrete.Composite(sign, delay, duration0).init(st) :: Right.New(Monolith.Sign1(sign), delay, duration0).init(xst(st).1)
    requires forall st: Concrete.State | Concrete.Composite(sign, delay, duration0).init(st) :: MSpec.New(Monolith.Sign1(sign), delay, duration0).init(lst(xst(st)))
    requires forall st: Concrete.State :: interp(st) == rst(lst(xst(st)))
    ensures Pkg.Init(sign, delay, duration0, interp)
  {
    reveal Ref12.LeftPkgInit();
    reveal RightPkg.Init();
    reveal Decompose.SplitStateEquiv();
    reveal Shared.MatchSome();
    reveal Pkg.Init();
    reveal LeftPkg.ComputeView();
    reveal API2.SplitNodes0();
    reveal API2.SplitNodes1();

    forall st: Concrete.State, ast | Concrete.Composite(sign, delay, duration0).init(st) && ast == interp(st)
      ensures Pkg.MatchSome(st, ast)
      ensures ast.0.view == LeftPkg.ComputeView(API2.SplitNodes0(st.nodes))
    {
      assert Ref12.LeftMatchSome(xst(st).0, lst(xst(st)).0) && (xst(st).1 == lst(xst(st)).1);

      assert MSpec.New(Monolith.Sign1(sign), delay, duration0).init(lst(xst(st)));
      assert ast == rst(lst(xst(st)));

      assert RightPkg.MatchSome(lst(xst(st)), ast);
    }
  }

  lemma Soundness<Value(!new), Sig(!new,00), Carrier(!new), A(!new), A2(!new)>(sign: Concrete.Signer, delay: nat, duration0: nat)
    requires LeftPkg.Sound<Value, Sig, Carrier, A>(Monolith.Sign0(sign), delay, duration0)
    requires RightPkg.Sound<Value, Sig, Copair.T<A, Carrier>, A2>(Monolith.Sign1(sign), delay, duration0)
    ensures Pkg.Sound<Value, Sig, Carrier, A2>(sign, delay, duration0)
  {
    var cspec := Monolith.Decorated(delay, sign, Impl.Coupling(duration0), DecomposeLabeler(sign, delay, duration0));
    var aspec := Abstract.New(delay, duration0);

    var spec1 := Parallel.Spec(delay, sign, Impl.Coupling(duration0), Left.Labeler(Monolith.Sign0(sign), delay, duration0), Right.Labeler(Monolith.Sign1(sign), delay, duration0), Concrete.Base, Concrete.Localize, Ref12.Merge);

    var spec2 := MSpec.New(Monolith.Sign1(sign), delay, duration0);

    Decomposes<Value, Sig, Carrier>(sign, delay, duration0);
    assert Decompose.RefinesT(delay, sign, Impl.Coupling(duration0), DecomposeLabeler(sign, delay, duration0), Ref12.Merge, Fn.Identity<Carrier>);

    var lessf := Fn.Identity<Order.T<Carrier>>;

    var ref01: Inductive.Refinement :|
      && (ref01.lessf == lessf || ref01.lessf != lessf)
      && Decompose.SplitStateEquiv(ref01.interp.st)
      && Inductive.Refines(ref01, cspec, spec1)
      && (ref01.interp.trans == Decompose.Second);

    forall st: Concrete.State | cspec.init(st)
      ensures Left.New(Monolith.Sign0(sign), delay, duration0).init(ref01.interp.st(st).0)
      ensures Right.New(Monolith.Sign1(sign), delay, duration0).init(ref01.interp.st(st).1)
      ensures spec1.init(ref01.interp.st(st))
    {
      reveal Inductive.Refines();
      assert Inductive.RefinesInit(Inductive.SafeCore(ref01), cspec, spec1, st);
    }

    assert LeftPkg.Sound<Value, Sig, Carrier, A>(Monolith.Sign0(sign), delay, duration0);
    Ref12.Refines1<Value, Sig, Carrier, A>(sign, delay, duration0);
    assert Ref12.MRefines<Value, Sig, Carrier, Copair.T<A, Carrier>>(sign, delay, duration0);

    assert spec1 == Ref12.CSpec(sign, delay, duration0);
    
    var lessf12: Order.T<Carrier> -> Order.T<Copair.T<A, Carrier>> :| true;
    var ref12: Inductive.Refinement :|
      && (ref12.lessf == lessf12 || true)
      && Ref12.LeftPkgInit(Monolith.Sign0(sign), delay, duration0, ref12.interp.st)
      && Inductive.Refines(ref12, spec1, spec2)
      && ref12.interp.trans == Ref12.Refinement1;

    forall st | cspec.init(st)
      ensures spec2.init(ref12.interp.st(ref01.interp.st(st)))
    {
      assert spec1.init(ref01.interp.st(st));
      assert Inductive.RefinesInit(Inductive.SafeCore(ref12), spec1, spec2, ref01.interp.st(st)) by {
        reveal Inductive.Refines();
      }
    }

    assert RightPkg.Sound<Value, Sig, Copair.T<A, Carrier>, A2>(Monolith.Sign1(sign), delay, duration0);

    var lessf23: Order.T<Copair.T<A, Carrier>> -> Order.T<A2> :| true;
    var ref23: Inductive.Refinement :|
      && (ref23.lessf == lessf23 || ref23.lessf != lessf23)
      && RightPkg.Init(Monolith.Sign1(sign), delay, duration0, ref23.interp.st)
      && Inductive.Refines(ref23, spec2, aspec)
      && ref23.interp.trans == RightPkg.Interpret;

    var ref02 := Inductive.Compose(ref01, ref12);
    Inductive.Transitivity(ref01, ref12, cspec, spec1, spec2);
    assert Inductive.Refines(ref02, cspec, spec2);

    var ref03 := Inductive.Compose(ref02, ref23);
    Inductive.Transitivity(ref02, ref23, cspec, spec2, aspec);
    assert Inductive.Refines(ref03, cspec, aspec);

    var ref := ref03.(interp := ref03.interp.(trans := Pkg.Interpret));
    reveal Fn.Equiv();
    Inductive.Congruence(ref03, ref, cspec, aspec);
    assert Inductive.Refines(ref, cspec, aspec);

    assert Decompose.SplitStateEquiv(ref01.interp.st);
    SoundnessInit(sign, delay, duration0, ref.interp.st, ref01.interp.st, ref12.interp.st, ref23.interp.st);
  }
}
