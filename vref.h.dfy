include "std.dfy"
include "api.dfy"
include "net.dfy"
include "net2.dfy"
include "spec.dfy"
include "pbft.dfy"
include "label.dfy"
include "principle.dfy"

include "cref.h.dfy" 
include "lref.h.dfy"

module ConcreteVoterPollBase {
  import Net = Network
  import NetA = SimpleNetwork
  import Impl = ByzantineGradedVoterImplementation
  import Spec = SimpleSpec

  type State<Value(==), Sig(==)> = Net.State<Impl.Node<Value, Sig>, Impl.Message<Value, Sig>>
  type Transition<Value(==), Sig(==)> = Net.Transition<Impl.Message<Value, Sig>, Impl.Argument, Sig>
  type Task<Value(==), Sig> = Net.Task<Impl.Message<Value, Sig>>

  type T<!Value(==), !Sig(==)> = NetA.T<Impl.Node<Value, Sig>, Impl.Message<Value, Sig>, Impl.Argument, Sig>

  ghost function New<Value(!new), Sig(!new,00)>(sign: Net.Signer<Impl.Message<Value, Sig>, Sig>, delay: nat, duration0: nat) : T {
    NetA.New(delay, sign, Impl.Program(duration0))
  }

  lemma TypeCheck<Value(!new), Sig(!new,00)>(sign: Net.Signer<Impl.Message<Value, Sig>, Sig>, delay: nat, duration0: nat) {
    var spec := New(sign, delay, duration0);
    var check: Spec.T<State, Transition, Task> := spec;
  }
}

module ConcreteVoterPoll {
  import Physical = ConcreteVoterPollBase
  import Impl = ByzantineGradedVoterImplementation
  import ImplLeft = ByzantineCompoundVotingRoundImplementation

  import Fn = Function
  import Option

  import Spec = SimpleSpec
  import Decor = Decoration
  import Inductive = SimpleInductive

  import API
  import Net = Network
  import NetD = DecoratedNetwork

  import Monolith = DecoratedNet2Monolith
  import Left = ConcreteCompoundPoll
  import Right = ConcreteEphemeralPoll

  type Node<Value(==), Sig> = Impl.Node<Value, Sig>
  type Message<Value(==), Sig> = Impl.Message<Value, Sig>
  type Argument<Value(==), Sig> = Impl.Argument<Value, Sig>
  type Interface<Value, Sig> = Impl.Metadata<Value, Sig>
  
  type State<Value(==), Sig(==)> = Net.State<Node, Message<Value, Sig>>
  type Task<Value(==), Sig> = Net.Task<Message<Value, Sig>>

  type Signer<!Value(==), !Sig> = Net.Signer<Message<Value, Sig>, Sig>

  datatype Transition<Value, Sig> =
    | Stabilize
    | Tick
    | Noop(dest: nat)
    | Fault(dest: nat, tx: API.Transmit<Message<Value, Sig>>)
    | Call(dest: nat, arg: Argument<Value, Sig>, meta: Option.T<Interface<Value, Sig>>)
    | Timeout(dest: nat, time: nat, meta: Option.T<Interface<Value, Sig>>)
    | Message(dest: nat, created: nat, src: nat, msg: Message<Value, Sig>, presig: Sig, meta: Option.T<Interface<Value, Sig>>)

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

          if trans.l.Call? then
            if trans.l.arg.Claim? then
              Call(trans.dest, trans.l.arg, meta)
            else
              Call(trans.dest, trans.l.arg, meta)
          else if trans.l.Timeout? then
            Timeout(trans.dest, trans.l.time, meta)
          else
            assert trans.l.Message?;
            Message(trans.dest, trans.l.created, trans.l.src, trans.l.msg, trans.l.presig, meta)
  }

  type T<!Value(==), !Sig> = Spec.T<State, Transition, Task>

  ghost function Decoration<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, duration0: nat) : Decor.Refinement<Physical.State, Physical.Transition, Transition> {
    Decor.Refinement(relabel := Relabel(sign, delay, duration0), base := Base)
  }

  ghost function Labeler<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, duration0: nat) : NetD.Labeler<Impl.Node<Value, Sig>, Message<Value, Sig>, Argument<Value, Sig>, Sig, Transition, Interface<Value, Sig>> {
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

  type Transition2<Value, Sig> = (Transition, (Left.Transition2, Right.Transition))

  type Labeler2<!Value(==), !Sig(==)> = Monolith.Labeler<
    Left.Node, Right.Node,
    Left.Message<Value, Sig>, Right.Message<Value>,
    Argument, Left.Argument<Value, Sig>, Right.Argument<Value>,
    Sig,
    Transition, Left.Transition2, Right.Transition,
    Interface<Value, Sig>, Left.Interface<Value, Sig>, Right.Interface<Sig>>

  ghost function DecomposeLabeler<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, duration0: nat) : Labeler2 {
    var lblr := Monolith.Embed(Monolith.Sign0(sign), ImplLeft.Coupling(duration0), Left.DecomposeLabeler(Monolith.Sign0(sign), delay, duration0));
    Monolith.Labeler(
      v := Labeler(sign, delay, duration0),
      0 := lblr,
      1 := Right.Labeler(Monolith.Sign1(sign), delay, duration0))
  }

  ghost function Composite<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, duration0: nat) : Monolith.SpecT<Transition, Left.Transition2, Right.Transition, Left.Node, Right.Node, Left.Message<Value, Sig>, Right.Message<Value>> {
    Monolith.Decorated(delay, sign, Impl.Coupling(duration0), DecomposeLabeler(sign, delay, duration0))
  }

  lemma Decorates<Value(!new), Sig(!new,00), Carrier(!new)>(sign: Signer, delay: nat, duration0: nat)
    ensures Decor.RefinesT(Decoration(sign, delay, duration0), Physical.New(sign, delay, duration0), Fn.Identity<Carrier>)
  {
    reveal NetD.Refines();
    reveal NetD.ConsistentInterface();
    NetD.DecoratesT(sign, Physical.New(sign, delay, duration0), Labeler(sign, delay, duration0), Fn.Identity<Carrier>);
  }

  lemma Refines<Value(!new), Sig(!new,00), Carrier(!new)>(sign: Signer, delay: nat, duration0: nat)
    ensures Inductive.Refines(
      Inductive.IdentityRefinementT(Fn.Identity<Carrier>),
      Decorated(sign, delay, duration0),
      New(sign, delay, duration0))
  {
    reveal NetD.Refines();
    reveal NetD.ConsistentInterface();
    NetD.SoundnessT(sign, Physical.New(sign, delay, duration0), Labeler(sign, delay, duration0), Fn.Identity<Carrier>);
  }
}

module VoterQuorum {
  import Copair

  import Left = CompoundQuorum
  import Right = EphemeralQuorum

  import BaseSpec = SimpleSpec

  import Pair = SpecPair

  type State<Value> = (Left.State, Right.State)
  type Transition<Value> = (Left.Transition, Right.Transition)
  type Task<Value> = Copair.T<Left.Task, Right.Task>

  predicate {:opaque} HonestMatch(st: State) {
    && (|st.0.0.nodes| == |st.1.nodes|)
    && (forall i: nat | i < |st.0.0.nodes| :: st.0.0.nodes[i].Some? == st.1.nodes[i].Some?)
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

      // && (trans.1.Tick? && Right.TimelyPending(st.0.0) ==> st.1.decision.Unanimous? || st.1.deadline.None?)



      // TODO needed?
      // && (trans.0.0.Tick? && st.0.0.stable && st.0.0.decision.Unanimous? && st.0.0.decision.sendt + st.0.0.delay < st.0.0.time ==> st.1.decision.Unanimous? || st.1.deadline.None?)

      // && (trans.0.1.Done? ==> (st.0.0.decision.Provisional? || st.0.0.decision.Unanimous?) || st.1.decision.Failed?)
      // && (trans.0.1.Done? && (st.1.decision.Provisional? || st.1.decision.Unanimous?) ==> trans.0.1.entry)

      // && (trans.0.1.Start? && trans.0.1.status.Fixed? ==> (st.1.decision.Provisional? || st'.1.decision.Unanimous?) && (st'.0.1.reg.Some?))
  }

  ghost predicate TransInvar(trans: Transition) {
    && (trans.0.0.Stabilize? == trans.1.Stabilize?)
    && (trans.0.0.Tick? == trans.1.Tick?)

    && (trans.0.0.Done? && trans.0.0.allq ==> (trans.1.Noop? && trans.1.stopped) || (trans.1.Decide? && ((trans.1.decision.Provisional? && trans.1.stopped) || trans.1.decision.Unanimous?)))

    && (trans.0.0.Done? && trans.0.0.allq && trans.1.Decide? && trans.1.decision.Unanimous? ==> (trans.1.decision.v == trans.0.0.val))
    && (trans.0.0.Done? && trans.0.0.hasq && trans.1.Decide? && (trans.1.decision.Unanimous? || trans.1.decision.Provisional?) ==> (trans.1.decision.v == trans.0.0.val))

    && ((trans.0.0.Decide? && (trans.0.0.decision.Provisional? || trans.0.0.decision.Unanimous?)) ==> trans.1.Noop?)

    && (trans.1.Decide? ==> (trans.0.0.Done? || trans.0.0.Timeout? || trans.0.0.Decide? || trans.0.0.Noop?))
    && (trans.1.Decide? && (trans.1.decision.Unanimous? || trans.1.decision.Provisional?) ==> !trans.0.0.Timeout?)

    && (trans.1.Decide? && (trans.1.decision.Unanimous? || trans.1.decision.Provisional?) ==> !trans.0.0.Noop?)
    && (trans.1.Decide? && (trans.1.decision.Unanimous? || trans.1.decision.Provisional?) && trans.0.0.Done? ==> (trans.0.0.val == trans.1.decision.v))

    && ((trans.1.Decide? && trans.1.decision.Failed?) ==> (((trans.0.1.Set? || trans.0.1.MaybeOpen? || trans.0.1.Done?) && trans.0.1.nullok)))
    && ((trans.1.Decide? && trans.1.decision.Failed?) <== ((trans.0.1.Set? && trans.0.1.nullok)))

    && (trans.1.Decide? && trans.1.decision.Failed? ==> trans.0.0.Timeout? || (trans.0.0.Decide? && trans.0.0.decision.Failed?))

    && ((trans.1.Decide? && (trans.1.decision.Provisional? || trans.1.decision.Unanimous?)) == (trans.0.1.Fix? && trans.0.1.fixed))
    // && (trans.1.Decide? && (trans.1.decision.Provisional? || trans.1.decision.Unanimous?) ==> (trans.0.1.Start? || trans.0.1.MaybeOpen?) && !trans.0.1.allx)
    && (trans.1.Decide? && trans.1.decision.Failed? ==> (trans.0.1.Set? || trans.0.1.Done? || ((trans.0.1.Start? || trans.0.1.MaybeOpen?) && trans.0.1.open)))

    // && (trans.1.Decide? && trans.1.decision.Unanimous? ==> trans.0.1.phase.Active?)

    && (trans.1.Timeout? ==> (trans.0.0.Timeout? || trans.0.0.Decide? || trans.0.0.Done? || trans.0.0.Noop?))
    && (trans.1.Timeout? && trans.1.deadline.None? ==> (trans.0.1.Start? || trans.0.1.MaybeOpen?) || trans.0.1.Done? || trans.0.1.Noop? || trans.0.1.Set?)

    // && (trans.1.Done? ==> (trans.0.1.Start? || trans.0.1.MaybeOpen?) && trans.0.1.openm && !trans.0.1.allx)
    && (trans.1.Done? ==> trans.0.1.Noop?)
    && (trans.1.Done? ==> trans.0.0.Noop?) // && (trans.1.entry ==> (trans.0.0.reg.Some?))) //  && (trans.1.msg.slot.val == trans.0.0.reg.v))))

    && (trans.0.1.Set? ==> (trans.1.Decide? && trans.1.decision.Failed?) || trans.1.Timeout?)

    && (trans.0.1.Done? ==> trans.1.Noop? || trans.1.Timeout? || (trans.1.Decide? && trans.1.decision.Failed?))
    // && (trans.0.1.Done? && trans.0.1.entry.AuthEntry? ==> !trans.1.Decide? && trans.1.reg.Some? && trans.0.1.entry.val == trans.1.reg.v)


    && (Right.DeadlinesMatch(trans.1) == Right.DeadlinesMatch(trans.0.0))
    && (!Right.DeadlinesMatch(trans.1) ==> (Right.ExtractDeadline(trans.1) == Right.ExtractDeadline(trans.0.0)))

    // && ((trans.1.Decide? && (trans.1.decision.Provisional? || trans.1.decision.Unanimous?)) == ((trans.0.1.Start? || trans.0.1.MaybeOpen?) && trans.0.1.fixed))
    && ((trans.1.Decide? && trans.1.decision.Failed?) == ((trans.0.1.MaybeOpen? || trans.0.1.Set? || trans.0.1.Done?) && trans.0.1.nullok))
  }

  ghost function New<Value(!new)>(delay: nat, duration0: nat)
    : BaseSpec.T<State, Transition, Copair.T<Left.Task, Right.Task>>
  {
    var lspec := Left.New(delay, duration0);
    var rspec := Right.New(delay, duration0);
    var pspec := Pair.Spec(lspec, rspec);

    pspec.(init := Init(pspec.init), invar := Invar(pspec.next, pspec.invar))
  }
}

module VoterPollPackage {
  import Inductive = SimpleInductive
  import Order

  import Shared = SharedCode

  import Concrete = ConcreteVoterPoll
  import Abstract = VoterQuorum

  import Left = ConcreteCompoundPoll
  import Right = ConcreteEphemeralPoll

  import LeftPkg = CompoundPollPackagePlus
  import RightPkg = EphemeralPollPackage

  import API2

  ghost function Interpret<Value, Sig>(trans: (Concrete.Transition, (Left.Transition2, Right.Transition))) : Abstract.Transition {
    (LeftPkg.Interpret(trans.1.0), RightPkg.Interpret(trans.1.1))
  }

  ghost predicate MatchSome(st: Concrete.State, ast: Abstract.State) {
    && Shared.MatchSome(st.nodes, ast.0.0.nodes)
    && Shared.MatchSome(st.nodes, ast.0.1.nodes)
    && Shared.MatchSome(st.nodes, ast.1.nodes)
  }

  ghost predicate {:opaque} Init<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, duration0: nat, interp: Concrete.State -> Abstract.State) {
    forall st, ast | Concrete.New(sign, delay, duration0).init(st) && ast == interp(st) :: 
      && ast.0.0.view == RightPkg.ComputeView(API2.SplitNodes0(API2.SplitNodes0(st.nodes)))
      && ast.1.view == RightPkg.ComputeView(API2.SplitNodes1(st.nodes))
      && MatchSome(st, ast)
  }

  ghost predicate Sound<Value(!new), Sig(!new,00), ConcreteCarrier(!new), AbstractCarrier(!new)>(
    sign: Concrete.Signer,
    delay: nat,
    duration0: nat)
  {
    exists ref: Inductive.Refinement :: 
      var lessf: Order.T<ConcreteCarrier> -> Order.T<AbstractCarrier> :| true;
      var cspec := Concrete.Composite(sign, delay, duration0);
      && (ref.lessf == lessf || true)
      && Inductive.Refines(ref, cspec, Abstract.New(delay, duration0))
      && Init(sign, delay, duration0, ref.interp.st)
      && ref.interp.trans == Interpret
  }
}
