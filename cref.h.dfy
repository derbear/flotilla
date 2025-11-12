include "std.dfy"
include "api.dfy"
include "net.dfy"
include "net2.dfy"

include "pbft.dfy"

include "eref.h.dfy"
include "lref.h.dfy"

module ConcreteCompoundPollBase {
  import Net = Network
  import NetA = SimpleNetwork
  import Impl = ByzantineCompoundVotingRoundImplementation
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

module ConcreteCompoundPoll {
  import Physical = ConcreteCompoundPollBase
  import Impl = ByzantineCompoundVotingRoundImplementation

  import Fn = Function
  import Option

  import Spec = SimpleSpec
  import Decor = Decoration
  import Inductive = SimpleInductive

  import API
  import Net = Network
  import NetD = DecoratedNetwork

  import Monolith = DecoratedNet2Monolith
  import Left = ConcreteEphemeralPoll
  import Right = ConcreteLatentPoll

  type Node<Value(==), Sig> = Impl.Node<Value, Sig>
  type Message<Value(==), Sig> = Impl.Message<Value, Sig>
  type Argument<Value(==), Sig> = Impl.Argument
  type Interface<Value, Sig> = Impl.Private
  
  type State<Value(==), Sig(==)> = Net.State<Node, Message<Value, Sig>>
  type Task<Value(==), Sig> = Net.Task<Message<Value, Sig>>

  type Signer<!Value(==), !Sig> = Net.Signer<Message<Value, Sig>, Sig>

  datatype Transition<Value, Sig> =
    | Stabilize
    | Tick
    | Noop(dest: nat)
    | Fault(dest: nat, tx: API.Transmit<Message<Value, Sig>>)
    | Call(dest: nat, arg: Argument, meta: Option.T<Interface>)
    | Timeout(dest: nat, time: nat, meta: Option.T<Interface>)
    | Message(dest: nat, created: nat, src: nat, msg: Message<Value, Sig>, presig: Sig, meta: Option.T<Interface>)

  function Localize<Value, Sig>(trans: Transition) : Option.T<Interface> {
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

  ghost function Labeler<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, duration0: nat) : NetD.Labeler<Impl.Node<Value, Sig>, Message<Value, Sig>, Argument, Sig, Transition, Interface> {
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

  type Transition2<Value, Sig> = (Transition, (Left.Transition, Right.Transition))

  type Labeler2<!Value(==), !Sig(==)> = Monolith.Labeler<
    Left.Node, Right.Node,
    Left.Message<Value>, Right.Message<Value, Sig>,
    Argument, Left.Argument<Value>, Right.Argument<Value, Sig>,
    Sig,
    Transition, Left.Transition, Right.Transition,
    Interface, Left.Interface<Sig>, Right.Interface<Value, Sig>>

  ghost function DecomposeLabeler<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, duration0: nat) : Labeler2 {
    Monolith.Labeler(
      v := Labeler(sign, delay, duration0),
      0 := Left.Labeler(Monolith.Sign0(sign), delay, duration0),
      1 := Right.Labeler(Monolith.Sign1(sign), delay, duration0))
  }

  ghost function Composite<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, duration0: nat) : Monolith.SpecT<Transition, Left.Transition, Right.Transition, Left.Node, Right.Node, Left.Message<Value>, Right.Message<Value, Sig>> {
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

module CompoundPollPackagePlus {
  import Inductive = SimpleInductive
  import Order

  import Shared = SharedCode

  import Concrete = ConcreteCompoundPoll
  import Abstract = CompoundQuorum

  import Left = ConcreteEphemeralPoll
  import Right = ConcreteLatentPoll

  import LeftPkg = EphemeralPollPackage
  import RightPkg = CompoundPollPackage

  import API2

  ghost function Interpret<Value, Sig>(trans: (Concrete.Transition, (Left.Transition, Right.Transition))) : Abstract.Transition {
    RightPkg.Interpret((LeftPkg.Interpret(trans.1.0), trans.1.1))
  }

  ghost predicate MatchSome(st: Concrete.State, ast: Abstract.State) {
    && Shared.MatchSome(st.nodes, ast.0.nodes)
    && Shared.MatchSome(st.nodes, ast.1.nodes)
  }

  ghost predicate {:opaque} Init<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, duration0: nat, interp: Concrete.State -> Abstract.State) {
    forall st: Concrete.State, ast | Concrete.New(sign, delay, duration0).init(st) && ast == interp(st) :: 
      && ast.0.view == LeftPkg.ComputeView(API2.SplitNodes0(st.nodes))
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
