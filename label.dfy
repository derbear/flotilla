include "std.dfy"
include "spec.dfy"
include "principle.dfy"
include "measure.dfy"

// module SpecLabel {
//   import Contextual = SpecContextual

//   type Refinement<!ConcreteTransition, AbstractionTransition> = ConcreteTransition -> AbstractionTransition

//   ghost predicate Matches<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask, AbstractState, AbstractTransition, AbstractTask>(xref: Contextual.Refinement, ref: Refinement<ConcreteTransition, AbstractTransition>) {
//     forall st, trans :: xref.interp(st, trans).1 == ref(trans)
//   }
// }

// module Force {
//   import Order

//   import Fn = Function
//   import Spec = SimpleSpec
//   import Inductive = SimpleInductive
//   import Abstraction = SimpleSpecAbstraction

//   type T<!ConcreteTransition, AbstractTransition> = ConcreteTransition -> AbstractTransition

//   ghost predicate Refines<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(pref: T<ConcreteTransition, AbstractTransition>, cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>, aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>) {
//     exists ref: Inductive.Refinement<ConcreteState, ConcreteTransition, ConcreteTask, ConcreteCarrier, AbstractState, AbstractTransition, AbstractTask, AbstractCarrier> ::
//       && Inductive.Refines(ref, cspec, aspec)
//       && (ref.interp.trans == pref)
//   }

//   datatype Carrier<ConcreteCarrier, AbstractCarrier> = Carrier

//   ghost predicate RefinesT<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(pref: T<ConcreteTransition, AbstractTransition>, cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>, aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>, dummy: Carrier<ConcreteCarrier, AbstractCarrier>) {
//     Refines<ConcreteState, ConcreteTransition, ConcreteTask, ConcreteCarrier, AbstractState, AbstractTransition, AbstractTask, AbstractCarrier>(pref, cspec, aspec)
//   }

//   lemma CompatibilityHelper<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(ref: Inductive.Refinement, ref': Inductive.Refinement)
//     requires ref' == ref.(interp := ref.interp.(trans := ref'.interp.trans))
//     requires forall trans :: ref.interp.trans(trans) == ref'.interp.trans(trans)
//     ensures forall spec1, spec2 :: Inductive.Refines(ref, spec1, spec2) ==> Inductive.Refines(ref', spec1, spec2)
//   {
//     forall spec1, spec2
//       ensures Inductive.Refines(ref, spec1, spec2) ==> Inductive.Refines(ref', spec1, spec2)
//     {
//       var cspec := spec1;
//       var aspec := spec2;

//       reveal Inductive.Refines();
//       if Inductive.Refines(ref, spec1, spec2) {
//         assert (forall less :: Order.WellFounded(less) ==> Order.WellFounded(ref.lessf(less)));
//         assert (forall st :: Inductive.RefinesInit(Inductive.SafeCore(ref), cspec, aspec, st));
//         assert (forall st, trans :: Inductive.RefinesLocal(Inductive.SafeCore(ref), cspec, aspec, st, trans));
//         assert (forall less, atask, st, st', trans, trans', mu, mu' :: Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu'));

//         forall st
//           ensures Inductive.RefinesInit(Inductive.SafeCore(ref'), cspec, aspec, st)
//         {
//           assert Inductive.RefinesInit(Inductive.SafeCore(ref), cspec, aspec, st);
//         }

//         forall st, trans
//           ensures Inductive.RefinesLocal(Inductive.SafeCore(ref'), cspec, aspec, st, trans)
//         {
//           assert Inductive.RefinesLocal(Inductive.SafeCore(ref), cspec, aspec, st, trans);
//         }

//         forall less, atask, st, st', trans, trans', mu, mu'
//           ensures Inductive.RefinesTask(ref', cspec, aspec, less, atask, st, st', trans, trans', mu, mu')
//         {
//           assert Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu');
//         }
//       }
//     }
//   }

//   lemma Compatibility<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(ref: Inductive.Refinement, ref': Inductive.Refinement)
//     requires ref' == ref.(interp := ref.interp.(trans := ref'.interp.trans))
//     requires forall trans :: ref.interp.trans(trans) == ref'.interp.trans(trans)
//     ensures forall spec1, spec2 :: Inductive.Refines(ref, spec1, spec2) == Inductive.Refines(ref', spec1, spec2)
//   {
//     CompatibilityHelper(ref, ref');
//     CompatibilityHelper(ref', ref);
//   }

// }

module Relabel {
  import Fn = Function
  import Base = SimpleSpec
  import Inductive = SpecInductive
  import Order

  datatype Refinement<!State, !Transition0, !Transition1> = Refinement(
    interp: (State, Transition0) -> Transition1,
    invert: (State, Transition1) -> Transition0)

  function Next<State, Transition0, Transition1>(invert: (State, Transition1) -> Transition0, next: (State, Transition0) -> State) : (State, Transition1) -> State {
    (st: State, trans: Transition1) => next(st, invert(st, trans))
  }

  function Invar<State, Transition0, Transition1>(invert: (State, Transition1) -> Transition0, invar: (State, Transition0) -> bool) : (State, Transition1) -> bool {
    (st: State, trans: Transition1) => invar(st, invert(st, trans))
  }

  function Fair<State, Transition0, Transition1, Task>(invert: (State, Transition1) -> Transition0, fair: (Task, State, Transition0) -> bool) : (Task, State, Transition1) -> bool {
    (task: Task, st: State, trans: Transition1) => fair(task, st, invert(st, trans))
  }

  function Spec<State, Transition0, Task, Transition1>(invert: (State, Transition1) -> Transition0, spec: Base.T<State, Transition0, Task>) : Base.T<State, Transition1, Task> {
    Base.T(init := spec.init, next := Next(invert, spec.next), invar := Invar(invert, spec.invar), fair := Fair(invert, spec.fair))
  }
  
  function Interpret<State, Transition0, Transition1>(interp: (State, Transition0) -> Transition1) : (State, Transition0) -> (State, Transition1) {
    (st: State, trans0: Transition0) => (st, interp(st, trans0))
  }

  function Measure<State, Transition0, Transition1, Task, Carrier>(less: Order.T<Carrier>, task: Task, st: State, trans0: Transition0, mu: Task -> Carrier) : Carrier {
    mu(task)
  }

  function Embed<State, Transition0, Transition1, Task, Carrier>(ref: Refinement<State, Transition0, Transition1>) : Inductive.Refinement<State, Transition0, Task, Carrier, State, Transition1, Task, Carrier> {
    Inductive.Refinement(
      lessf := Fn.Identity,
      interp := Interpret(ref.interp),
      measure := Measure<State, Transition0, Transition1, Task, Carrier>,
      invar := Fn.Arity12(Fn.Constant(true)))
  }

  predicate Inverts<State, Transition0(==), Transition1>(ref: Refinement<State, Transition0, Transition1>, st: State, trans0: Transition0) {
    ref.invert(st, ref.interp(st, trans0)) == trans0
  }

  ghost predicate {:opaque} Inverse<State(!new), Transition0(!new), Transition1>(ref: Refinement<State, Transition0, Transition1>) {
    forall st, trans0 :: Inverts(ref, st, trans0)
  }

  lemma Refines<State(!new), Transition0(!new), Transition1(!new), Task(!new), Carrier(!new)>(ref: Refinement<State, Transition0, Transition1>, spec: Base.T<State, Transition0, Task>)
    requires Inverse(ref)
    ensures Inductive.Refines(Embed<State, Transition0, Transition1, Task, Carrier>(ref), Base.Embed(spec), Base.Embed(Spec(ref.invert, spec)))
  {
    reveal Inductive.Refines();
    forall st, trans0
      ensures ref.invert(st, ref.interp(st, trans0)) == trans0
    {
      reveal Inverse();
      assert Inverts(ref, st, trans0);
    }
  }
}

module Reimplement {
  import Fn = Function
  import Base = SimpleSpec
  import Inductive = SimpleInductive
  import Abstraction = SimpleSpecAbstraction
  import Order

  datatype Refinement<!State0, !State1> = Refinement(
    interp: State0 -> State1,
    invert: State1 -> State0)

  function Init<State0, State1(==)>(interp: State0 -> State1, invert: State1 -> State0, init: State0 -> bool) : State1 -> bool {
    (st: State1) => init(invert(st)) && (interp(invert(st)) == st)
  }

  function Next<State0, State1, Transition>(interp: State0 -> State1, invert: State1 -> State0, next: (State0, Transition) -> State0) : (State1, Transition) -> State1 {
    (st: State1, trans: Transition) => interp(next(invert(st), trans))
  }

  function Invar<State0, State1(==), Transition>(interp: State0 -> State1, invert: State1 -> State0, invar: (State0, Transition) -> bool) : (State1, Transition) -> bool {
    (st: State1, trans: Transition) => invar(invert(st), trans) && (interp(invert(st)) == st)
  }

  function Fair<State0, State1, Transition, Task>(invert: State1 -> State0, fair: (Task, State0, Transition) -> bool) : (Task, State1, Transition) -> bool {
    (task: Task, st: State1, trans: Transition) => fair(task, invert(st), trans)
  }

  function Spec<State0, State1(==), Transition, Task>(ref: Refinement<State0, State1>, spec: Base.T<State0, Transition, Task>) : Base.T<State1, Transition, Task> {
    Base.T(init := Init(ref.interp, ref.invert, spec.init), next := Next(ref.interp, ref.invert, spec.next), invar := Invar(ref.interp, ref.invert, spec.invar), fair := Fair(ref.invert, spec.fair))
  }

  function Measure<State0, State1, Transition, Task, Carrier>(less: Order.T<Carrier>, task: Task, st: State0, trans: Transition, mu: Task -> Carrier) : Carrier {
    mu(task)
  }

  function Embed<State0, State1, Transition, Task, Carrier>(ref: Refinement<State0, State1>) : Inductive.Refinement<State0, Transition, Task, Carrier, State1, Transition, Task, Carrier> {
    Inductive.Refinement(
      lessf := Fn.Identity,
      interp := Abstraction.T(st := ref.interp, trans := Fn.Identity),
      measure := Measure<State0, State1, Transition, Task, Carrier>,
      invar := Fn.Constant(true))
  }

  function EmbedT<State0, State1, Transition, Task, Carrier>(ref: Refinement<State0, State1>, dummy: Carrier -> Carrier) : Inductive.Refinement<State0, Transition, Task, Carrier, State1, Transition, Task, Carrier> {
    Embed(ref)
  }

  predicate Inverts<State0(==), State1>(ref: Refinement<State0, State1>, st: State0) {
    ref.invert(ref.interp(st)) == st
  }

  ghost predicate {:opaque} Inverse<State0(!new), State1(!new)>(ref: Refinement<State0, State1>) {
    forall st :: Inverts(ref, st)
  }

  lemma Refines<State0(!new), State1(!new), Transition(!new), Task(!new), Carrier(!new)>(ref: Refinement<State0, State1>, spec: Base.T<State0, Transition, Task>)
    requires Inverse(ref)
    ensures Inductive.Refines(Embed<State0, State1, Transition, Task, Carrier>(ref), spec, Spec(ref, spec))
  {
    reveal Inductive.Refines();
    forall st
      ensures ref.invert(ref.interp(st)) == st
    {
      reveal Inverse();
      assert Inverts(ref, st);
    }
  }

  lemma RefinesT<State0(!new), State1(!new), Transition(!new), Task(!new), Carrier(!new)>(ref: Refinement<State0, State1>, spec: Base.T<State0, Transition, Task>, id: Carrier -> Carrier)
    requires Inverse(ref)
    ensures Inductive.Refines(EmbedT<State0, State1, Transition, Task, Carrier>(ref, id), spec, Spec(ref, spec))
  {
    Refines<State0, State1, Transition, Task, Carrier>(ref, spec);
  }
}

module Refit {
  import Fn = Function
  import Base = SimpleSpec
  import Inductive = SimpleInductive
  import Abstraction = SimpleSpecAbstraction
  import Order

  datatype Refinement<!Transition0, !Transition1> = Refinement(
    interp: Transition0 -> Transition1,
    invert: Transition1 -> Transition0)

  function Next<State, Transition0, Transition1>(invert: Transition1 -> Transition0, next: (State, Transition0) -> State) : (State, Transition1) -> State {
    (st: State, trans: Transition1) => next(st, invert(trans))
  }

  function Invar<State, Transition0, Transition1(==)>(interp: Transition0 -> Transition1, invert: Transition1 -> Transition0, invar: (State, Transition0) -> bool) : (State, Transition1) -> bool {
    (st: State, trans: Transition1) => invar(st, invert(trans)) && (interp(invert(trans)) == trans)
  }

  function Fair<State, Transition0, Transition1, Task>(invert: Transition1 -> Transition0, fair: (Task, State, Transition0) -> bool) : (Task, State, Transition1) -> bool {
    (task: Task, st: State, trans: Transition1) => fair(task, st, invert(trans))
  }

  function Spec<State, Transition0, Task, Transition1(==)>(ref: Refinement<Transition0, Transition1>, spec: Base.T<State, Transition0, Task>) : Base.T<State, Transition1, Task> {
    Base.T(init := spec.init, next := Next(ref.invert, spec.next), invar := Invar(ref.interp, ref.invert, spec.invar), fair := Fair(ref.invert, spec.fair))
  }
  
  // function Interpret<State, Transition0, Transition1>(interp: Transition0 -> Transition1) : (State, Transition0) -> (State, Transition1) {
  //   (st: State, trans0: Transition0) => (st, interp(trans0))
  // }

  function Measure<State, Transition0, Transition1, Task, Carrier>(less: Order.T<Carrier>, task: Task, st: State, trans0: Transition0, mu: Task -> Carrier) : Carrier {
    mu(task)
  }

  function Embed<State, Transition0, Transition1, Task, Carrier>(ref: Refinement<Transition0, Transition1>) : Inductive.Refinement<State, Transition0, Task, Carrier, State, Transition1, Task, Carrier> {
    Inductive.Refinement(
      lessf := Fn.Identity,
      interp := Abstraction.T(st := Fn.Identity, trans := ref.interp),
      measure := Measure<State, Transition0, Transition1, Task, Carrier>,
      invar := Fn.Constant(true))
  }

  function EmbedT<State, Transition0, Transition1, Task, Carrier>(ref: Refinement<Transition0, Transition1>, dummy: Carrier -> Carrier) : Inductive.Refinement<State, Transition0, Task, Carrier, State, Transition1, Task, Carrier> {
    Embed(ref)
  }

  predicate Inverts<Transition0(==), Transition1>(ref: Refinement<Transition0, Transition1>, trans0: Transition0) {
    ref.invert(ref.interp(trans0)) == trans0
  }

  // ghost predicate {:opaque} Inverse<Transition0(!new), Transition1>(ref: Refinement<Transition0, Transition1>, cond: Transition0 -> bool) {
  //   forall trans0 | cond(trans0) :: Inverts(ref, trans0)
  // }

  // ghost predicate {:opaque} TransInvar<State(!new), Transition0(!new), Task(!new)>(spec: Base.T<State, Transition0, Task>, cond: Transition0 -> bool) {
  //   forall st, trans | spec.invar(st, trans) :: cond(trans)
  // }

  ghost predicate {:opaque} Inverse<State(!new), Transition0(!new), Transition1, Task(!new)>(ref: Refinement<Transition0, Transition1>, spec: Base.T<State, Transition0, Task>) {
    forall st, trans | spec.invar(st, trans) :: Inverts(ref, trans)
  }

  lemma Refines<State(!new), Transition0(!new), Transition1(!new), Task(!new), Carrier(!new)>(ref: Refinement<Transition0, Transition1>, spec: Base.T<State, Transition0, Task>)
    requires Inverse(ref, spec)
    // requires TransInvar(spec, cond)
    ensures Inductive.Refines(Embed<State, Transition0, Transition1, Task, Carrier>(ref), spec, Spec(ref, spec))
  {
    reveal Inductive.Refines();
    reveal Inverse();
    // forall trans0 | cond(trans0)
    //   ensures ref.invert(ref.interp(trans0)) == trans0
    // {
    //   reveal Inverse();
    //   assert Inverts(ref, trans0);
    // }
    // reveal TransInvar();
    // assert forall st, trans | spec.invar(st, trans) :: cond(trans);
  }

  lemma RefinesT<State(!new), Transition0(!new), Transition1(!new), Task(!new), Carrier(!new)>(ref: Refinement<Transition0, Transition1>, spec: Base.T<State, Transition0, Task>, id: Carrier -> Carrier)
    requires Inverse(ref, spec)
    // requires TransInvar(spec, cond)
    ensures Inductive.Refines(EmbedT<State, Transition0, Transition1, Task, Carrier>(ref, Fn.Identity<Carrier>), spec, Spec(ref, spec))
  {
    Refines<State, Transition0, Transition1, Task, Carrier>(ref, spec);
  }
}

module Retask {
  import Fn = Function
  import Base = SimpleSpec
  import Inductive = SimpleInductive
  import Abstraction = SimpleSpecAbstraction
  import Order

  datatype Refinement<!Task0, !Task1> = Refinement(
    interp: Task0 -> Task1,
    invert: Task1 -> Task0)

  function Fair<State, Transition, Task0, Task1>(invert: Task1 -> Task0, fair: (Task0, State, Transition) -> bool) : (Task1, State, Transition) -> bool {
    (task: Task1, st: State, trans: Transition) => fair(invert(task), st, trans)
  }

  function Spec<State, Transition, Task0, Task1>(invert: Task1 -> Task0, spec: Base.T<State, Transition, Task0>) : Base.T<State, Transition, Task1> {
    Base.T(init := spec.init, next := spec.next, invar := spec.invar, fair := Fair(invert, spec.fair))
  }

  function Measure<State, Transition, Task0, Task1, Carrier>(invert: Task1 -> Task0) : (Order.T<Carrier>, Task1, State, Transition, Task0 -> Carrier) -> Carrier {
    (less: Order.T<Carrier>, task: Task1, st: State, trans: Transition, mu: Task0 -> Carrier) =>
      mu(invert(task))
  }

  function Embed<State, Transition, Task0, Task1, Carrier>(ref: Refinement<Task0, Task1>) : Inductive.Refinement<State, Transition, Task0, Carrier, State, Transition, Task1, Carrier> {
    Inductive.Refinement(
      lessf := Fn.Identity,
      interp := Abstraction.T(st := Fn.Identity, trans := Fn.Identity),
      measure := Measure<State, Transition, Task0, Task1, Carrier>(ref.invert),
      invar := Fn.Constant(true))
  }

  function EmbedT<State, Transition, Task0, Task1, Carrier>(ref: Refinement<Task0, Task1>, dummy: Carrier -> Carrier) : Inductive.Refinement<State, Transition, Task0, Carrier, State, Transition, Task1, Carrier> {
    Embed<State, Transition, Task0, Task1, Carrier>(ref)
  }

  predicate Inverts<Task0(==), Task1>(ref: Refinement<Task0, Task1>, task: Task0) {
    ref.invert(ref.interp(task)) == task
  }

  ghost predicate {:opaque} Inverse<Task0(!new), Task1(!new)>(ref: Refinement<Task0, Task1>) {
    forall task :: Inverts(ref, task)
  }

  lemma Refines<State(!new), Transition(!new), Task0(!new), Task1(!new), Carrier(!new)>(ref: Refinement<Task0, Task1>, spec: Base.T<State, Transition, Task0>)
    requires Inverse(ref)
    ensures Inductive.Refines(Embed<State, Transition, Task0, Task1, Carrier>(ref), spec, Spec(ref.invert, spec))
  {
    reveal Inductive.Refines();
    forall task
      ensures ref.invert(ref.interp(task)) == task
    {
      reveal Inverse();
      assert Inverts(ref, task);
    }
  }

  lemma RefinesT<State(!new), Transition(!new), Task0(!new), Task1(!new), Carrier(!new)>(ref: Refinement<Task0, Task1>, spec: Base.T<State, Transition, Task0>, dummy: Carrier -> Carrier)
    requires Inverse(ref)
    ensures Inductive.Refines(EmbedT<State, Transition, Task0, Task1, Carrier>(ref, dummy), spec, Spec(ref.invert, spec))
  {
    Refines<State, Transition, Task0, Task1, Carrier>(ref, spec);
  }
}

module Decoration {
  import Fn = Function
  import Base = SimpleSpec
  import Inductive = SpecInductive
  import Order

  datatype Refinement<!State, !Transition0, !Transition1> = Refinement(
    relabel: (State, Transition0) -> Transition1,
    base: Transition1 -> Transition0)

  function Next<State, Transition0, Transition1>(invert: Transition1 -> Transition0, next: (State, Transition0) -> State) : (State, Transition1) -> State {
    (st: State, trans: Transition1) => next(st, invert(trans))
  }

  function Invar<State, Transition0, Transition1(==)>(interp: (State, Transition0) -> Transition1, invert: Transition1 -> Transition0, invar: (State, Transition0) -> bool) : (State, Transition1) -> bool {
    (st: State, trans: Transition1) => invar(st, invert(trans)) && (trans == interp(st, invert(trans)))
  }

  function Fair<State, Transition0, Transition1, Task>(invert: Transition1 -> Transition0, fair: (Task, State, Transition0) -> bool) : (Task, State, Transition1) -> bool {
    (task: Task, st: State, trans: Transition1) => fair(task, st, invert(trans))
  }

  function Spec<State, Transition0, Task, Transition1(==)>(ref: Refinement<State, Transition0, Transition1>, spec: Base.T<State, Transition0, Task>) : Base.T<State, Transition1, Task> {
    Base.T(init := spec.init, next := Next(ref.base, spec.next), invar := Invar(ref.relabel, ref.base, spec.invar), fair := Fair(ref.base, spec.fair))
  }
  
  function Interpret<State, Transition0, Transition1>(interp: (State, Transition0) -> Transition1) : (State, Transition0) -> (State, Transition1) {
    (st: State, trans0: Transition0) => (st, interp(st, trans0))
  }

  function Measure<State, Transition0, Transition1, Task, Carrier>(less: Order.T<Carrier>, task: Task, st: State, trans0: Transition0, mu: Task -> Carrier) : Carrier {
    mu(task)
  }

  function Embed<State, Transition0, Transition1, Task, Carrier>(ref: Refinement<State, Transition0, Transition1>) : Inductive.Refinement<State, Transition0, Task, Carrier, State, Transition1, Task, Carrier> {
    Inductive.Refinement(
      lessf := Fn.Identity,
      interp := Interpret(ref.relabel),
      measure := Measure<State, Transition0, Transition1, Task, Carrier>,
      invar := Fn.Arity12(Fn.Constant(true)))
  }

  predicate Inverts<State, Transition0(==), Transition1>(ref: Refinement<State, Transition0, Transition1>, st: State, trans0: Transition0) {
    ref.base(ref.relabel(st, trans0)) == trans0
  }

  ghost predicate {:opaque} Inverse<State(!new), Transition0(!new), Transition1>(ref: Refinement<State, Transition0, Transition1>) {
    forall st, trans0 :: Inverts(ref, st, trans0)
  }

  ghost predicate Refines<State(!new), Transition0(!new), Transition1(!new), Task(!new), Carrier(!new)>(
    ref: Refinement<State, Transition0, Transition1>,
    spec: Base.T<State, Transition0, Task>)
  {
    Inductive.Refines(Embed<State, Transition0, Transition1, Task, Carrier>(ref), Base.Embed(spec), Base.Embed(Spec(ref, spec)))
  }

  ghost predicate RefinesT<State(!new), Transition0(!new), Transition1(!new), Task(!new), Carrier(!new)>(
    ref: Refinement<State, Transition0, Transition1>,
    spec: Base.T<State, Transition0, Task>,
    idc: Carrier -> Carrier)
  {
    Refines<State, Transition0, Transition1, Task, Carrier>(ref, spec)
    // Inductive.Refines(Embed<State, Transition0, Transition1, Task, Carrier>(ref), Base.Embed(spec), Base.Embed(Spec(ref, spec)))
  }

  lemma Soundness<State(!new), Transition0(!new), Transition1(!new), Task(!new), Carrier(!new)>(ref: Refinement<State, Transition0, Transition1>, spec: Base.T<State, Transition0, Task>)
    requires Inverse(ref)
    ensures Refines<State, Transition0, Transition1, Task, Carrier>(ref, spec)
    // ensures Inductive.Refines(Embed<State, Transition0, Transition1, Task, Carrier>(ref), Base.Embed(spec), Base.Embed(Spec(ref.relabel, ref.base, spec)))
  {
    reveal Inductive.Refines();
    forall st, trans0
      ensures ref.base(ref.relabel(st, trans0)) == trans0
    {
      reveal Inverse();
      assert Inverts(ref, st, trans0);
    }
  }
}

module Redecoration {
  import Order
  import Spec = SimpleSpec
  import Inductive = SimpleInductive
  import Abstraction = SimpleSpecAbstraction
  import Decor = Decoration

  function Base<CT(!new), ATX(!new)>() : ((CT, ATX)) -> CT {
    (trans: (CT, ATX)) => trans.0
  }

  function Label<CS(!new), CT(!new), CF(!new), CC(!new), AS(!new), AT(!new), ATX(!new), AF(!new), AC(!new)>(
    ref: Inductive.Refinement<CS, CT, CF, CC, AS, AT, AF, AC>,
    drelabel: (AS, AT) -> ATX)
    : (CS, CT) -> (CT, ATX)
  {
    (st: CS, trans: CT) => (trans, drelabel(ref.interp.st(st), ref.interp.trans(trans)))
  }

  function Decoration<CS(!new), CT(!new), CF(!new), CC(!new), AS(!new), AT(!new), ATX(!new), AF(!new), AC(!new)>(
    ref: Inductive.Refinement<CS, CT, CF, CC, AS, AT, AF, AC>,
    dref: Decor.Refinement<AS, AT, ATX>)
    : Decor.Refinement<CS, CT, (CT, ATX)>
  {
    Decor.Refinement(Label(ref, dref.relabel), Base())
  }

  function Second<CT(!new), ATX(!new)>() : ((CT, ATX)) -> ATX {
    (trans: (CT, ATX)) => trans.1
  }

  function Measure<CS(!new), CT(!new), CF(!new), CC(!new), ATX(!new), AF(!new), AC(!new)>(
    measure: (Order.T<CC>, AF, CS, CT, CF -> CC) -> AC)
    : (Order.T<CC>, AF, CS, (CT, ATX), CF -> CC) -> AC
  {
    (less: Order.T<CC>, atask: AF, st: CS, trans: (CT, ATX), mu: CF -> CC) =>
      measure(less, atask, st, trans.0, mu)
  }

  function Refinement<CS(!new), CT(!new), CF(!new), CC(!new), AS(!new), AT(!new), ATX(!new), AF(!new), AC(!new)>(
    ref: Inductive.Refinement<CS, CT, CF, CC, AS, AT, AF, AC>,
    dref: Decor.Refinement<AS, AT, ATX>)
    : Inductive.Refinement<CS, (CT, ATX), CF, CC, AS, ATX, AF, AC>
  {
    var interp := Abstraction.T(st := ref.interp.st, trans := Second());
    Inductive.Refinement(
      lessf := ref.lessf,
      interp := interp,
      measure := Measure(ref.measure),
      invar := ref.invar)
  }

  lemma Refines<CS(!new), CT(!new), CF(!new), CC(!new), AS(!new), AT(!new), ATX(!new), AF(!new), AC(!new)>(
    ref: Inductive.Refinement<CS, CT, CF, CC, AS, AT, AF, AC>,
    cspec: Spec.T<CS, CT, CF>,
    aspec: Spec.T<AS, AT, AF>,
    dref: Decor.Refinement<AS, AT, ATX>)

    requires Decor.Inverse(dref)
    requires Inductive.Refines(ref, cspec, aspec)
    ensures Inductive.Refines(Refinement(ref, dref), Decor.Spec(Decoration(ref, dref), cspec), Decor.Spec(dref, aspec))
  {
    var ref' := Refinement(ref, dref);
    var cspec' := Decor.Spec(Decoration(ref, dref), cspec);
    var aspec' := Decor.Spec(dref, aspec);

    reveal Inductive.Refines();

    forall less
      ensures Order.WellFounded(less) ==> Order.WellFounded(ref'.lessf(less))
    {
      if Order.WellFounded(less) {
        assert Order.WellFounded(ref.lessf(less));
      }
    }

    forall st
      ensures Inductive.RefinesInit(Inductive.SafeCore(ref'), cspec', aspec', st)
    {
      assert Inductive.RefinesInit(Inductive.SafeCore(ref), cspec, aspec, st);
      // reveal InterpretNodes();
    }

    forall st, trans
      ensures Inductive.RefinesLocal(Inductive.SafeCore(ref'), cspec', aspec', st, trans)
    {
      if ref'.invar(st) && cspec'.invar(st, trans) {
        assert Inductive.RefinesLocal(Inductive.SafeCore(ref), cspec, aspec, st, trans.0);
        assert ref.invar(st);
        assert cspec.invar(st, trans.0);

        var ast := ref.interp.st(st);
        var atrans0 := ref.interp.trans(trans.0);
        var atrans := ref'.interp.trans(trans);

        var st' := cspec.next(st, trans.0);
        var ast' := ref.interp.st(st');
        
        assert aspec.invar(ast, atrans0);
        assert ast' == aspec.next(ast, atrans0);

        assert Decor.Inverts(dref, ast, atrans0) by { reveal Decor.Inverse(); }

        assert aspec'.invar(ref'.interp.st(st), ref'.interp.trans(trans));
        assert ref'.interp.st(st') == aspec'.next(ref'.interp.st(st), ref'.interp.trans(trans));
      }
    }

    forall less, atask, st, st', trans, trans', mu, mu'
      ensures Inductive.RefinesTask(ref', cspec', aspec', less, atask, st, st', trans, trans', mu, mu')
    {
      var ast := ref.interp.st(st);
      var atrans := ref.interp.trans(trans.0);
      var amu := ref.measure(less, atask, st, trans.0, mu);
      var amu' := ref.measure(less, atask, st', trans'.0, mu');

      assert Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans.0, trans'.0, mu, mu');
      if Inductive.LivenessAssumptions(ref', cspec', less, st, st', trans, trans', mu, mu') {
        assert Inductive.LivenessAssumptions(ref, cspec, less, st, st', trans.0, trans'.0, mu, mu');
        assert Inductive.MeasuresFor(aspec.fair, ref.lessf(less), atask, ast, atrans, amu, amu');

        var atransx := ref'.interp.trans(trans);
        assert Decor.Inverts(dref, ast, atrans) by { reveal Decor.Inverse(); }
        assert atrans == dref.base(atransx);
        assert aspec.fair(atask, ast, atrans) == aspec'.fair(atask, ast, atransx);
        assert Inductive.MeasuresFor(aspec'.fair, ref'.lessf(less), atask, ast, atransx, amu, amu');
      }
    }

  }
}

module Encapsulate {
  import Fn = Function
  import Base = SimpleSpec
  import Inductive = SpecInductive
  import SimpleInductive
  import SimpleAbstraction = SimpleSpecAbstraction
  import Abstraction = SpecAbstraction
  import Decor = Decoration
  import Order

  datatype Interface<!State, !ConcreteTransition, !Public, AbstractTransition> = Interface(
    decor: Decor.Refinement<State, ConcreteTransition, Public>,
    abs: Public -> AbstractTransition)

  function ProjectionRefinement<ConcreteState(!new), Private(!new), Public(!new), ConcreteTask(!new), ConcreteCarrier(!new)>(
    proj: Private -> Public,
    idc: ConcreteCarrier -> ConcreteCarrier)
    : SimpleInductive.Refinement<ConcreteState, Private, ConcreteTask, ConcreteCarrier, ConcreteState, Public, ConcreteTask, ConcreteCarrier>
  {
    SimpleInductive.Refinement(
      lessf := Fn.Identity,
      interp := SimpleAbstraction.T(st := Fn.Identity, trans := proj),
      invar := Fn.Constant(true),
      measure := SimpleInductive.IdentityMeasure)
  }

  ghost predicate ProjectionRefines<ConcreteState(!new), Private(!new), Public(!new), ConcreteTask(!new), ConcreteCarrier(!new)>(
    proj: Private -> Public,
    cspec: Base.T<ConcreteState, Private, ConcreteTask>,
    aspec: Base.T<ConcreteState, Public, ConcreteTask>,
    id: ConcreteCarrier -> ConcreteCarrier)
    // pub: Interface<State, ConcreteTransition, Task, Public, AbstractTransition>,
    // priv: Interface<State, ConcreteTransition, Task, Private, AbstractTransition>,
    // spec: Base.T<State, ConcreteTransition, Task>)
  {
    SimpleInductive.Refines(ProjectionRefinement(proj, Fn.Identity<ConcreteCarrier>), cspec, aspec)

    // exists ref: SimpleInductive.Refinement<ConcreteState, Private, ConcreteTask, ConcreteCarrier, ConcreteState, Public, ConcreteTask, ConcreteCarrier> ::
    //   && SimpleInductive.Refines(ref, cspec, aspec)
    //   && (ref.interp.st == Fn.Identity)
    //   && (ref.interp.trans == proj)
    //   && (ref.invar == Fn.Constant(true))

  //   exists abs: ConcreteState -> AbstractState :: SimpleInductive.Refines(
  }
    
  // ghost predicate ProjectionRefines<State(!new), Private(!new), Public(!new), Task(!new), Carrier(!new)>(
  //   proj: Private -> Public,
  //   cspec: Base.T<State, Private, Task>,
  //   aspec: Base.T<State, Public, Task>)
  // {
  //   exists ref: SimpleInductive.Refinement ::
  //     && (ref.interp.st == Fn.Identity)
  //     && (ref.interp.trans == proj)
  //     && (ref.lessf == Fn.Identity<Order.T<Carrier>>)
  //     && SimpleInductive.Refines(ref, cspec, aspec)
  // }

  ghost predicate SimpleLabelSpecified<
    ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new),
    AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(

    abs: ConcreteTransition -> AbstractTransition,
    cspec: Base.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Base.T<AbstractState, AbstractTransition, AbstractTask>,
    ref: SimpleInductive.Refinement<ConcreteState, ConcreteTransition, ConcreteTask, ConcreteCarrier, AbstractState, AbstractTransition, AbstractTask, AbstractCarrier>)
  {
    && (ref.interp.trans == abs)
    && SimpleInductive.Refines(ref, cspec, aspec)
  }

  ghost predicate HiddenRefines<
    ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new),
    AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(

    abs: ConcreteTransition -> AbstractTransition,
    cspec: Base.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Base.T<AbstractState, AbstractTransition, AbstractTask>,
    ref: SimpleInductive.Refinement)
  {
    // exists ref: SimpleInductive.Refinement ::
      // noop, for easy type inference
      var lessf: Order.T<ConcreteCarrier> -> Order.T<AbstractCarrier> := ref.lessf;
      && (ref.lessf == lessf)

      && SimpleLabelSpecified(abs, cspec, aspec, ref)

      // && (ref.interp.trans == abs)
      // && SimpleInductive.Refines(ref, cspec, aspec)
  }

  ghost predicate ProjectionCompatible<
    Private(!new), Public(!new),
    ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new),
    AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(

    cspec: Base.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Base.T<AbstractState, AbstractTransition, AbstractTask>,
    pub: Interface<ConcreteState, ConcreteTransition, Public, AbstractTransition>,
    priv: Interface<ConcreteState, ConcreteTransition, Private, AbstractTransition>,
    proj: Private -> Public,
    ref: SimpleInductive.Refinement<ConcreteState, Private, ConcreteTask, ConcreteCarrier, AbstractState, AbstractTransition, AbstractTask, AbstractCarrier>)
  {
    var f1 := Decor.Refines<ConcreteState, ConcreteTransition, Public, ConcreteTask, ConcreteCarrier>;
    var f2 := Decor.Refines<ConcreteState, ConcreteTransition, Private, ConcreteTask, ConcreteCarrier>;
    // var f3 := ProjectionRefines<ConcreteState, Private, Public, ConcreteTask, ConcreteCarrier>;
    var f4 := HiddenRefines<ConcreteState, Private, ConcreteTask, ConcreteCarrier, AbstractState, AbstractTransition, AbstractTask, AbstractCarrier>;

    && f1(pub.decor, cspec)
    && f2(priv.decor, cspec)
    && ProjectionRefines(proj, Decor.Spec(priv.decor, cspec), Decor.Spec(pub.decor, cspec), Fn.Identity<ConcreteCarrier>)
    && f4(priv.abs, Decor.Spec(priv.decor, cspec), aspec, ref)
    && Fn.Equiv(priv.abs, Fn.Compose(proj, pub.abs))
    && Fn.Equiv(priv.decor.base, Fn.Compose(proj, pub.decor.base))
    && Fn.Equiv(Fn.Arity1(pub.decor.relabel), Fn.Compose(Fn.Arity1(priv.decor.relabel), proj))
  }

  // ghost predicate WorkingRefines<
  //   Private(!new), Public(!new),
  //   ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new),
  //   AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(

  //   cspec: Base.T<ConcreteState, ConcreteTransition, ConcreteTask>,
  //   aspec: Base.T<AbstractState, AbstractTransition, AbstractTask>,
  //   pub: Interface<ConcreteState, ConcreteTransition, Public, AbstractTransition>)
  // {
  //   var compat := ProjectionCompatible<Private, Public, ConcreteState, ConcreteTransition, ConcreteTask, ConcreteCarrier, AbstractState, AbstractTransition, AbstractTask, AbstractCarrier>;
  //   exists priv, proj, ref :: compat(cspec, aspec, pub, priv, proj, ref)
  // }

  // ghost predicate WorkingRefinesT<
  //   Private(!new), Public(!new),
  //   ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new),
  //   AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(

  //   cspec: Base.T<ConcreteState, ConcreteTransition, ConcreteTask>,
  //   aspec: Base.T<AbstractState, AbstractTransition, AbstractTask>,
  //   pub: Interface<ConcreteState, ConcreteTransition, Public, AbstractTransition>,
  //   idp: Private -> Private,
  //   idc: ConcreteCarrier -> ConcreteCarrier,
  //   ida: AbstractCarrier -> AbstractCarrier)
  // {
  //   var wref := WorkingRefines<Private, Public, ConcreteState, ConcreteTransition, ConcreteTask, ConcreteCarrier, AbstractState, AbstractTransition, AbstractTask, AbstractCarrier>;
  //   wref(cspec, aspec, pub)
  // }

  // ghost function ExtractRefinement<
  //   Private(!new), Public(!new),
  //   ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new),
  //   AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(

  //   cspec: Base.T<ConcreteState, ConcreteTransition, ConcreteTask>,
  //   aspec: Base.T<AbstractState, AbstractTransition, AbstractTask>,
  //   pub: Interface<ConcreteState, ConcreteTransition, Public, AbstractTransition>,
  //   idp: Private -> Private,
  //   idc: ConcreteCarrier -> ConcreteCarrier,
  //   ida: AbstractCarrier -> AbstractCarrier)

  //   : (res: (
  //       Interface<ConcreteState, ConcreteTransition, Private, AbstractTransition>, 
  //       Private -> Public, 
  //       SimpleInductive.Refinement<ConcreteState, Private, ConcreteTask, ConcreteCarrier, AbstractState, AbstractTransition, AbstractTask, AbstractCarrier>))

  //   requires WorkingRefinesT(cspec, aspec, pub, idp, idc, ida)
  //   ensures ProjectionCompatible(cspec, aspec, pub, res.0, res.1, res.2)
  // {
  //   var compat := ProjectionCompatible<Private, Public, ConcreteState, ConcreteTransition, ConcreteTask, ConcreteCarrier, AbstractState, AbstractTransition, AbstractTask, AbstractCarrier>;
  //   var priv, proj, ref :| compat(cspec, aspec, pub, priv, proj, ref);
  //   (priv, proj, ref)
  // }

  ghost predicate LabelSpecified<
    Public(!new),
    ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new),
    AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(

    cspec: Base.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Base.T<AbstractState, AbstractTransition, AbstractTask>,
    pub: Interface<ConcreteState, ConcreteTransition, Public, AbstractTransition>,
    ref: Inductive.Refinement<ConcreteState, ConcreteTransition, ConcreteTask, ConcreteCarrier, AbstractState, AbstractTransition, AbstractTask, AbstractCarrier>)
  {
    && (forall st, trans :: ref.interp(st, trans).1 == pub.abs(pub.decor.relabel(st, trans)))
    && Inductive.Refines(ref, Base.Embed(cspec), Base.Embed(aspec))
  }

  lemma WorkingRefinesUnit<
    Public(!new),
    ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new),
    AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(

    cspec: Base.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Base.T<AbstractState, AbstractTransition, AbstractTask>,
    iface: Interface<ConcreteState, ConcreteTransition, Public, AbstractTransition>,
    ref: SimpleInductive.Refinement<ConcreteState, Public, ConcreteTask, ConcreteCarrier, AbstractState, AbstractTransition, AbstractTask, AbstractCarrier>)

    requires Decor.RefinesT(iface.decor, cspec, Fn.Identity<ConcreteCarrier>)
    requires SimpleLabelSpecified(iface.abs, Decor.Spec(iface.decor, cspec), aspec, ref)
    // ensures WorkingRefinesT(cspec, aspec, iface, Fn.Identity<Public>, Fn.Identity<ConcreteCarrier>, Fn.Identity<AbstractCarrier>)
    ensures ProjectionCompatible(cspec, aspec, iface, iface, Fn.Identity<Public>, ref)
  {
    var priv := iface;
    var proj := Fn.Identity;
    reveal Fn.Equiv();

    var pref := SimpleInductive.IdentityRefinementT(Fn.Identity<ConcreteCarrier>);
    SimpleInductive.IdentityRefines(Decor.Spec(priv.decor, cspec), Fn.Identity<ConcreteCarrier>);
    assert SimpleInductive.Refines(pref, Decor.Spec(priv.decor, cspec), Decor.Spec(iface.decor, cspec)) && pref.interp.trans == proj;

    assert ProjectionCompatible<Public, Public, ConcreteState, ConcreteTransition, ConcreteTask, ConcreteCarrier, AbstractState, AbstractTransition, AbstractTask, AbstractCarrier>(
      cspec, aspec, iface, priv, proj, ref);
  }

  ghost predicate ExportedRefines<
    Public(!new),
    ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new),
    AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(

    cspec: Base.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Base.T<AbstractState, AbstractTransition, AbstractTask>,
    pub: Interface<ConcreteState, ConcreteTransition, Public, AbstractTransition>)
  {
    exists ref: Inductive.Refinement :: 
      // noop, for easy type inference
      var lessf: Order.T<ConcreteCarrier> -> Order.T<AbstractCarrier> := ref.lessf;
      && (ref.lessf == lessf)

      && LabelSpecified(cspec, aspec, pub, ref)

      // && (forall st, trans :: ref.relabel(st, trans).1 == pub.abs(pub.decor.relabel(st, trans)))
      // && Inductive.Refines(ref, Base.Embed(cspec), Base.Embed(aspec))
  }

  lemma RefinesEmbedded<
    Private(!new), Public(!new),
    ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new),
    AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(

    cspec: Base.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Base.T<AbstractState, AbstractTransition, AbstractTask>,
    pub: Interface<ConcreteState, ConcreteTransition, Public, AbstractTransition>,
    priv: Interface<ConcreteState, ConcreteTransition, Private, AbstractTransition>,
    proj: Private -> Public,
    pref0: SimpleInductive.Refinement<ConcreteState, Private, ConcreteTask, ConcreteCarrier, AbstractState, AbstractTransition, AbstractTask, AbstractCarrier>)

    // requires WorkingRefines<Private, Public, ConcreteState, ConcreteTransition, ConcreteTask, ConcreteCarrier, AbstractState, AbstractTransition, AbstractTask, AbstractCarrier>(cspec, aspec, pub)
    requires ProjectionCompatible<Private, Public, ConcreteState, ConcreteTransition, ConcreteTask, ConcreteCarrier, AbstractState, AbstractTransition, AbstractTask, AbstractCarrier>(cspec, aspec, pub, priv, proj, pref0)
    ensures ExportedRefines<Public, ConcreteState, ConcreteTransition, ConcreteTask, ConcreteCarrier, AbstractState, AbstractTransition, AbstractTask, AbstractCarrier>(cspec, aspec, pub)
  {
    var compat := ProjectionCompatible<Private, Public, ConcreteState, ConcreteTransition, ConcreteTask, ConcreteCarrier, AbstractState, AbstractTransition, AbstractTask, AbstractCarrier>;
    var priv, proj, pref0 :| compat(cspec, aspec, pub, priv, proj, pref0);

    var f1 := SimpleLabelSpecified<ConcreteState, Private, ConcreteTask, ConcreteCarrier, AbstractState, AbstractTransition, AbstractTask, AbstractCarrier>;

    // var pref0 :| f1(priv.abs, Decor.Spec(priv.decor, cspec), aspec, pref0);
    assert SimpleInductive.Refines(pref0, Decor.Spec(priv.decor, cspec), aspec);
    assert pref0.interp.trans == priv.abs;
    var pref := SimpleInductive.Embed(pref0);
    SimpleInductive.RefinesEmbedded(pref0, Decor.Spec(priv.decor, cspec), aspec);
    assert Inductive.Refines(pref, Base.Embed(Decor.Spec(priv.decor, cspec)), Base.Embed(aspec));

    var f2 := Decor.Refines<ConcreteState, ConcreteTransition, Private, ConcreteTask, ConcreteCarrier>;
    assert f2(priv.decor, cspec);
    var pdref := Decor.Embed(priv.decor);
    assert pdref.lessf == Fn.Identity<Order.T<ConcreteCarrier>>;
    assert Inductive.Refines(pdref, Base.Embed(cspec), Base.Embed(Decor.Spec(priv.decor, cspec)));

    Inductive.Transitivity(pdref, pref, Base.Embed(cspec), Base.Embed(Decor.Spec(priv.decor, cspec)), Base.Embed(aspec));

    var ref := Inductive.Compose(pdref, pref);
    assert Inductive.Refines(ref, Base.Embed(cspec), Base.Embed(aspec));

    forall st, trans
      ensures ref.interp(st, trans).1 == pub.abs(pub.decor.relabel(st, trans))
    {
      assert ref.interp == Abstraction.Compose(pdref.interp, pref.interp);

      var x1 := pdref.interp(st, trans);
      assert x1.0 == st;
      assert x1.1 == priv.decor.relabel(st, trans);

      assert ref.interp(st, trans).1 == pref.interp(st, priv.decor.relabel(st, trans)).1;
      assert pref.interp(st, priv.decor.relabel(st, trans)).1 == priv.abs(priv.decor.relabel(st, trans));

      assert priv.abs(priv.decor.relabel(st, trans)) == Fn.Compose(proj, pub.abs)(priv.decor.relabel(st, trans)) by { reveal Fn.Equiv(); }

      assert Fn.Compose(Fn.Arity1(priv.decor.relabel), proj)((st, trans)) == Fn.Arity1(pub.decor.relabel)((st, trans)) by { reveal Fn.Equiv(); }

      assert priv.abs(priv.decor.relabel(st, trans)) == pub.abs(pub.decor.relabel(st, trans));
    }

    assert LabelSpecified(cspec, aspec, pub, ref);
  }
}
