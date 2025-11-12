include "std.dfy"
include "temporal.dfy"

module Spec {
  import Fn = Function
  import Temp = BaseTemporal
  import QTemp = QuantifiedTemporal

  datatype T<!State, !Transition, !Task> = T(
    init: (State, Transition) -> bool,
    next: (State, Transition) -> State,
    invar: (State, Transition) -> bool,
    fair: (Task, State, Transition) -> bool)

  ghost function TemporalNext<State, Transition>(next: (State, Transition) -> State) : ((State, Transition), (State, Transition)) -> bool {
    (x0: (State, Transition), x1: (State, Transition)) => x1.0 == next(x0.0, x0.1)
  }

  ghost function TemporalFair<State, Transition, Task(!new)>(fair: (Task, State, Transition) -> bool) : Task -> (State, Transition) -> bool {
    (task: Task) => (st: State, tr: Transition) => fair(task, st, tr)
  }

  datatype TemporalCarrier<Task> =
    | Init
    | Next
    | Invar
    | Fair(task: Task)

  ghost function TemporalInterpretation<State, Transition, Task(!new)>(spec: T) : TemporalCarrier<Task> -> Temp.T<(State, Transition)> {
    (carrier: TemporalCarrier<Task>) =>
      if carrier.Init? then
        Temp.T(Fn.Arity1(spec.init))
      else if carrier.Next? then
        Temp.Always(Temp.T2(Fn.Arity1(TemporalNext(spec.next))))
      else if carrier.Invar? then
        Temp.Always(Temp.T(Fn.Arity1(spec.invar)))
      else
        assert carrier.Fair?;
        Temp.Always(Temp.Eventually(
          Temp.T(Fn.Arity1(TemporalFair(spec.fair)(carrier.task)))))
  }

  ghost function Temporal<State, Transition, Task(!new)>(spec: T) : QTemp.T<(State, Transition), TemporalCarrier<Task>> {
    QTemp.ForAll(TemporalInterpretation<State, Transition, Task>(spec))
  }

  ghost predicate Refines<State(!new), Transition(!new), Task(!new)>(cspec: T, aspec: T) {
    Fn.Implies(QTemp.Property(Temporal(cspec)), QTemp.Property(Temporal(aspec)))
  }
}

module SimpleSpec {
  import Fn = Function
  import Spec

  datatype T<!State, !Transition, !Task> = T(
    init: State -> bool,
    next: (State, Transition) -> State,
    invar: (State, Transition) -> bool,
    fair: (Task, State, Transition) -> bool)

  function Embed(spec: T) : Spec.T {
    var tinit := Fn.Eager(Fn.Compose(spec.init, Fn.Constant));
    Spec.T(init := tinit, next := spec.next, invar := spec.invar, fair := spec.fair)
  }
}

module TerminalSpec {
  import Fn = Function
  import Spec

  datatype T<!State, !Transition, !Task> = T(
    init: State -> bool,
    next: (State, Transition) -> State,
    fair: (Task, State, Transition) -> bool)

  ghost function Fair<State, Transition(!new), Task>(fair: (Task, State, Transition) -> bool) : (Task, State, Transition) -> bool {
    (task: Task, st: State, tr: Transition) => fair(task, st, tr) || forall tr0 :: !fair(task, st, tr0)
  }

  ghost function Embed<State, Transition(!new), Task>(spec: T) : Spec.T {
    var tinit := Fn.Eager(Fn.Compose(spec.init, Fn.Constant));
    var tinvar := Fn.Eager(Fn.Constant(Fn.Constant(true)));
    Spec.T(init := tinit, next := spec.next, invar := tinvar, fair := Fair(spec.fair))
  }
}

module SpecAbstraction {
  import Fn = Function
  import Temp = BaseTemporal
  import QTemp = QuantifiedTemporal
  import Spec

  type T<!ConcreteState, !ConcreteTransition, AbstractState, AbstractTransition> = (ConcreteState, ConcreteTransition) -> (AbstractState, AbstractTransition)

  ghost function TemporalInterpretation<ConcreteState, ConcreteTransition, AbstractState, AbstractTransition, AbstractTask(!new)>(
    interp: T<ConcreteState, ConcreteTransition, AbstractState, AbstractTransition>,
    aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>)
    : Spec.TemporalCarrier<AbstractTask> -> Temp.T<(ConcreteState, ConcreteTransition)>
  {
    Fn.Compose(Spec.TemporalInterpretation(aspec), Temp.Cofunctor(Fn.Arity1(interp)))
  }

  ghost function Temporal<ConcreteState, ConcreteTransition, AbstractState, AbstractTransition, AbstractTask(!new)>(
    interp: T<ConcreteState, ConcreteTransition, AbstractState, AbstractTransition>,
    aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>)
    : QTemp.T<(ConcreteState, ConcreteTransition), Spec.TemporalCarrier<AbstractTask>>
  {
    QTemp.ForAll(TemporalInterpretation(interp, aspec))
  }

  ghost predicate Refines<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new)>(
    interp: T<ConcreteState, ConcreteTransition, AbstractState, AbstractTransition>,
    cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>)
  {
    Fn.Implies(QTemp.Property(Spec.Temporal(cspec)), QTemp.Property(Temporal(interp, aspec)))
  }

  ghost function Compose<State1(!new), Transition1(!new), State2(!new), Transition2(!new), State3(!new), Transition3(!new)>(
    interp12: T<State1, Transition1, State2, Transition2>,
    interp23: T<State2, Transition2, State3, Transition3>)
    : T<State1, Transition1, State3, Transition3>
  {
    Fn.Arity12(Fn.Compose(Fn.Arity1(interp12), Fn.Arity1(interp23)))
  }
}

module SimpleSpecAbstraction {
  import Fn = Function
  import Temp = BaseTemporal
  import QTemp = QuantifiedTemporal
  import Spec
  import Abstraction = SpecAbstraction

  datatype T<!ConcreteState, !ConcreteTransition, AbstractState, AbstractTransition> = T(
    st: ConcreteState -> AbstractState,
    trans: ConcreteTransition -> AbstractTransition)

  function Identity<State, Transition>() : T<State, Transition, State, Transition> {
    T(Fn.Identity, Fn.Identity)
  }

  ghost function Compose<State1, Transition1, State2, Transition2, State3, Transition3>(
    interp12: T<State1, Transition1, State2, Transition2>,
    interp23: T<State2, Transition2, State3, Transition3>)
    : T<State1, Transition1, State3, Transition3>
  {
    T(st := Fn.Compose(interp12.st, interp23.st), trans := Fn.Compose(interp12.trans, interp23.trans))
  }

  ghost function Embed<ConcreteState, ConcreteTransition, AbstractState, AbstractTransition>(interp: T) : Abstraction.T {
    (st: ConcreteState, trans: ConcreteTransition) => (interp.st(st), interp.trans(trans))
  }

  ghost predicate Equiv<CS(!new), CT(!new), AS, AT>(abs: T, abs': T) {
    && Fn.Equiv(abs.st, abs'.st)
    && Fn.Equiv(abs.trans, abs'.trans)
  }
}
