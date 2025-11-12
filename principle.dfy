include "std.dfy"
include "temporal.dfy"
include "measure.dfy"
include "spec.dfy"

module SpecContextual {
  import Fn = Function
  import Spec
  import Abstraction = SpecAbstraction
  import Temp = BaseTemporal
  import QTemp = QuantifiedTemporal
  import Trace
  import Measure
  import Order
  import Orders

  datatype Refinement<!ConcreteState, !ConcreteTransition, !ConcreteTask, !AbstractState, !AbstractTransition, !AbstractTask> = Refinement(
    interp: (ConcreteState, ConcreteTransition) -> (AbstractState, AbstractTransition),
    measure: (AbstractTask, Trace.T<(ConcreteState, ConcreteTransition)>, Trace.T<ConcreteTask -> nat>, nat) -> nat,
    invar: (ConcreteState, ConcreteTransition) -> bool)

  ghost function ComposeInvar<State1(!new), Transition1(!new), State2(!new), Transition2(!new)>(invar1: (State1, Transition1) -> bool, invar2: (State2, Transition2) -> bool, interp12: Abstraction.T<State1, Transition1, State2, Transition2>) : (State1, Transition1) -> bool {
    (st1: State1, trans1: Transition1) =>
      var (st2, trans2) := interp12(st1, trans1);
      && invar1(st1, trans1)
      && invar2(st2, trans2)
  }

  ghost function ComposeMeasureHelper<State1(!new), Transition1(!new), Task1(!new), Task2(!new)>(
    measure12: (Task2, Trace.T<(State1, Transition1)>, Trace.T<Task1 -> nat>, nat) -> nat,
    tr1: Trace.T<(State1, Transition1)>,
    mu1: Trace.T<Task1 -> nat>)
    : Trace.T<(Task2 -> nat)>
  {
    var mst2 := (k': nat) => (task2: Task2) => measure12(task2, tr1, mu1, k');
    Trace.T(states := mst2, offset := 0)
  }

  ghost function ComposeMeasure<State1(!new), Transition1(!new), Task1(!new), State2(!new), Transition2(!new), Task2(!new), Task3(!new)>(
    interp12: Abstraction.T<State1, Transition1, State2, Transition2>,
    measure12: (Task2, Trace.T<(State1, Transition1)>, Trace.T<Task1 -> nat>, nat) -> nat,
    measure23: (Task3, Trace.T<(State2, Transition2)>, Trace.T<Task2 -> nat>, nat) -> nat)
    : (Task3, Trace.T<(State1, Transition1)>, Trace.T<Task1 -> nat>, nat) -> nat
  {
    (task3: Task3, tr1: Trace.T<(State1, Transition1)>, mu1: Trace.T<Task1 -> nat>, k: nat) =>
      var tr2 := Trace.Map(Fn.Arity1(interp12), tr1);
      var mu2 := ComposeMeasureHelper(measure12, tr1, mu1);
      measure23(task3, tr2, mu2, k)
  }

  ghost function Compose<State1(!new), Transition1(!new), Task1(!new), State2(!new), Transition2(!new), Task2(!new), State3(!new), Transition3(!new), Task3(!new)>(
    ref12: Refinement<State1, Transition1, Task1, State2, Transition2, Task2>,
    ref23: Refinement<State2, Transition2, Task2, State3, Transition3, Task3>)
    : Refinement<State1, Transition1, Task1, State3, Transition3, Task3>
  {
    Refinement(
      interp := Abstraction.Compose(ref12.interp, ref23.interp),
      measure := ComposeMeasure(ref12.interp, ref12.measure, ref23.measure),
      invar := ComposeInvar(ref12.invar, ref23.invar, ref12.interp)
    )
  }
  
  ghost predicate MeasuresFor<State, Transition, Task>(
    fair: (Task, State, Transition) -> bool,
    task: Task,
    st: State,
    trans: Transition,
    mu: nat,
    mu': nat) {

    fair(task, st, trans) || mu' < mu
  }

  ghost predicate LivenessAssumptions<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new)>(
    ref: Refinement,
    cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    trace: Trace.T<(ConcreteState, ConcreteTransition)>,
    cmu: Trace.T<ConcreteTask -> nat>,
    k: nat,
    st: ConcreteState, st': ConcreteState,
    trans: ConcreteTransition, trans': ConcreteTransition,
    mu: ConcreteTask -> nat, mu': ConcreteTask -> nat)
  {
    && (Trace.At(trace, k) == (st, trans))
    && (Trace.At(trace, k+1) == (st', trans'))
    && (Trace.At(cmu, k) == mu)
    && (Trace.At(cmu, k+1) == mu')
    && (st' == cspec.next(st, trans))
    && ref.invar(st, trans)
    && ref.invar(st', trans')
    && cspec.invar(st, trans)
    && cspec.invar(st', trans')
    && (forall ctask :: MeasuresFor(cspec.fair, ctask, st, trans, mu(ctask), mu'(ctask)))
  }

  ghost predicate RefinesTask<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new)>(
    ref: Refinement,
    cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>,
    trace: Trace.T<(ConcreteState, ConcreteTransition)>,
    cmu: Trace.T<ConcreteTask -> nat>,
    k: nat,
    atask: AbstractTask,
    st: ConcreteState, st': ConcreteState,
    trans: ConcreteTransition, trans': ConcreteTransition,
    mu: ConcreteTask -> nat, mu': ConcreteTask -> nat)
 {
    var (ast, atrans) := ref.interp(st, trans);
    var amu := ref.measure(atask, trace, cmu, k);
    var amu' := ref.measure(atask, trace, cmu, k+1);

    LivenessAssumptions(ref, cspec, trace, cmu, k, st, st', trans, trans', mu, mu')
    ==>
    MeasuresFor(aspec.fair, atask, ast, atrans, amu, amu')
  }
    
  ghost predicate RefinesLocal<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new)>(
    ref: Refinement,
    cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>,
    trace: Trace.T<(ConcreteState, ConcreteTransition)>,
    k: nat,
    st: ConcreteState,
    trans: ConcreteTransition)
  {
    var (ast, atrans) := ref.interp(st, trans);

    && ((Trace.At(trace, 0) == (st, trans)) && cspec.init(st, trans) && cspec.invar(st, trans) ==> ref.invar(st, trans) && aspec.init(ast, atrans))
    && ((Trace.At(trace, k) == (st, trans)) && ref.invar(st, trans) && cspec.invar(st, trans) ==> aspec.invar(ast, atrans))
  }

  ghost predicate RefinesInvar<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new)>(
    invar: (ConcreteState, ConcreteTransition) -> bool,
    cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    trace: Trace.T<(ConcreteState, ConcreteTransition)>,
    k: nat,
    st: ConcreteState, st': ConcreteState,
    trans: ConcreteTransition, trans': ConcreteTransition)
  {
    && (Trace.At(trace, k) == (st, trans))
    && (Trace.At(trace, k+1) == (st', trans'))
    && (st' == cspec.next(st, trans))
    && invar(st, trans)
    && cspec.invar(st, trans)
    && cspec.invar(st', trans')
    ==> 
    invar(st', trans')
  }

  ghost predicate RefinesNext<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new)>(
    ref: Refinement,
    cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>,
    trace: Trace.T<(ConcreteState, ConcreteTransition)>,
    k: nat,
    st: ConcreteState, st': ConcreteState,
    trans: ConcreteTransition, trans': ConcreteTransition)
  {
    var (ast, atrans) := ref.interp(st, trans);
    var (ast', atrans') := ref.interp(st', trans');
    
    && (Trace.At(trace, k) == (st, trans))
    && (Trace.At(trace, k+1) == (st', trans'))
    && (st' == cspec.next(st, trans))
    && ref.invar(st, trans)
    && ref.invar(st', trans')
    && cspec.invar(st, trans)
    && cspec.invar(st', trans')
    ==>
    (ast' == aspec.next(ast, atrans))
  }

  ghost predicate RefinesLocal2<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new)>(
    ref: Refinement,
    cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>,
    trace: Trace.T<(ConcreteState, ConcreteTransition)>,
    k: nat,
    st: ConcreteState, st': ConcreteState,
    trans: ConcreteTransition, trans': ConcreteTransition)
  {
    && RefinesNext(ref, cspec, aspec, trace, k, st, st', trans, trans')
    && RefinesInvar(ref.invar, cspec, trace, k, st, st', trans, trans')
  }

  ghost predicate {:opaque} Refines<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new)>(
    ref: Refinement,
    cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>)
  {
    && (forall trace, k, st, trans :: RefinesLocal(ref, cspec, aspec, trace, k, st, trans))
    && (forall trace, k, st, st', trans, trans' :: RefinesLocal2(ref, cspec, aspec, trace, k, st, st', trans, trans'))
    && (forall trace, cmu, k, atask, st, st', trans, trans', mu, mu' :: RefinesTask(ref, cspec, aspec, trace, cmu, k, atask, st, st', trans, trans', mu, mu'))
  }

  lemma Transitivity<State1(!new), Transition1(!new), Task1(!new), State2(!new), Transition2(!new), Task2(!new), State3(!new), Transition3(!new), Task3(!new)>(
    ref12: Refinement<State1, Transition1, Task1, State2, Transition2, Task2>,
    ref23: Refinement<State2, Transition2, Task2, State3, Transition3, Task3>,
    spec1: Spec.T<State1, Transition1, Task1>,
    spec2: Spec.T<State2, Transition2, Task2>,
    spec3: Spec.T<State3, Transition3, Task3>)

    requires Refines(ref12, spec1, spec2)
    requires Refines(ref23, spec2, spec3)
    ensures Refines(Compose(ref12, ref23), spec1, spec3)
  {
    reveal Refines();

    var ref13 := Compose(ref12, ref23);
    forall trace1, k, st1, trans1
      ensures RefinesLocal(ref13, spec1, spec3, trace1, k, st1, trans1)
    {
      var trace2 := Trace.Map(Fn.Arity1(ref12.interp), trace1);

      var (st2, trans2) := ref12.interp(st1, trans1);
      var (st3, trans3) := ref23.interp(st2, trans2);

      assert RefinesLocal(ref12, spec1, spec2, trace1, 0, st1, trans1);
      assert RefinesLocal(ref23, spec2, spec3, trace2, 0, st2, trans2);
      assert RefinesLocal(ref12, spec1, spec2, trace1, k, st1, trans1);
      assert RefinesLocal(ref23, spec2, spec3, trace2, k, st2, trans2);
    }

    forall trace1, k:nat, st1, st1', trans1, trans1'
      ensures RefinesLocal2(ref13, spec1, spec3, trace1, k, st1, st1', trans1, trans1')
    {
      var trace2 := Trace.Map(Fn.Arity1(ref12.interp), trace1);

      var (st2, trans2) := ref12.interp(st1, trans1);
      var (st3, trans3) := ref23.interp(st2, trans2);
      var (st2', trans2') := ref12.interp(st1', trans1');
      var (st3', trans3') := ref23.interp(st2', trans2');

      assert RefinesLocal(ref12, spec1, spec2, trace1, k, st1, trans1);
      assert RefinesLocal(ref23, spec2, spec3, trace2, k, st2, trans2);
      assert RefinesLocal(ref12, spec1, spec2, trace1, k+1, st1', trans1');
      assert RefinesLocal(ref23, spec2, spec3, trace2, k+1, st2', trans2');
      assert RefinesLocal2(ref12, spec1, spec2, trace1, k, st1, st1', trans1, trans1');
      assert RefinesLocal2(ref23, spec2, spec3, trace2, k, st2, st2', trans2, trans2');
    }

    forall trace1, cmu1, k:nat, task3, st1, st1', trans1, trans1', mu1, mu1'
      ensures RefinesTask(ref13, spec1, spec3, trace1, cmu1, k, task3, st1, st1', trans1, trans1', mu1, mu1')
    {
      var trace2 := Trace.Map(Fn.Arity1(ref12.interp), trace1);
      var cmu2 := ComposeMeasureHelper(ref12.measure, trace1, cmu1);

      var (st2, trans2) := ref12.interp(st1, trans1);
      var (st3, trans3) := ref23.interp(st2, trans2);
      var (st2', trans2') := ref12.interp(st1', trans1');
      var (st3', trans3') := ref23.interp(st2', trans2');

      var mu2 := Trace.At(cmu2, k);
      var mu2' := Trace.At(cmu2, k+1);
      var mu3 := ref23.measure(task3, trace2, cmu2, k);
      var mu3' := ref23.measure(task3, trace2, cmu2, k+1);

      assert RefinesLocal(ref12, spec1, spec2, trace1, k, st1, trans1);
      assert RefinesLocal(ref23, spec2, spec3, trace2, k, st2, trans2);
      assert RefinesLocal(ref12, spec1, spec2, trace1, k+1, st1', trans1');
      assert RefinesLocal(ref23, spec2, spec3, trace2, k+1, st2', trans2');
      assert RefinesLocal2(ref12, spec1, spec2, trace1, k, st1, st1', trans1, trans1');
      assert RefinesLocal2(ref23, spec2, spec3, trace2, k, st2, st2', trans2, trans2');
      forall task2: Task2
        ensures RefinesTask(ref12, spec1, spec2, trace1, cmu1, k, task2, st1, st1', trans1, trans1', mu1, mu1')
      {
      }
      assert RefinesTask(ref23, spec2, spec3, trace2, cmu2, k, task3, st2, st2', trans2, trans2', mu2, mu2');

      if LivenessAssumptions(ref13, spec1, trace1, cmu1, k, st1, st1', trans1, trans1', mu1, mu1') {
        forall task2
          ensures MeasuresFor(spec2.fair, task2, st2, trans2, mu2(task2), mu2'(task2))
        {
          assert LivenessAssumptions(ref12, spec1, trace1, cmu1, k, st1, st1', trans1, trans1', mu1, mu1');
          assert RefinesTask(ref12, spec1, spec2, trace1, cmu1, k, task2, st1, st1', trans1, trans1', mu1, mu1');
          assert MeasuresFor(spec2.fair, task2, st2, trans2, mu2(task2), mu2'(task2));
        }

        assert LivenessAssumptions(ref23, spec2, trace2, cmu2, k, st2, st2', trans2, trans2', mu2, mu2');
        assert MeasuresFor(spec3.fair, task3, st3, trans3, mu3, mu3');

        var amu := ref13.measure(task3, trace1, cmu1, k);
        var amu' := ref13.measure(task3, trace1, cmu1, k+1);

        assert MeasuresFor(spec3.fair, task3, st3, trans3, amu, amu');
      }
    }
  }

  ghost function AsTrace<ConcreteTask>(cmu: ConcreteTask -> Trace.T<nat>) : Trace.T<ConcreteTask -> nat> {
    var states := (k: nat) => (ctask: ConcreteTask) => Trace.At(cmu(ctask), k);
    Trace.T(states := states, offset := 0)
  }

  ghost function ComputeMeasureAt<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new)>(
    ref: Refinement<ConcreteState, ConcreteTransition, ConcreteTask, AbstractState, AbstractTransition, AbstractTask>,
    cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>,
    task: AbstractTask,
    tr: Trace.T<(ConcreteState, ConcreteTransition)>, 
    cmu: ConcreteTask -> Trace.T<nat>,
    k: nat) : nat
  {
    ref.measure(task, tr, AsTrace(cmu), k)
  }

  ghost function ComputeMeasure<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new)>(
    ref: Refinement<ConcreteState, ConcreteTransition, ConcreteTask, AbstractState, AbstractTransition, AbstractTask>,
    cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>,
    task: AbstractTask,
    tr: Trace.T<(ConcreteState, ConcreteTransition)>, 
    cmu: ConcreteTask -> Trace.T<nat>) : (nat -> nat)

    requires forall task :: Temp.Property(Measure.TemporalTracksAE(Fn.Arity1(Spec.TemporalFair(cspec.fair)(task)), Orders.Nat()))(Trace.Zip(tr, cmu(task)))
  {
    (k:nat) => ComputeMeasureAt(ref, cspec, aspec, task, tr, cmu, k)
  }
    
  lemma InvariantInductionHelper<State(!new), Transition(!new), Task(!new)>(invar: (State, Transition) -> bool, cspec: Spec.T, tr: Trace.T<(State, Transition)>, k: nat)
    requires QTemp.Property(Spec.Temporal(cspec))(tr)
    requires forall st, trans :: (Trace.At(tr, 0) == (st, trans)) && cspec.init(st, trans) && cspec.invar(st, trans) ==> invar(st, trans)
    requires forall k':nat :: RefinesInvar(invar, cspec, tr, k', Trace.At(tr, k').0, Trace.At(tr, k'+1).0, Trace.At(tr, k').1, Trace.At(tr, k'+1).1)
    ensures Temp.Property(Temp.T(Fn.Arity1(invar)))(Trace.Shift(tr, k))
  {
    var invar0 := Fn.Arity1(invar);
    var goal := Temp.Property(Temp.T(invar0))(Trace.Shift(tr, k));

    var x0 := Trace.At(tr, 0);
    assert cspec.init(x0.0, x0.1) by {
      reveal Temp.Property();
      reveal QTemp.Property();
      assert Temp.Property(Spec.TemporalInterpretation(cspec)(Spec.Init))(tr);
    }
    assert cspec.invar(x0.0, x0.1) by {
      reveal Temp.Property();
      reveal QTemp.Property();
      assert Temp.Property(Spec.TemporalInterpretation(cspec)(Spec.Invar))(tr);
      assert Temp.Property(Temp.T(Fn.Arity1(cspec.invar)))(Trace.Shift(tr, 0));
    }
    
    if k == 0 {
      assert invar(x0.0, x0.1);
      assert Temp.Property(Temp.T(invar0))(Trace.Shift(tr, 0)) by {
        reveal Temp.Property();
      }
      assert goal;
    } else {
      var xk1 := Trace.At(tr, k-1);
      var xk := Trace.At(tr, k);

      InvariantInductionHelper(invar, cspec, tr, k-1);
      assert Temp.Property(Temp.T(invar0))(Trace.Shift(tr, k-1));

      assert invar(xk1.0, xk1.1) by {
        reveal Temp.Property();
      }

      assert cspec.invar(xk1.0, xk1.1) by {
        reveal QTemp.Property();
        assert Temp.Property(Spec.TemporalInterpretation(cspec)(Spec.Invar))(tr);
        reveal Temp.Property();
      }

      assert cspec.invar(xk.0, xk.1) by {
        reveal QTemp.Property();
        assert Temp.Property(Spec.TemporalInterpretation(cspec)(Spec.Invar))(tr);
        reveal Temp.Property();
      }

      assert xk.0 == cspec.next(xk1.0, xk1.1) by {
        reveal QTemp.Property();
        assert Temp.Property(Spec.TemporalInterpretation(cspec)(Spec.Next))(tr);
        reveal Temp.Property();
      }

      assert RefinesInvar(invar, cspec, tr, k-1, xk1.0, xk.0, xk1.1, xk.1);
      assert invar(xk.0, xk.1);
      assert Temp.Property(Temp.T(invar0))(Trace.Shift(tr, k)) by {
        reveal Temp.Property();
      }

      assert goal;
    }
  }

  lemma InvariantInduction<State(!new), Transition(!new), Task(!new)>(invar: (State, Transition) -> bool, cspec: Spec.T, tr: Trace.T<(State, Transition)>)
    requires QTemp.Property(Spec.Temporal(cspec))(tr)
    requires forall st, trans :: (Trace.At(tr, 0) == (st, trans)) && cspec.init(st, trans) && cspec.invar(st, trans) ==> invar(st, trans)
    requires forall k':nat :: RefinesInvar(invar, cspec, tr, k', Trace.At(tr, k').0, Trace.At(tr, k'+1).0, Trace.At(tr, k').1, Trace.At(tr, k'+1).1)
    ensures Temp.Property(Temp.Always(Temp.T(Fn.Arity1(invar))))(tr)
  {
    reveal Temp.Property();
    forall k
      ensures Temp.Property(Temp.T(Fn.Arity1(invar)))(Trace.Shift(tr, k))
    {
      InvariantInductionHelper(invar, cspec, tr, k);
    }
  }

  lemma Soundness<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new)>(
    ref: Refinement<ConcreteState, ConcreteTransition, ConcreteTask, AbstractState, AbstractTransition, AbstractTask>,
    cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>)

    requires Refines(ref, cspec, aspec)
    ensures Abstraction.Refines(ref.interp, cspec, aspec)
  {
    reveal Refines();

    var cprop := QTemp.Property(Spec.Temporal(cspec));
    var aprop := QTemp.Property(Abstraction.Temporal(ref.interp, aspec));

    forall tr
      ensures cprop(tr) ==> aprop(tr)
    {
      if cprop(tr) {
        forall task: ConcreteTask
          ensures Temp.Property(Measure.AEProp(Fn.Arity1(Spec.TemporalFair(cspec.fair)(task))))(tr)
        {
          reveal QTemp.Property();
          assert Temp.Property(Spec.TemporalInterpretation(cspec)(Spec.Fair(task)))(tr);
        }

        var cmu := (task: ConcreteTask) => Measure.TraceExpansionMeasure(tr, Fn.Arity1(Spec.TemporalFair(cspec.fair)(task)));

        forall k
          ensures Temp.Property(Temp.T(Fn.Arity1(cspec.invar)))(Trace.Shift(tr, k))
        {
          reveal Temp.Property();
          reveal QTemp.Property();
          assert Temp.Property(Spec.TemporalInterpretation(cspec)(Spec.Invar))(tr);
        }

        forall k:nat
          ensures RefinesInvar(ref.invar, cspec, tr, k, Trace.At(tr, k).0, Trace.At(tr, k+1).0, Trace.At(tr, k).1, Trace.At(tr, k+1).1)
        {
          assert RefinesLocal2(ref, cspec, aspec, tr, k, Trace.At(tr, k).0, Trace.At(tr, k+1).0, Trace.At(tr, k).1, Trace.At(tr, k+1).1);
        }

        forall k:nat
          ensures Temp.Property(Temp.T(Fn.Arity1(ref.invar)))(Trace.Shift(tr, k))
        {
          reveal QTemp.Property();
          reveal Temp.Property();
          assert Temp.Property(Spec.TemporalInterpretation(cspec)(Spec.Init))(tr);
          forall st, trans
            ensures (Trace.At(tr, 0) == (st, trans)) && cspec.init(st, trans) && cspec.invar(st, trans) ==> ref.invar(st, trans)
          {
            assert RefinesLocal(ref, cspec, aspec, tr, k, st, trans);
          }
          InvariantInduction(ref.invar, cspec, tr);
        }

        forall k
          ensures Temp.Property(Temp.T2(Fn.Arity1(Spec.TemporalNext(cspec.next))))(Trace.Shift(tr, k))
        {
          reveal Temp.Property();
          reveal QTemp.Property();
          assert Temp.Property(Spec.TemporalInterpretation(cspec)(Spec.Next))(tr);
        }

        forall elem
          ensures Temp.Property(Abstraction.TemporalInterpretation(ref.interp, aspec)(elem))(tr)
        {
          if elem.Fair? {
            reveal Measure.TraceExpansionBase();
            var amu := Trace.T(states := ComputeMeasure(ref, cspec, aspec, elem.task, tr, cmu), offset := 0);
            var aprop := Fn.Arity1(Spec.TemporalFair(aspec.fair)(elem.task));
            var apropm := Temp.T2(Fn.Arity1(Measure.TracksAE(aprop, Orders.Nat())));
            var atrm := Trace.Zip(Trace.Map(Fn.Arity1(ref.interp), tr), amu);
            forall k:nat
              ensures Temp.Property(apropm)(Trace.Shift(atrm, k))
            {
              var (st, trans) := Trace.At(tr, k);
              var (st', trans') := Trace.At(tr, k+1);
              var (ast, atrans) := ref.interp(st, trans);
              var (ast', atrans') := ref.interp(st', trans');

              reveal Temp.Property();

              assert Temp.Property(Temp.T2(Fn.Arity1(Spec.TemporalNext(cspec.next))))(Trace.Shift(tr, k));
              assert Temp.Property(Temp.T(Fn.Arity1(cspec.invar)))(Trace.Shift(tr, k));
              assert Temp.Property(Temp.T(Fn.Arity1(cspec.invar)))(Trace.Shift(tr, k+1));


              var mtr := AsTrace(cmu);
              forall ctask
                ensures MeasuresFor(cspec.fair, ctask, st, trans, Trace.At(mtr, k)(ctask), Trace.At(mtr, k+1)(ctask))
              {
                var cprop := Fn.Arity1(Spec.TemporalFair(cspec.fair)(ctask));
                assert Measure.TraceExpansionBase(tr, cprop, cmu(ctask));

                var cpropm := Temp.T2(Fn.Arity1(Measure.TracksAE(cprop, Orders.Nat())));
                assert Temp.Property(cpropm)(Trace.Shift(Trace.Zip(tr, cmu(ctask)), k));
              }

              assert LivenessAssumptions(ref, cspec, tr, mtr, k, st, st', trans, trans', Trace.At(mtr, k), Trace.At(mtr, k+1));
              assert RefinesTask(ref, cspec, aspec, tr, mtr, k, elem.task, st, st', trans, trans', Trace.At(mtr, k), Trace.At(mtr, k+1));
            }
            reveal Temp.Property();
            Measure.TraceContraction(Trace.Map(Fn.Arity1(ref.interp), tr), Fn.Arity1(Spec.TemporalFair(aspec.fair)(elem.task)), amu, Orders.Nat());
            Temp.Variance(Fn.Arity1(ref.interp), Spec.TemporalInterpretation(aspec)(elem), tr);
            assert Temp.Property(Abstraction.TemporalInterpretation(ref.interp, aspec)(elem))(tr);
          } else if elem.Init? {
            reveal QTemp.Property();
            reveal Temp.Property();
            assert Temp.Property(Spec.TemporalInterpretation(cspec)(Spec.Init))(tr);
            assert RefinesLocal(ref, cspec, aspec, tr, 0, Trace.At(tr, 0).0, Trace.At(tr, 0).1);
            Temp.Variance(Fn.Arity1(ref.interp), Spec.TemporalInterpretation(aspec)(elem), tr);
            assert Temp.Property(Temp.T(Fn.Arity1(cspec.invar)))(Trace.Shift(tr, 0));
            assert Temp.Property(Abstraction.TemporalInterpretation(ref.interp, aspec)(elem))(tr);
          } else if elem.Invar? {
            reveal QTemp.Property();
            reveal Temp.Property();
            forall k:nat
              ensures Temp.Property(Spec.TemporalInterpretation(aspec)(elem).temp)(Trace.Shift(Trace.Functor(Fn.Arity1(ref.interp))(tr), k))
            {
              assert Temp.Property(Temp.T2(Fn.Arity1(Spec.TemporalNext(cspec.next))))(Trace.Shift(tr, k));
              assert Temp.Property(Temp.T(Fn.Arity1(cspec.invar)))(Trace.Shift(tr, k));
              assert RefinesLocal(ref, cspec, aspec, tr, k, Trace.At(tr, k).0, Trace.At(tr, k).1);
            }
            assert Temp.Property(Spec.TemporalInterpretation(aspec)(Spec.Invar))(Trace.Functor(Fn.Arity1(ref.interp))(tr));
            Temp.Variance(Fn.Arity1(ref.interp), Spec.TemporalInterpretation(aspec)(elem), tr);
            assert Temp.Property(Abstraction.TemporalInterpretation(ref.interp, aspec)(elem))(tr);
          } else {
            reveal QTemp.Property();
            reveal Temp.Property();
            forall k:nat
              ensures Temp.Property(Spec.TemporalInterpretation(aspec)(elem).temp)(Trace.Shift(Trace.Functor(Fn.Arity1(ref.interp))(tr), k))
            {
              assert Temp.Property(Temp.T2(Fn.Arity1(Spec.TemporalNext(cspec.next))))(Trace.Shift(tr, k));
              assert Temp.Property(Temp.T(Fn.Arity1(cspec.invar)))(Trace.Shift(tr, k));
              assert Temp.Property(Temp.T(Fn.Arity1(cspec.invar)))(Trace.Shift(tr, k+1));

              assert RefinesLocal2(ref, cspec, aspec, tr, k, Trace.At(tr, k).0, Trace.At(tr, k+1).0, Trace.At(tr, k).1, Trace.At(tr, k+1).1);

              assert RefinesLocal(ref, cspec, aspec, tr, k, Trace.At(tr, k).0, Trace.At(tr, k).1);
              assert RefinesLocal(ref, cspec, aspec, tr, k+1, Trace.At(tr, k+1).0, Trace.At(tr, k+1).1);
            }
            assert Temp.Property(Spec.TemporalInterpretation(aspec)(Spec.Next))(Trace.Functor(Fn.Arity1(ref.interp))(tr));
            Temp.Variance(Fn.Arity1(ref.interp), Spec.TemporalInterpretation(aspec)(elem), tr);
            assert Temp.Property(Abstraction.TemporalInterpretation(ref.interp, aspec)(elem))(tr);
          }
        }
        reveal QTemp.Property();
        assert QTemp.Property(QTemp.ForAll(Abstraction.TemporalInterpretation(ref.interp, aspec)))(tr);
        assert aprop(tr);
      }
    }
    reveal Fn.Implies();
  }
}

module SpecInductive {
  import Fn = Function
  import Spec
  import Abstraction = SpecAbstraction
  import Contextual = SpecContextual
  import Temp = BaseTemporal
  import QTemp = QuantifiedTemporal
  import Trace
  import Measure
  import Order
  import Orders

  datatype Refinement<!ConcreteState, !ConcreteTransition, !ConcreteTask, !ConcreteCarrier, !AbstractState, !AbstractTransition, !AbstractTask, !AbstractCarrier> = Refinement(
    lessf: Order.T<ConcreteCarrier> -> Order.T<AbstractCarrier>,
    interp: (ConcreteState, ConcreteTransition) -> (AbstractState, AbstractTransition),
    measure: (Order.T<ConcreteCarrier>, AbstractTask, ConcreteState, ConcreteTransition, ConcreteTask -> ConcreteCarrier) -> AbstractCarrier,
    invar: (ConcreteState, ConcreteTransition) -> bool)

  ghost function ComposeMeasure<State1(!new), Transition1(!new), Task1(!new), Carrier1(!new), State2(!new), Transition2(!new), Task2(!new), Carrier2(!new), Task3(!new), Carrier3(!new)>(
    lessf: Order.T<Carrier1> -> Order.T<Carrier2>,
    interp12: Abstraction.T<State1, Transition1, State2, Transition2>,
    measure12: (Order.T<Carrier1>, Task2, State1, Transition1, Task1 -> Carrier1) -> Carrier2,
    measure23: (Order.T<Carrier2>, Task3, State2, Transition2, Task2 -> Carrier2) -> Carrier3)
    : (Order.T<Carrier1>, Task3, State1, Transition1, Task1 -> Carrier1) -> Carrier3
  {
    (less1: Order.T<Carrier1>, task3: Task3, st1: State1, trans1: Transition1, mu1: Task1 -> Carrier1) =>
      var (st2, trans2) := interp12(st1, trans1);
      var less2 := lessf(less1);
      var mu2 := (task2: Task2) => measure12(less1, task2, st1, trans1, mu1);
      measure23(less2, task3, st2, trans2, mu2)
  }

  ghost function ComposeInvar<State1(!new), Transition1(!new), State2(!new), Transition2(!new)>(invar1: (State1, Transition1) -> bool, invar2: (State2, Transition2) -> bool, interp12: Abstraction.T<State1, Transition1, State2, Transition2>) : (State1, Transition1) -> bool {
    (st1: State1, trans1: Transition1) =>
      var (st2, trans2) := interp12(st1, trans1);
      && invar1(st1, trans1)
      && invar2(st2, trans2)
  }

  ghost function Compose<State1(!new), Transition1(!new), Task1(!new), Carrier1(!new), State2(!new), Transition2(!new), Task2(!new), Carrier2(!new), State3(!new), Transition3(!new), Task3(!new), Carrier3(!new)>(
    ref12: Refinement<State1, Transition1, Task1, Carrier1, State2, Transition2, Task2, Carrier2>,
    ref23: Refinement<State2, Transition2, Task2, Carrier2, State3, Transition3, Task3, Carrier3>)
    : Refinement<State1, Transition1, Task1, Carrier1, State3, Transition3, Task3, Carrier3>
  {
    Refinement(
      lessf := Fn.Compose(ref12.lessf, ref23.lessf),
      interp := Abstraction.Compose(ref12.interp, ref23.interp),
      measure := ComposeMeasure(ref12.lessf, ref12.interp, ref12.measure, ref23.measure),
      invar := ComposeInvar(ref12.invar, ref23.invar, ref12.interp)
    )
  }

  ghost predicate MeasuresFor<State, Transition, Task, Carrier>(
    fair: (Task, State, Transition) -> bool,
    less: Order.T<Carrier>,
    task: Task,
    st: State,
    trans: Transition,
    mu: Carrier,
    mu': Carrier) {

    fair(task, st, trans) || less(mu', mu)
  }

  ghost predicate LivenessAssumptions<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(
    ref: Refinement,
    cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    less: Order.T<ConcreteCarrier>,
    st: ConcreteState, st': ConcreteState,
    trans: ConcreteTransition, trans': ConcreteTransition,
    mu: ConcreteTask -> ConcreteCarrier, mu': ConcreteTask -> ConcreteCarrier)
  {
    && (st' == cspec.next(st, trans))
    && ref.invar(st, trans)
    && ref.invar(st', trans')
    && cspec.invar(st, trans)
    && cspec.invar(st', trans')
    && (forall ctask :: MeasuresFor(cspec.fair, less, ctask, st, trans, mu(ctask), mu'(ctask)))
  }

  ghost predicate RefinesTask<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(
    ref: Refinement,
    cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>,
    less: Order.T<ConcreteCarrier>,
    atask: AbstractTask,
    st: ConcreteState, st': ConcreteState,
    trans: ConcreteTransition, trans': ConcreteTransition,
    mu: ConcreteTask -> ConcreteCarrier, mu': ConcreteTask -> ConcreteCarrier)
 {
    var (ast, atrans) := ref.interp(st, trans);
    var amu := ref.measure(less, atask, st, trans, mu);
    var amu' := ref.measure(less, atask, st', trans', mu');

    LivenessAssumptions(ref, cspec, less, st, st', trans, trans', mu, mu')
    ==>
    MeasuresFor(aspec.fair, ref.lessf(less), atask, ast, atrans, amu, amu')
  }
    
  ghost predicate RefinesLocal<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(
    ref: Refinement,
    cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>,
    st: ConcreteState,
    trans: ConcreteTransition)
  {
    var (ast, atrans) := ref.interp(st, trans);

    && (cspec.init(st, trans) && cspec.invar(st, trans) ==> ref.invar(st, trans) && aspec.init(ast, atrans))
    && (ref.invar(st, trans) && cspec.invar(st, trans) ==> aspec.invar(ast, atrans))
  }

  ghost predicate RefinesInvar<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new)>(
    invar: (ConcreteState, ConcreteTransition) -> bool,
    cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    st: ConcreteState, st': ConcreteState,
    trans: ConcreteTransition, trans': ConcreteTransition)
  {
    && (st' == cspec.next(st, trans))
    && invar(st, trans)
    && cspec.invar(st, trans)
    && cspec.invar(st', trans')
    ==> 
    invar(st', trans')
  }

  ghost predicate RefinesNext<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(
    ref: Refinement,
    cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>,
    st: ConcreteState, st': ConcreteState,
    trans: ConcreteTransition, trans': ConcreteTransition)
  {
    var (ast, atrans) := ref.interp(st, trans);
    var (ast', atrans') := ref.interp(st', trans');
    
    && (st' == cspec.next(st, trans))
    && ref.invar(st, trans)
    && ref.invar(st', trans')
    && cspec.invar(st, trans)
    && cspec.invar(st', trans')
    ==>
    (ast' == aspec.next(ast, atrans))
  }

  ghost predicate RefinesLocal2<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(
    ref: Refinement,
    cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>,
    st: ConcreteState, st': ConcreteState,
    trans: ConcreteTransition, trans': ConcreteTransition)
  {
    && RefinesNext(ref, cspec, aspec, st, st', trans, trans')
    && RefinesInvar(ref.invar, cspec, st, st', trans, trans')
  }

  ghost predicate {:opaque} Refines<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(
    ref: Refinement,
    cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>)
  {
    && (forall less :: Order.WellFounded(less) ==> Order.WellFounded(ref.lessf(less)))
    && (forall st, trans :: RefinesLocal(ref, cspec, aspec, st, trans))
    && (forall st, st', trans, trans' :: RefinesLocal2(ref, cspec, aspec, st, st', trans, trans'))
    && (forall less, atask, st, st', trans, trans', mu, mu' :: RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu'))
  }

  lemma Transitivity<State1(!new), Transition1(!new), Task1(!new), Carrier1(!new), State2(!new), Transition2(!new), Task2(!new), Carrier2(!new), State3(!new), Transition3(!new), Task3(!new), Carrier3(!new)>(
    ref12: Refinement<State1, Transition1, Task1, Carrier1, State2, Transition2, Task2, Carrier2>,
    ref23: Refinement<State2, Transition2, Task2, Carrier2, State3, Transition3, Task3, Carrier3>,
    spec1: Spec.T<State1, Transition1, Task1>,
    spec2: Spec.T<State2, Transition2, Task2>,
    spec3: Spec.T<State3, Transition3, Task3>)

    requires Refines(ref12, spec1, spec2)
    requires Refines(ref23, spec2, spec3)
    ensures Refines(Compose(ref12, ref23), spec1, spec3)
  {
    reveal Refines();

    var ref13 := Compose(ref12, ref23);
    forall st1, trans1
      ensures RefinesLocal(ref13, spec1, spec3, st1, trans1)
    {
      var (st2, trans2) := ref12.interp(st1, trans1);
      var (st3, trans3) := ref23.interp(st2, trans2);

      assert RefinesLocal(ref12, spec1, spec2, st1, trans1);
      assert RefinesLocal(ref23, spec2, spec3, st2, trans2);
    }

    forall st1, st1', trans1, trans1'
      ensures RefinesLocal2(ref13, spec1, spec3, st1, st1', trans1, trans1')
    {
      var (st2, trans2) := ref12.interp(st1, trans1);
      var (st3, trans3) := ref23.interp(st2, trans2);
      var (st2', trans2') := ref12.interp(st1', trans1');
      var (st3', trans3') := ref23.interp(st2', trans2');

      assert RefinesLocal(ref12, spec1, spec2, st1, trans1);
      assert RefinesLocal(ref23, spec2, spec3, st2, trans2);
      assert RefinesLocal(ref12, spec1, spec2, st1', trans1');
      assert RefinesLocal(ref23, spec2, spec3, st2', trans2');
      assert RefinesLocal2(ref12, spec1, spec2, st1, st1', trans1, trans1');
      assert RefinesLocal2(ref23, spec2, spec3, st2, st2', trans2, trans2');
    }

    forall less1, task3, st1, st1', trans1, trans1', mu1, mu1'
      ensures RefinesTask(ref13, spec1, spec3, less1, task3, st1, st1', trans1, trans1', mu1, mu1')
    {
      var less2 := ref12.lessf(less1);
      var less3 := ref23.lessf(less2);

      var (st2, trans2) := ref12.interp(st1, trans1);
      var (st3, trans3) := ref23.interp(st2, trans2);
      var (st2', trans2') := ref12.interp(st1', trans1');
      var (st3', trans3') := ref23.interp(st2', trans2');

      var mu2 := (task2: Task2) => ref12.measure(less1, task2, st1, trans1, mu1);
      var mu2' := (task2: Task2) => ref12.measure(less1, task2, st1', trans1', mu1');
      var mu3 := ref23.measure(less2, task3, st2, trans2, mu2);
      var mu3' := ref23.measure(less2, task3, st2', trans2', mu2');

      assert RefinesLocal(ref12, spec1, spec2, st1, trans1);
      assert RefinesLocal(ref23, spec2, spec3, st2, trans2);
      assert RefinesLocal(ref12, spec1, spec2, st1', trans1');
      assert RefinesLocal(ref23, spec2, spec3, st2', trans2');
      assert RefinesLocal2(ref12, spec1, spec2, st1, st1', trans1, trans1');
      assert RefinesLocal2(ref23, spec2, spec3, st2, st2', trans2, trans2');
      forall task2: Task2
        ensures RefinesTask(ref12, spec1, spec2, less1, task2, st1, st1', trans1, trans1', mu1, mu1')
      {
      }
      assert RefinesTask(ref23, spec2, spec3, less2, task3, st2, st2', trans2, trans2', mu2, mu2');

      if LivenessAssumptions(ref13, spec1, less1, st1, st1', trans1, trans1', mu1, mu1') {
        forall task2
          ensures MeasuresFor(spec2.fair, less2, task2, st2, trans2, mu2(task2), mu2'(task2))
        {
          assert LivenessAssumptions(ref12, spec1, less1, st1, st1', trans1, trans1', mu1, mu1');
          assert RefinesTask(ref12, spec1, spec2, less1, task2, st1, st1', trans1, trans1', mu1, mu1');
          assert MeasuresFor(spec2.fair, less2, task2, st2, trans2, mu2(task2), mu2'(task2));
        }

        assert LivenessAssumptions(ref23, spec2, less2, st2, st2', trans2, trans2', mu2, mu2');
        assert MeasuresFor(spec3.fair, less3, task3, st3, trans3, mu3, mu3');

        var amu := ref13.measure(less1, task3, st1, trans1, mu1);
        var amu' := ref13.measure(less1, task3, st1', trans1', mu1');

        assert MeasuresFor(spec3.fair, less3, task3, st3, trans3, amu, amu');
      }
    }
  }

  // ghost function MeasuresAt<ConcreteTask, Carrier>(cmu: ConcreteTask -> Trace.T<Carrier>, k: nat) : ConcreteTask -> Carrier {
  //   (ctask: ConcreteTask) => Trace.At(cmu(ctask), k)
  // }

  // ghost function ComputeMeasureAt<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), Carrier(!new)>(
  //   ref: Refinement<ConcreteState, ConcreteTransition, ConcreteTask, nat, AbstractState, AbstractTransition, AbstractTask, Carrier>,
  //   cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
  //   aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>,
  //   task: AbstractTask,
  //   tr: Trace.T<(ConcreteState, ConcreteTransition)>, 
  //   cmu: ConcreteTask -> Trace.T<nat>,
  //   k: nat) : Carrier
  // {
  //   var (st, trans) := Trace.At(tr, k);
  //   var mu := MeasuresAt(cmu, k);
  //   ref.measure(task, st, trans, mu)
  // }

  // ghost function ComputeMeasure<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), Carrier(!new)>(
  //   ref: Refinement<ConcreteState, ConcreteTransition, ConcreteTask, nat, AbstractState, AbstractTransition, AbstractTask, Carrier>,
  //   cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
  //   aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>,
  //   task: AbstractTask,
  //   tr: Trace.T<(ConcreteState, ConcreteTransition)>, 
  //   cmu: ConcreteTask -> Trace.T<nat>) : (nat -> Carrier)

  //   requires forall task :: Temp.Property(Measure.TemporalTracksAE(Fn.Arity1(Spec.TemporalFair(cspec.fair)(task)), Orders.Nat()))(Trace.Zip(tr, cmu(task)))
  // {
  //   (k:nat) => ComputeMeasureAt(ref, cspec, aspec, task, tr, cmu, k)
  // }
    
  lemma InvariantInductionHelper<State(!new), Transition(!new), Task(!new)>(invar: (State, Transition) -> bool, cspec: Spec.T, tr: Trace.T<(State, Transition)>, k: nat)
    requires QTemp.Property(Spec.Temporal(cspec))(tr)
    requires forall st, trans :: cspec.init(st, trans) ==> invar(st, trans)
    requires forall k':nat :: RefinesInvar(invar, cspec, Trace.At(tr, k').0, Trace.At(tr, k'+1).0, Trace.At(tr, k').1, Trace.At(tr, k'+1).1)
    ensures Temp.Property(Temp.T(Fn.Arity1(invar)))(Trace.Shift(tr, k))
  {
    var invar0 := Fn.Arity1(invar);
    var goal := Temp.Property(Temp.T(invar0))(Trace.Shift(tr, k));

    var x0 := Trace.At(tr, 0);
    assert cspec.init(x0.0, x0.1) by {
      reveal Temp.Property();
      reveal QTemp.Property();
      assert Temp.Property(Spec.TemporalInterpretation(cspec)(Spec.Init))(tr);
    }
    
    if k == 0 {
      assert invar(x0.0, x0.1);
      assert Temp.Property(Temp.T(invar0))(Trace.Shift(tr, 0)) by {
        reveal Temp.Property();
      }
      assert goal;
    } else {
      var xk1 := Trace.At(tr, k-1);
      var xk := Trace.At(tr, k);

      InvariantInductionHelper(invar, cspec, tr, k-1);
      assert Temp.Property(Temp.T(invar0))(Trace.Shift(tr, k-1));

      assert invar(xk1.0, xk1.1) by {
        reveal Temp.Property();
      }

      assert cspec.invar(xk1.0, xk1.1) by {
        reveal QTemp.Property();
        assert Temp.Property(Spec.TemporalInterpretation(cspec)(Spec.Invar))(tr);
        reveal Temp.Property();
      }

      assert cspec.invar(xk.0, xk.1) by {
        reveal QTemp.Property();
        assert Temp.Property(Spec.TemporalInterpretation(cspec)(Spec.Invar))(tr);
        reveal Temp.Property();
      }

      assert xk.0 == cspec.next(xk1.0, xk1.1) by {
        reveal QTemp.Property();
        assert Temp.Property(Spec.TemporalInterpretation(cspec)(Spec.Next))(tr);
        reveal Temp.Property();
      }

      assert RefinesInvar(invar, cspec, xk1.0, xk.0, xk1.1, xk.1);
      assert invar(xk.0, xk.1);
      assert Temp.Property(Temp.T(invar0))(Trace.Shift(tr, k)) by {
        reveal Temp.Property();
      }

      assert goal;
    }
  }

  lemma InvariantInduction<State(!new), Transition(!new), Task(!new)>(invar: (State, Transition) -> bool, cspec: Spec.T, tr: Trace.T<(State, Transition)>)
    requires QTemp.Property(Spec.Temporal(cspec))(tr)
    requires forall st, trans :: cspec.init(st, trans) ==> invar(st, trans)
    requires forall k':nat :: RefinesInvar(invar, cspec, Trace.At(tr, k').0, Trace.At(tr, k'+1).0, Trace.At(tr, k').1, Trace.At(tr, k'+1).1)
    ensures Temp.Property(Temp.Always(Temp.T(Fn.Arity1(invar))))(tr)
  {
    reveal Temp.Property();
    forall k
      ensures Temp.Property(Temp.T(Fn.Arity1(invar)))(Trace.Shift(tr, k))
    {
      InvariantInductionHelper(invar, cspec, tr, k);
    }
  }

  ghost function EmbedMeasureToNat<Carrier(!new)>(less: Order.T, tr: Trace.T) : Trace.T -> Trace.T<nat>
    requires Order.WellFounded(less)
  {
    reveal Order.WellFounded();
    assert Order.WellFoundedTrace(less, tr);
    var fn :| Order.WellFoundedTraceMeasure(less, tr, fn);
    fn
  }

  ghost function EmbedMeasureHelper<ConcreteState, ConcreteTransition, ConcreteTask, ConcreteCarrier, AbstractTask, AbstractCarrier>(
    less: Order.T<ConcreteCarrier>,
    measure: (Order.T<ConcreteCarrier>, AbstractTask, ConcreteState, ConcreteTransition, ConcreteTask -> nat) -> AbstractCarrier,
    task: AbstractTask,
    tr: Trace.T<(ConcreteState, ConcreteTransition)>,
    mu: Trace.T<ConcreteTask -> nat>)
    : Trace.T<AbstractCarrier>
  {
    var amu := (k: nat) => measure(less, task, Trace.At(tr, k).0, Trace.At(tr, k).1, Trace.At(mu, k));
    Trace.T(states := amu, offset := 0)
  }

  ghost function EmbedMeasure<ConcreteState, ConcreteTransition, ConcreteTask, ConcreteCarrier(!new), AbstractTask, AbstractCarrier(!new)>(
    less: Order.T<ConcreteCarrier>,
    lessf: Order.T<ConcreteCarrier> -> Order.T<AbstractCarrier>,
    measure: (Order.T<ConcreteCarrier>, AbstractTask, ConcreteState, ConcreteTransition, ConcreteTask -> nat) -> AbstractCarrier)
    : (AbstractTask, Trace.T<(ConcreteState, ConcreteTransition)>, Trace.T<ConcreteTask -> nat>, nat) -> nat

    requires Order.WellFounded(less)
    requires Order.WellFounded(lessf(less))
  {
    (task: AbstractTask, tr: Trace.T<(ConcreteState, ConcreteTransition)>, mu: Trace.T<ConcreteTask -> nat>, k: nat) => 
      var amu := EmbedMeasureHelper(less, measure, task, tr, mu);
      Trace.At(EmbedMeasureToNat(lessf(less), amu)(amu), k)
  }

  ghost function Embed<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(
    ref: Refinement<ConcreteState, ConcreteTransition, ConcreteTask, nat, AbstractState, AbstractTransition, AbstractTask, AbstractCarrier>)
    : Contextual.Refinement<ConcreteState, ConcreteTransition, ConcreteTask, AbstractState, AbstractTransition, AbstractTask>
    requires Order.WellFounded(ref.lessf(Orders.Nat()))
  {
    Contextual.Refinement(
      interp := ref.interp,
      measure := EmbedMeasure(Orders.Nat(), ref.lessf, ref.measure),
      invar := ref.invar)
  }

  lemma RefinesEmbedded<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(
    ref: Refinement<ConcreteState, ConcreteTransition, ConcreteTask, nat, AbstractState, AbstractTransition, AbstractTask, AbstractCarrier>,
    cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>)

    requires Refines(ref, cspec, aspec)
    ensures Order.WellFounded(ref.lessf(Orders.Nat()))
    ensures Contextual.Refines(Embed(ref), cspec, aspec)
  {
    reveal Refines();
    reveal Contextual.Refines();

    forall trace, k, st, trans 
      ensures Contextual.RefinesLocal(Embed(ref), cspec, aspec, trace, k, st, trans)
    {
      assert RefinesLocal(ref, cspec, aspec, st, trans);
    }

    forall trace, k, st, st', trans, trans' 
      ensures Contextual.RefinesLocal2(Embed(ref), cspec, aspec, trace, k, st, st', trans, trans')
    {
      assert RefinesLocal2(ref, cspec, aspec, st, st', trans, trans');
    }

    forall trace, cmu, k:nat, atask, st, st', trans, trans', mu, mu' 
      ensures Contextual.RefinesTask(Embed(ref), cspec, aspec, trace, cmu, k, atask, st, st', trans, trans', mu, mu')
    {
      assert RefinesTask(ref, cspec, aspec, Orders.Nat(), atask, st, st', trans, trans', mu, mu');

      var amu := EmbedMeasureHelper(Orders.Nat(), ref.measure, atask, trace, cmu);
      var less := ref.lessf(Orders.Nat());
      var fn := EmbedMeasureToNat(less, amu);
      assert Order.WellFoundedTraceMeasure(less, amu, fn);
      reveal Order.WellFoundedTraceMeasure();
      if Order.TraceLess(less, amu, k) {
        assert Order.TraceLess(Order.NatLess, fn(amu), k);
      }
    }
  }
  

  // lemma Soundness<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), Carrier(!new)>(
  //   ref: Refinement<ConcreteState, ConcreteTransition, ConcreteTask, nat, AbstractState, AbstractTransition, AbstractTask, Carrier>,
  //   cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
  //   aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>)

  //   requires Refines(ref, cspec, aspec)
  //   ensures Abstraction.Refines(ref.interp, cspec, aspec)
  // {
  //   reveal Refines();

  //   var cprop := QTemp.Property(Spec.Temporal(cspec));
  //   var aprop := QTemp.Property(Abstraction.Temporal(ref.interp, aspec));

  //   forall tr
  //     ensures cprop(tr) ==> aprop(tr)
  //   {
  //     if cprop(tr) {
  //       forall task: ConcreteTask
  //         ensures Temp.Property(Measure.AEProp(Fn.Arity1(Spec.TemporalFair(cspec.fair)(task))))(tr)
  //       {
  //         reveal QTemp.Property();
  //         assert Temp.Property(Spec.TemporalInterpretation(cspec)(Spec.Fair(task)))(tr);
  //       }

  //       var cmu := (task: ConcreteTask) => Measure.TraceExpansionMeasure(tr, Fn.Arity1(Spec.TemporalFair(cspec.fair)(task)));

  //       forall k
  //         ensures Temp.Property(Temp.T(Fn.Arity1(cspec.invar)))(Trace.Shift(tr, k))
  //       {
  //         reveal Temp.Property();
  //         reveal QTemp.Property();
  //         assert Temp.Property(Spec.TemporalInterpretation(cspec)(Spec.Invar))(tr);
  //       }

  //       forall k:nat
  //         ensures RefinesInvar(ref.invar, cspec, Trace.At(tr, k).0, Trace.At(tr, k+1).0, Trace.At(tr, k).1, Trace.At(tr, k+1).1)
  //       {
  //         assert RefinesLocal2(ref, cspec, aspec, Trace.At(tr, k).0, Trace.At(tr, k+1).0, Trace.At(tr, k).1, Trace.At(tr, k+1).1);
  //       }

  //       forall k:nat
  //         ensures Temp.Property(Temp.T(Fn.Arity1(ref.invar)))(Trace.Shift(tr, k))
  //       {
  //         reveal QTemp.Property();
  //         reveal Temp.Property();
  //         assert Temp.Property(Spec.TemporalInterpretation(cspec)(Spec.Init))(tr);
  //         forall st, trans
  //           ensures cspec.init(st, trans) ==> ref.invar(st, trans)
  //         {
  //           assert RefinesLocal(ref, cspec, aspec, st, trans);
  //         }
  //         InvariantInduction(ref.invar, cspec, tr);
  //       }

  //       forall k
  //         ensures Temp.Property(Temp.T2(Fn.Arity1(Spec.TemporalNext(cspec.next))))(Trace.Shift(tr, k))
  //       {
  //         reveal Temp.Property();
  //         reveal QTemp.Property();
  //         assert Temp.Property(Spec.TemporalInterpretation(cspec)(Spec.Next))(tr);
  //       }

  //       forall elem
  //         ensures Temp.Property(Abstraction.TemporalInterpretation(ref.interp, aspec)(elem))(tr)
  //       {
  //         if elem.Fair? {
  //           reveal Measure.TraceExpansionBase();
  //           var amu := Trace.T(states := ComputeMeasure(ref, cspec, aspec, elem.task, tr, cmu), offset := 0);
  //           var aprop := Fn.Arity1(Spec.TemporalFair(aspec.fair)(elem.task));
  //           var apropm := Temp.T2(Fn.Arity1(Measure.TracksAE(aprop, ref.lessf(Orders.Nat()))));
  //           var atrm := Trace.Zip(Trace.Map(Fn.Arity1(ref.interp), tr), amu);
  //           forall k:nat
  //             ensures Temp.Property(apropm)(Trace.Shift(atrm, k))
  //           {
  //             var (st, trans) := Trace.At(tr, k);
  //             var (st', trans') := Trace.At(tr, k+1);
  //             var (ast, atrans) := ref.interp(st, trans);
  //             var (ast', atrans') := ref.interp(st', trans');

  //             reveal Temp.Property();

  //             assert Temp.Property(Temp.T2(Fn.Arity1(Spec.TemporalNext(cspec.next))))(Trace.Shift(tr, k));
  //             assert Temp.Property(Temp.T(Fn.Arity1(cspec.invar)))(Trace.Shift(tr, k));
  //             assert Temp.Property(Temp.T(Fn.Arity1(cspec.invar)))(Trace.Shift(tr, k+1));

  //             forall ctask
  //               ensures MeasuresFor(cspec.fair, Orders.Nat(), ctask, st, trans, MeasuresAt(cmu, k)(ctask), MeasuresAt(cmu, k+1)(ctask))
  //             {
  //               var cprop := Fn.Arity1(Spec.TemporalFair(cspec.fair)(ctask));
  //               assert Measure.TraceExpansionBase(tr, cprop, cmu(ctask));

  //               var cpropm := Temp.T2(Fn.Arity1(Measure.TracksAE(cprop, Orders.Nat())));
  //               assert Temp.Property(cpropm)(Trace.Shift(Trace.Zip(tr, cmu(ctask)), k));
  //             }

  //             assert LivenessAssumptions(ref, cspec, Orders.Nat(), st, st', trans, trans', MeasuresAt(cmu, k), MeasuresAt(cmu, k+1));
  //             assert RefinesTask(ref, cspec, aspec, elem.task, Orders.Nat(), st, st', trans, trans', MeasuresAt(cmu, k), MeasuresAt(cmu, k+1));
  //           }
  //           reveal Temp.Property();
  //           Measure.TraceContraction(Trace.Map(Fn.Arity1(ref.interp), tr), Fn.Arity1(Spec.TemporalFair(aspec.fair)(elem.task)), amu, ref.lessf(Orders.Nat()));
  //           Temp.Variance(Fn.Arity1(ref.interp), Spec.TemporalInterpretation(aspec)(elem), tr);
  //           assert Temp.Property(Abstraction.TemporalInterpretation(ref.interp, aspec)(elem))(tr);
  //         } else if elem.Init? {
  //           reveal QTemp.Property();
  //           reveal Temp.Property();
  //           assert Temp.Property(Spec.TemporalInterpretation(cspec)(Spec.Init))(tr);
  //           assert RefinesLocal(ref, cspec, aspec, Trace.At(tr, 0).0, Trace.At(tr, 0).1);
  //           Temp.Variance(Fn.Arity1(ref.interp), Spec.TemporalInterpretation(aspec)(elem), tr);
  //           assert Temp.Property(Abstraction.TemporalInterpretation(ref.interp, aspec)(elem))(tr);
  //         } else if elem.Invar? {
  //           reveal QTemp.Property();
  //           reveal Temp.Property();
  //           forall k:nat
  //             ensures Temp.Property(Spec.TemporalInterpretation(aspec)(elem).temp)(Trace.Shift(Trace.Functor(Fn.Arity1(ref.interp))(tr), k))
  //           {
  //             assert Temp.Property(Temp.T2(Fn.Arity1(Spec.TemporalNext(cspec.next))))(Trace.Shift(tr, k));
  //             assert Temp.Property(Temp.T(Fn.Arity1(cspec.invar)))(Trace.Shift(tr, k));
  //             assert RefinesLocal(ref, cspec, aspec, Trace.At(tr, k).0, Trace.At(tr, k).1);
  //           }
  //           assert Temp.Property(Spec.TemporalInterpretation(aspec)(Spec.Invar))(Trace.Functor(Fn.Arity1(ref.interp))(tr));
  //           Temp.Variance(Fn.Arity1(ref.interp), Spec.TemporalInterpretation(aspec)(elem), tr);
  //           assert Temp.Property(Abstraction.TemporalInterpretation(ref.interp, aspec)(elem))(tr);
  //         } else {
  //           reveal QTemp.Property();
  //           reveal Temp.Property();
  //           forall k:nat
  //             ensures Temp.Property(Spec.TemporalInterpretation(aspec)(elem).temp)(Trace.Shift(Trace.Functor(Fn.Arity1(ref.interp))(tr), k))
  //           {
  //             assert Temp.Property(Temp.T2(Fn.Arity1(Spec.TemporalNext(cspec.next))))(Trace.Shift(tr, k));
  //             assert Temp.Property(Temp.T(Fn.Arity1(cspec.invar)))(Trace.Shift(tr, k));
  //             assert Temp.Property(Temp.T(Fn.Arity1(cspec.invar)))(Trace.Shift(tr, k+1));

  //             assert RefinesLocal2(ref, cspec, aspec, Trace.At(tr, k).0, Trace.At(tr, k+1).0, Trace.At(tr, k).1, Trace.At(tr, k+1).1);

  //             assert RefinesLocal(ref, cspec, aspec, Trace.At(tr, k).0, Trace.At(tr, k).1);
  //             assert RefinesLocal(ref, cspec, aspec, Trace.At(tr, k+1).0, Trace.At(tr, k+1).1);
  //           }
  //           assert Temp.Property(Spec.TemporalInterpretation(aspec)(Spec.Next))(Trace.Functor(Fn.Arity1(ref.interp))(tr));
  //           Temp.Variance(Fn.Arity1(ref.interp), Spec.TemporalInterpretation(aspec)(elem), tr);
  //           assert Temp.Property(Abstraction.TemporalInterpretation(ref.interp, aspec)(elem))(tr);
  //         }
  //       }
  //       reveal QTemp.Property();
  //       assert QTemp.Property(QTemp.ForAll(Abstraction.TemporalInterpretation(ref.interp, aspec)))(tr);
  //       assert aprop(tr);
  //     }
  //   }
  //   reveal Fn.Implies();
  // }
}

module SimpleInductive {
  import Spec = SimpleSpec
  import Fn = Function
  import Inductive = SpecInductive
  import Abstraction = SimpleSpecAbstraction
  import Order

  datatype Refinement<!ConcreteState, !ConcreteTransition, !ConcreteTask, !ConcreteCarrier, !AbstractState, !AbstractTransition, !AbstractTask, !AbstractCarrier> = Refinement(
    lessf: Order.T<ConcreteCarrier> -> Order.T<AbstractCarrier>,
    interp: Abstraction.T<ConcreteState, ConcreteTransition, AbstractState, AbstractTransition>,
    measure: (Order.T<ConcreteCarrier>, AbstractTask, ConcreteState, ConcreteTransition, ConcreteTask -> ConcreteCarrier) -> AbstractCarrier,
    invar: ConcreteState -> bool)

  function IdentityMeasure<State, Transition, Task, Carrier>(less: Order.T<Carrier>, task: Task, st: State, trans: Transition, mu: Task -> Carrier) : Carrier {
     mu(task)
  }

  function IdentityRefinement<State, Transition, Task, Carrier>() : Refinement<State, Transition, Task, Carrier, State, Transition, Task, Carrier> {
    Refinement(lessf := Fn.Identity, interp := Abstraction.Identity(), measure := IdentityMeasure, invar := Fn.Constant(true))
  }

  function IdentityRefinementT<State, Transition, Task, Carrier>(id: Carrier -> Carrier) : Refinement<State, Transition, Task, Carrier, State, Transition, Task, Carrier> {
    IdentityRefinement<State, Transition, Task, Carrier>()
  }

  datatype RefinementSafeCore<!ConcreteState, !ConcreteTransition, !AbstractState, !AbstractTransition> = RefinementSafeCore(interp: Abstraction.T, invar: ConcreteState -> bool)

  function SafeCore<ConcreteState, ConcreteTransition, ConcreteTask, ConcreteCarrier, AbstractState, AbstractTransition, AbstractTask, AbstractCarrier>(ref: Refinement) : RefinementSafeCore<ConcreteState, ConcreteTransition, AbstractState, AbstractTransition> {
    RefinementSafeCore(interp := ref.interp, invar := ref.invar)
  }

  ghost function ComposeMeasureHelper<State1(!new), Transition1(!new), Task1(!new), Carrier1(!new), Task2(!new), Carrier2(!new)>(
    measure12: (Order.T<Carrier1>, Task2, State1, Transition1, Task1 -> Carrier1) -> Carrier2,
    less1: Order.T<Carrier1>,
    st1: State1,
    trans1: Transition1,
    mu1: Task1 -> Carrier1)
    : Task2 -> Carrier2
  {
    (task2: Task2) => measure12(less1, task2, st1, trans1, mu1)
  }
    
  ghost function ComposeMeasure<State1(!new), Transition1(!new), Task1(!new), Carrier1(!new), State2(!new), Transition2(!new), Task2(!new), Carrier2(!new), Task3(!new), Carrier3(!new)>(
    lessf: Order.T<Carrier1> -> Order.T<Carrier2>,
    interp12: Abstraction.T<State1, Transition1, State2, Transition2>,
    measure12: (Order.T<Carrier1>, Task2, State1, Transition1, Task1 -> Carrier1) -> Carrier2,
    measure23: (Order.T<Carrier2>, Task3, State2, Transition2, Task2 -> Carrier2) -> Carrier3)
    : (Order.T<Carrier1>, Task3, State1, Transition1, Task1 -> Carrier1) -> Carrier3
  {
    (less1: Order.T<Carrier1>, task3: Task3, st1: State1, trans1: Transition1, mu1: Task1 -> Carrier1) =>
      var st2 := interp12.st(st1);
      var trans2 := interp12.trans(trans1);
      var less2 := lessf(less1);
      var mu2 := ComposeMeasureHelper(measure12, less1, st1, trans1, mu1); // (task2: Task2) => measure12(less1, task2, st1, trans1, mu1);
      measure23(less2, task3, st2, trans2, mu2)
  }

  ghost function ComposeInvar<State1(!new), Transition1(!new), State2(!new), Transition2(!new)>(invar1: State1 -> bool, invar2: State2 -> bool, interp12: Abstraction.T<State1, Transition1, State2, Transition2>) : State1 -> bool {
    (st1: State1) =>
      var st2 := interp12.st(st1);
      && invar1(st1)
      && invar2(st2)
  }

  ghost function Compose<State1(!new), Transition1(!new), Task1(!new), Carrier1(!new), State2(!new), Transition2(!new), Task2(!new), Carrier2(!new), State3(!new), Transition3(!new), Task3(!new), Carrier3(!new)>(
    ref12: Refinement<State1, Transition1, Task1, Carrier1, State2, Transition2, Task2, Carrier2>,
    ref23: Refinement<State2, Transition2, Task2, Carrier2, State3, Transition3, Task3, Carrier3>)
    : Refinement<State1, Transition1, Task1, Carrier1, State3, Transition3, Task3, Carrier3>
  {
    Refinement(
      lessf := Fn.Compose(ref12.lessf, ref23.lessf),
      interp := Abstraction.Compose(ref12.interp, ref23.interp),
      measure := ComposeMeasure(ref12.lessf, ref12.interp, ref12.measure, ref23.measure),
      invar := ComposeInvar(ref12.invar, ref23.invar, ref12.interp)
    )
  }

  ghost predicate MeasuresFor<State, Transition, Task, Carrier>(
    fair: (Task, State, Transition) -> bool,
    less: Order.T<Carrier>,
    task: Task,
    st: State,
    trans: Transition,
    mu: Carrier,
    mu': Carrier) {

    fair(task, st, trans) || less(mu', mu)
  }

  ghost predicate LivenessAssumptions<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(
    ref: Refinement,
    cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    less: Order.T<ConcreteCarrier>,
    st: ConcreteState, st': ConcreteState,
    trans: ConcreteTransition, trans': ConcreteTransition,
    mu: ConcreteTask -> ConcreteCarrier, mu': ConcreteTask -> ConcreteCarrier)
  {
    && (st' == cspec.next(st, trans))
    && ref.invar(st)
    && ref.invar(st')
    && cspec.invar(st, trans)
    && cspec.invar(st', trans')
    && (forall ctask :: MeasuresFor(cspec.fair, less, ctask, st, trans, mu(ctask), mu'(ctask)))
  }

  ghost predicate RefinesTask<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(
    ref: Refinement,
    cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>,
    less: Order.T<ConcreteCarrier>,
    atask: AbstractTask,
    st: ConcreteState, st': ConcreteState,
    trans: ConcreteTransition, trans': ConcreteTransition,
    mu: ConcreteTask -> ConcreteCarrier, mu': ConcreteTask -> ConcreteCarrier)
 {
    var ast := ref.interp.st(st);
    var atrans := ref.interp.trans(trans);
    var amu := ref.measure(less, atask, st, trans, mu);
    var amu' := ref.measure(less, atask, st', trans', mu');

    LivenessAssumptions(ref, cspec, less, st, st', trans, trans', mu, mu')
    ==>
    MeasuresFor(aspec.fair, ref.lessf(less), atask, ast, atrans, amu, amu')
  }

  ghost predicate RefinesLocal<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new)>(
    ref: RefinementSafeCore<ConcreteState, ConcreteTransition, AbstractState, AbstractTransition>,
    cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>,
    st: ConcreteState,
    trans: ConcreteTransition)
  {
    var ast := ref.interp.st(st);
    var atrans := ref.interp.trans(trans);

    var st' := cspec.next(st, trans);
    var ast' := ref.interp.st(st');

    && ref.invar(st)
    && cspec.invar(st, trans)
    ==> 
    && aspec.invar(ast, atrans)
    && ref.invar(st')
    && (ast' == aspec.next(ast, atrans))
  }

  ghost predicate RefinesInit<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new)>(
    ref: RefinementSafeCore<ConcreteState, ConcreteTransition, AbstractState, AbstractTransition>,
    cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>,
    st: ConcreteState)
  {
    cspec.init(st) ==> ref.invar(st) && aspec.init(ref.interp.st(st))
  }

  ghost predicate {:opaque} Refines<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(
    ref: Refinement,
    cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>)
  {
    && (forall less :: Order.WellFounded(less) ==> Order.WellFounded(ref.lessf(less)))
    && (forall st :: RefinesInit(SafeCore(ref), cspec, aspec, st))
    && (forall st, trans :: RefinesLocal(SafeCore(ref), cspec, aspec, st, trans))
    && (forall less, atask, st, st', trans, trans', mu, mu' :: RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu'))
  }

  lemma IdentityRefines<State(!new), Transition(!new), Task(!new), Carrier(!new)>(spec: Spec.T<State, Transition, Task>, id: Carrier -> Carrier)
    ensures Refines(IdentityRefinementT(id), spec, spec)
  {
    reveal Refines();
  }

  lemma Congruence<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(
    ref: Refinement,
    ref': Refinement,
    cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>)

    requires Refines(ref, cspec, aspec)
    requires ref' == ref.(interp := ref'.interp)
    requires Abstraction.Equiv(ref.interp, ref'.interp)
    ensures Refines(ref', cspec, aspec)
  {
    reveal Refines();
    reveal Fn.Equiv();

    forall st
      ensures RefinesInit(SafeCore(ref'), cspec, aspec, st)
    {
      assert RefinesInit(SafeCore(ref), cspec, aspec, st);
    }
    forall st, trans
      ensures RefinesLocal(SafeCore(ref'), cspec, aspec, st, trans)
    {
      assert RefinesLocal(SafeCore(ref), cspec, aspec, st, trans);
    }
    forall less, atask, st, st', trans, trans', mu, mu'
      ensures RefinesTask(ref', cspec, aspec, less, atask, st, st', trans, trans', mu, mu')
    {
      assert RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu');
    }
  }
    
  lemma CongruenceIdentityElimL<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(
    ref: Refinement,
    ref': Refinement,
    cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>)

    requires Refines(ref', cspec, aspec)
    requires ref' == ref.(interp := Compose(IdentityRefinement(), ref).interp)
    // requires Abstraction.Equiv(ref.interp, ref'.interp)
    ensures Refines(ref, cspec, aspec)
  {
    reveal Fn.Equiv();
    Congruence(ref', ref, cspec, aspec);
  }

  lemma CongruenceIdentityElimR<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(
    ref: Refinement,
    ref': Refinement,
    cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>)

    requires Refines(ref', cspec, aspec)
    requires ref' == ref.(interp := Compose(ref, IdentityRefinement()).interp)
    // requires Abstraction.Equiv(ref.interp, ref'.interp)
    ensures Refines(ref, cspec, aspec)
  {
    reveal Fn.Equiv();
    Congruence(ref', ref, cspec, aspec);
  }

  lemma Transitivity<State1(!new), Transition1(!new), Task1(!new), Carrier1(!new), State2(!new), Transition2(!new), Task2(!new), Carrier2(!new), State3(!new), Transition3(!new), Task3(!new), Carrier3(!new)>(
    ref12: Refinement<State1, Transition1, Task1, Carrier1, State2, Transition2, Task2, Carrier2>,
    ref23: Refinement<State2, Transition2, Task2, Carrier2, State3, Transition3, Task3, Carrier3>,
    spec1: Spec.T<State1, Transition1, Task1>,
    spec2: Spec.T<State2, Transition2, Task2>,
    spec3: Spec.T<State3, Transition3, Task3>)

    requires Refines(ref12, spec1, spec2)
    requires Refines(ref23, spec2, spec3)
    ensures Refines(Compose(ref12, ref23), spec1, spec3)
  {
    reveal Refines();

    var ref13 := Compose(ref12, ref23);

    forall st1
      ensures RefinesInit(SafeCore(ref13), spec1, spec3, st1)
    {
      var st2 := ref12.interp.st(st1);

      assert RefinesInit(SafeCore(ref12), spec1, spec2, st1);
      assert RefinesInit(SafeCore(ref23), spec2, spec3, st2);
    }

    forall st1, trans1
      ensures RefinesLocal(SafeCore(ref13), spec1, spec3, st1, trans1)
    {
      var st2 := ref12.interp.st(st1);
      var trans2 := ref12.interp.trans(trans1);

      assert RefinesLocal(SafeCore(ref12), spec1, spec2, st1, trans1);
      assert RefinesLocal(SafeCore(ref23), spec2, spec3, st2, trans2);
    }

    forall less1, task3, st1, st1', trans1, trans1', mu1, mu1'
      ensures RefinesTask(ref13, spec1, spec3, less1, task3, st1, st1', trans1, trans1', mu1, mu1')
    {
      var less2 := ref12.lessf(less1);
      var less3 := ref23.lessf(less2);

      var st2 := ref12.interp.st(st1);
      var st3 := ref23.interp.st(st2);
      var st2' := ref12.interp.st(st1');
      var st3' := ref23.interp.st(st2');
      var trans2 := ref12.interp.trans(trans1);
      var trans3 := ref23.interp.trans(trans2);
      var trans2' := ref12.interp.trans(trans1');
      var trans3' := ref23.interp.trans(trans2');

      var mu2 := (task2: Task2) => ref12.measure(less1, task2, st1, trans1, mu1);
      var mu2' := (task2: Task2) => ref12.measure(less1, task2, st1', trans1', mu1');
      var mu3 := ref23.measure(less2, task3, st2, trans2, mu2);
      var mu3' := ref23.measure(less2, task3, st2', trans2', mu2');

      assert RefinesLocal(SafeCore(ref12), spec1, spec2, st1, trans1);
      assert RefinesLocal(SafeCore(ref23), spec2, spec3, st2, trans2);
      assert RefinesLocal(SafeCore(ref12), spec1, spec2, st1', trans1');
      assert RefinesLocal(SafeCore(ref23), spec2, spec3, st2', trans2');
      forall task2: Task2
        ensures RefinesTask(ref12, spec1, spec2, less1, task2, st1, st1', trans1, trans1', mu1, mu1')
      {
      }
      assert RefinesTask(ref23, spec2, spec3, less2, task3, st2, st2', trans2, trans2', mu2, mu2');

      if LivenessAssumptions(ref13, spec1, less1, st1, st1', trans1, trans1', mu1, mu1') {
        forall task2
          ensures Inductive.MeasuresFor(spec2.fair, less2, task2, st2, trans2, mu2(task2), mu2'(task2))
        {
          assert LivenessAssumptions(ref12, spec1, less1, st1, st1', trans1, trans1', mu1, mu1');
          assert RefinesTask(ref12, spec1, spec2, less1, task2, st1, st1', trans1, trans1', mu1, mu1');
          assert Inductive.MeasuresFor(spec2.fair, less2, task2, st2, trans2, mu2(task2), mu2'(task2));
        }

        assert LivenessAssumptions(ref23, spec2, less2, st2, st2', trans2, trans2', mu2, mu2');
        assert Inductive.MeasuresFor(spec3.fair, less3, task3, st3, trans3, mu3, mu3');

        var amu := ref13.measure(less1, task3, st1, trans1, mu1);
        var amu' := ref13.measure(less1, task3, st1', trans1', mu1');

        assert Inductive.MeasuresFor(spec3.fair, less3, task3, st3, trans3, amu, amu');
      }
    }
  }

  ghost function Embed<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(ref: Refinement) : Inductive.Refinement {
    Inductive.Refinement(
      lessf := ref.lessf,
      interp := Abstraction.Embed(ref.interp),
      measure := ref.measure,
      invar := Fn.Eager(Fn.Compose(ref.invar, Fn.Constant)))
  }

  lemma RefinesEmbedded<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(
    ref: Refinement,
    cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
    aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>)

    requires Refines(ref, cspec, aspec)
    ensures Inductive.Refines(Embed(ref), Spec.Embed(cspec), Spec.Embed(aspec))
  {
    reveal Refines();
    reveal Inductive.Refines();

    forall st, trans
      ensures Inductive.RefinesLocal(Embed(ref), Spec.Embed(cspec), Spec.Embed(aspec), st, trans)
    {
      assert RefinesInit(SafeCore(ref), cspec, aspec, st);
      assert RefinesLocal(SafeCore(ref), cspec, aspec, st, trans);
    }

    forall st, st', trans, trans'
      ensures Inductive.RefinesLocal2(Embed(ref), Spec.Embed(cspec), Spec.Embed(aspec), st, st', trans, trans')
    {
      assert RefinesLocal(SafeCore(ref), cspec, aspec, st, trans);
      assert RefinesLocal(SafeCore(ref), cspec, aspec, st', trans');
    }

    forall less, atask, st, st', trans, trans', mu, mu'
      ensures Inductive.RefinesTask(Embed(ref), Spec.Embed(cspec), Spec.Embed(aspec), less, atask, st, st', trans, trans', mu, mu')
    {
      assert RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu');
    }
  }
}

// module TestInductive {
//   import Spec = SimpleSpec
//   import Fn = Function
//   import Inductive = SimpleInductive
//   import Abstraction = SimpleSpecAbstraction
//   import Order

//   datatype Refinement<!ConcreteState, !ConcreteTransition, !ConcreteTask, !ConcreteTaskCarrier, !ConcreteCarrier, !AbstractState, !AbstractTransition, !AbstractTask, !AbstractTaskCarrier, !AbstractCarrier> = Refinement(
//     lessf: Order.T<ConcreteCarrier> -> Order.T<AbstractCarrier>,
//     muf: (ConcreteTaskCarrier -> ConcreteCarrier) -> (AbstractTaskCarrier -> AbstractCarrier),
//     interp: Abstraction.T<ConcreteState, ConcreteTransition, AbstractState, AbstractTransition>,
//     measure: (AbstractTask, ConcreteState, ConcreteTransition) -> AbstractTaskCarrier,
//     invar: ConcreteState -> bool)

//   lemma IdentityElimL<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(
//     ref: Refinement,
//     ref': Refinement,
//     cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
//     aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>)

//     requires Refines(Compose(IdentityRefinement(), ref), cspec, aspec)
//     ensures Refines(ref, cspec, aspec)
//   {
//     reveal Refines();

//     var ref' := Compose(IdentityRefinement(), ref);
//     forall less
//       ensures Order.WellFounded(less) ==> Order.WellFounded(ref.lessf(less))
//     {
//       assert Order.WellFounded(less) ==> Order.WellFounded(ref'.lessf(less));
//     }
//     forall st
//       ensures RefinesInit(SafeCore(ref), cspec, aspec, st)
//     {
//       assert RefinesInit(SafeCore(ref'), cspec, aspec, st);
//     }
//     forall st, trans
//       ensures RefinesLocal(SafeCore(ref), cspec, aspec, st, trans)
//     {
//       assert RefinesLocal(SafeCore(ref'), cspec, aspec, st, trans);
//     }
//     forall less, atask, st, st', trans, trans', mu, mu'
//       ensures RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu')
//     {
//       assert RefinesTask(ref', cspec, aspec, less, atask, st, st', trans, trans', mu, mu');

//       var ast := ref.interp.st(st);
//       var atrans := ref.interp.trans(trans);
//       var amu := ref.measure(less, atask, st, trans, mu);
//       var amu' := ref.measure(less, atask, st', trans', mu');

//       var xast := ref'.interp.st(st);
//       var xatrans := ref'.interp.trans(trans);
//       var xamu := ref'.measure(less, atask, st, trans, mu);
//       var xamu' := ref'.measure(less, atask, st', trans', mu');

//       assert ast == xast;
//       assert atrans == xatrans;

//       // assume ref'.lessf(less) == ref.lessf(less);
//       if ref'.lessf(less)(xamu', xamu) {
//         var mu2 := ComposeMeasureHelper(IdentityMeasure, less, st, trans, mu);
//         var mu2' := ComposeMeasureHelper(IdentityMeasure, less, st, trans, mu');

//         assert less(mu2', mu2);

//         assert xamu == ref.measure(less, atask, st, trans, mu2);
//         // assert xamu == amu;
//         // assert xamu' == amu';
//         // var mu2 := task2 => mu(task2);
//         // assert xamu == ref.measure(less, atask, st, trans, mu2);
//         // assert xamu' == ref.measure(less, atask, st, trans, mu');
//         assert ref.lessf(less)(amu', amu);
//       }

//       // if fair(atask, ast, atrans) {
//       //   assert fair(atask, xast, xatrans);
//       // }

//       // assert amu == xamu;
//       // assert amu' == xamu';

//       if LivenessAssumptions(ref, cspec, less, st, st', trans, trans', mu, mu') {
//         assert LivenessAssumptions(ref', cspec, less, st, st', trans, trans', mu, mu');
//         assert MeasuresFor(aspec.fair, ref'.lessf(less), atask, ast, atrans, amu, amu');
//         assert MeasuresFor(aspec.fair, ref.lessf(less), atask, ast, atrans, amu, amu');
//       }
//     }
//     assert Refines(ref, cspec, aspec);
//   }

//   lemma IdentityElimR<ConcreteState(!new), ConcreteTransition(!new), ConcreteTask(!new), ConcreteCarrier(!new), AbstractState(!new), AbstractTransition(!new), AbstractTask(!new), AbstractCarrier(!new)>(
//     ref: Refinement,
//     ref': Refinement,
//     cspec: Spec.T<ConcreteState, ConcreteTransition, ConcreteTask>,
//     aspec: Spec.T<AbstractState, AbstractTransition, AbstractTask>)

//     requires Refines(Compose(ref, IdentityRefinement()), cspec, aspec)
//     ensures Refines(ref, cspec, aspec)
//   {
//     reveal Refines();

//     var ref' := Compose(ref, IdentityRefinement());
//     forall less
//       ensures Order.WellFounded(less) ==> Order.WellFounded(ref.lessf(less))
//     {
//       assert Order.WellFounded(less) ==> Order.WellFounded(ref'.lessf(less));
//     }
//     forall st
//       ensures RefinesInit(SafeCore(ref), cspec, aspec, st)
//     {
//       assert RefinesInit(SafeCore(ref'), cspec, aspec, st);
//     }
//     forall st, trans
//       ensures RefinesLocal(SafeCore(ref), cspec, aspec, st, trans)
//     {
//       assert RefinesLocal(SafeCore(ref'), cspec, aspec, st, trans);
//     }
//     forall less, atask, st, st', trans, trans', mu, mu'
//       ensures RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu')
//     {
//       assert RefinesTask(ref', cspec, aspec, less, atask, st, st', trans, trans', mu, mu');
//     }
//     assert Refines(ref, cspec, aspec);
//   }

// }
