include "std.dfy"
include "spec.dfy"
include "principle.dfy"

// module SpecStrengthen {
//   import Fn = Function
//   import Spec
//   import Abstraction = SpecAbstraction
//   import Inductive = SpecInductive

//   function Init<State(!new), Transition(!new), Task>(spec: Spec.T, init: (State, Transition) -> bool) : Spec.T {
//     spec.(init := Fn.Arity12(Fn.And(Fn.Arity1(spec.init), Fn.Arity1(init))))
//   }

//   function Invar<State(!new), Transition(!new), Task>(spec: Spec.T, invar: (State, Transition) -> bool) : Spec.T {
//     spec.(invar := Fn.Arity12(Fn.And(Fn.Arity1(spec.invar), Fn.Arity1(invar))))
//   }
// }

module SpecStrength {
  import Inductive = SimpleInductive
  import BaseSpec = SimpleSpec
  import Order

  lemma Invar<CS(!new), CT(!new), CF(!new), CC(!new), AS(!new), AT(!new), AF(!new), AC(!new)>(
    ref: Inductive.Refinement<CS, CT, CF, CC, AS, AT, AF, AC>,
    cspec: BaseSpec.T<CS, CT, CF>,
    aspec: BaseSpec.T<AS, AT, AF>,
    invar: CS -> bool)

    requires Inductive.Refines(ref, cspec, aspec)
    requires forall st :: ref.invar(st) && cspec.init(st) && aspec.init(ref.interp.st(st)) ==> ref.(invar := invar).invar(st)
    requires forall st, trans :: ref.(invar := invar).invar(st) && cspec.invar(st, trans) ==> ref.invar(st)
    requires forall st, trans :: 
      var ref' := ref.(invar := invar);
      var ast := ref.interp.st(st);
      var atrans := ref.interp.trans(trans);
      var st' := cspec.next(st, trans);
      var ast' := ref.interp.st(st');
      ref'.invar(st) && ref.invar(st) && ref.invar(st') && cspec.invar(st, trans) && aspec.invar(ast, atrans) && (ast' == aspec.next(ast, atrans)) ==> ref'.invar(st')
    
    ensures Inductive.Refines(ref.(invar := invar), cspec, aspec)
  {
    reveal Inductive.Refines();

    var ref' := ref.(invar := invar);

    assert ref.interp.st == ref'.interp.st;
    assert ref.interp.trans == ref'.interp.trans;

    forall less
      ensures Order.WellFounded(less) ==> Order.WellFounded(ref'.lessf(less))
    {
    }
    forall st
      ensures Inductive.RefinesInit(Inductive.SafeCore(ref'), cspec, aspec, st)
    {
      assert Inductive.RefinesInit(Inductive.SafeCore(ref), cspec, aspec, st);
      if ref.invar(st) && cspec.init(st) && aspec.init(ref.interp.st(st)) {
        assert ref'.invar(st);
      }
    }
    forall st, trans
      ensures Inductive.RefinesLocal(Inductive.SafeCore(ref'), cspec, aspec, st, trans)
    {
      var ast := ref.interp.st(st);
      var atrans := ref.interp.trans(trans);

      var st' := cspec.next(st, trans);
      var ast' := ref.interp.st(st');

      assert Inductive.RefinesLocal(Inductive.SafeCore(ref), cspec, aspec, st, trans);

      if ref'.invar(st) && cspec.invar(st, trans) {
        assert ref.invar(st);
      }

      if ref'.invar(st) && ref.invar(st) && cspec.invar(st, trans) && (st' == cspec.next(st, trans)) && aspec.invar(ast, atrans) && (ast' == aspec.next(ast, atrans)) {
        assert ref'.invar(st');
      }
    }
    forall less, atask, st, st', trans, trans', mu, mu'
      ensures Inductive.RefinesTask(ref', cspec, aspec, less, atask, st, st', trans, trans', mu, mu')
    {
      var ast := ref.interp.st(st);
      var atrans := ref.interp.trans(trans);

      var st' := cspec.next(st, trans);
      var ast' := ref.interp.st(st');

      assert Inductive.RefinesLocal(Inductive.SafeCore(ref), cspec, aspec, st, trans);
      assert Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu');

      if ref'.invar(st) && cspec.invar(st, trans) {
        assert ref.invar(st);
        assert ref.invar(st');
      }

      if Inductive.LivenessAssumptions(ref', cspec, less, st, st', trans, trans', mu, mu') {
        assert ref'.invar(st) && cspec.invar(st, trans);
        assert ref.invar(st);
        assert ref'.invar(st');
        assert Inductive.LivenessAssumptions(ref, cspec, less, st, st', trans, trans', mu, mu');
      }
    }
  }

  lemma Weakening<CS(!new), CT(!new), CF(!new), CC(!new), AS(!new), AT(!new), AF(!new), AC(!new)>(
    ref: Inductive.Refinement<CS, CT, CF, CC, AS, AT, AF, AC>,
    cspec: BaseSpec.T<CS, CT, CF>,
    aspec: BaseSpec.T<AS, AT, AF>,
    cinit: CS -> bool, cinvar: (CS, CT) -> bool)

    requires Inductive.Refines(ref, cspec, aspec)
    requires forall st | cinit(st) :: cspec.init(st)
    requires forall st, trans | cinvar(st, trans) :: cspec.invar(st, trans)
    ensures Inductive.Refines(ref, cspec.(init := cinit, invar := cinvar), aspec)
  {
    reveal Inductive.Refines();

    var cspec' := cspec.(init := cinit, invar := cinvar);
    forall less
      ensures Order.WellFounded(less) ==> Order.WellFounded(ref.lessf(less))
    {
    }
    forall st
      ensures Inductive.RefinesInit(Inductive.SafeCore(ref), cspec', aspec, st)
    {
      assert Inductive.RefinesInit(Inductive.SafeCore(ref), cspec, aspec, st);
    }
    forall st, trans
      ensures Inductive.RefinesLocal(Inductive.SafeCore(ref), cspec', aspec, st, trans)
    {
      assert Inductive.RefinesLocal(Inductive.SafeCore(ref), cspec, aspec, st, trans);
    }
    forall less, atask, st, st', trans, trans', mu, mu'
      ensures Inductive.RefinesTask(ref, cspec', aspec, less, atask, st, st', trans, trans', mu, mu')
    {
      assert Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu');
    }
  }

  ghost predicate {:opaque} StrengtheningInit<CS(!new), CT(!new), CF(!new), CC(!new), AS(!new), AT(!new), AF(!new), AC(!new)>(
    ref: Inductive.Refinement<CS, CT, CF, CC, AS, AT, AF, AC>,
    cspec: BaseSpec.T<CS, CT, CF>,
    aspec: BaseSpec.T<AS, AT, AF>,
    ainit: AS -> bool)
  {
    forall st :: cspec.init(st) && ref.invar(st) && aspec.init(ref.interp.st(st)) ==> ainit(ref.interp.st(st))
  }

  ghost predicate {:opaque} StrengtheningInvar<CS(!new), CT(!new), CF(!new), CC(!new), AS(!new), AT(!new), AF(!new), AC(!new)>(
    ref: Inductive.Refinement<CS, CT, CF, CC, AS, AT, AF, AC>,
    cspec: BaseSpec.T<CS, CT, CF>,
    aspec: BaseSpec.T<AS, AT, AF>,
    ainvar: (AS, AT) -> bool)
  {
    forall st, trans ::
      var ast := ref.interp.st(st);
      var atrans := ref.interp.trans(trans);
      var st' := cspec.next(st, trans);
      var ast' := aspec.next(ast, atrans);
      ref.invar(st) && cspec.invar(st, trans) && aspec.invar(ast, atrans) && ast' == ref.interp.st(st') ==> ainvar(ast, atrans)
  }

  lemma Strengthening<CS(!new), CT(!new), CF(!new), CC(!new), AS(!new), AT(!new), AF(!new), AC(!new)>(
    ref: Inductive.Refinement<CS, CT, CF, CC, AS, AT, AF, AC>,
    cspec: BaseSpec.T<CS, CT, CF>,
    aspec: BaseSpec.T<AS, AT, AF>,
    ainit: AS -> bool, ainvar: (AS, AT) -> bool)

    // requires forall st :: cspec.init(st) && ref.invar(st) && aspec.init(ref.interp.st(st)) ==> ainit(ref.interp.st(st))
    // requires forall st, trans :: var ast := ref.interp.st(st); var atrans := ref.interp.trans(trans); var st' := cspec.next(st, trans); var ast' := aspec.next(ast, atrans); ref.invar(st) && cspec.invar(st, trans) && aspec.invar(ast, atrans) && ast' == ref.interp.st(st') ==> ainvar(ast, atrans)
    requires StrengtheningInit(ref, cspec, aspec, ainit)
    requires StrengtheningInvar(ref, cspec, aspec, ainvar)
    requires Inductive.Refines(ref, cspec, aspec)
    ensures Inductive.Refines(ref, cspec, aspec.(init := ainit, invar := ainvar))
  {
    reveal Inductive.Refines();

    var aspec' := aspec.(init := ainit, invar := ainvar);
    forall less
      ensures Order.WellFounded(less) ==> Order.WellFounded(ref.lessf(less))
    {
    }
    forall st
      ensures Inductive.RefinesInit(Inductive.SafeCore(ref), cspec, aspec', st)
    {
      reveal StrengtheningInit();
      assert Inductive.RefinesInit(Inductive.SafeCore(ref), cspec, aspec, st);
      if cspec.init(st) && ref.invar(st) && aspec.init(ref.interp.st(st)) {
        assert ainit(ref.interp.st(st));
      }
    }
    forall st, trans
      ensures Inductive.RefinesLocal(Inductive.SafeCore(ref), cspec, aspec', st, trans)
    {
      reveal StrengtheningInvar();
      var ast := ref.interp.st(st);
      var atrans := ref.interp.trans(trans);

      assert Inductive.RefinesLocal(Inductive.SafeCore(ref), cspec, aspec, st, trans);
      if ref.invar(st) && cspec.invar(st, trans) && aspec.invar(ast, atrans) {
        assert ainvar(ast, atrans);
      }
    }
    forall less, atask, st, st', trans, trans', mu, mu'
      ensures Inductive.RefinesTask(ref, cspec, aspec', less, atask, st, st', trans, trans', mu, mu')
    {
      assert Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu');
    }
  }
}

module SpecPair {
  import Copair
  import Order
  import Orders
  import Base = SimpleSpec
  import Abstraction = SimpleSpecAbstraction
  import Inductive = SimpleInductive
  import Trace

  function And0<LS, RS>(lprop: LS -> bool, rprop: RS -> bool) : ((LS, RS)) -> bool {
    (st: (LS, RS)) => lprop(st.0) && rprop(st.1)
  }

  function And<LS, LT, RS, RT>(lprop: (LS, LT) -> bool, rprop: (RS, RT) -> bool) : ((LS, RS), (LT, RT)) -> bool {
    (st: (LS, RS), trans: (LT, RT)) => lprop(st.0, trans.0) && rprop(st.1, trans.1)
  }

  function Next<LS, LT, RS, RT>(lnext: (LS, LT) -> LS, rnext: (RS, RT) -> RS) : ((LS, RS), (LT, RT)) -> (LS, RS) {
    (st: (LS, RS), trans: (LT, RT)) => (lnext(st.0, trans.0), rnext(st.1, trans.1))
  }

  function Fair<LS, LT, LF, RS, RT, RF>(lfair: (LF, LS, LT) -> bool, rfair: (RF, RS, RT) -> bool) : (Copair.T<LF, RF>, (LS, RS), (LT, RT)) -> bool {
    (task: Copair.T<LF, RF>, st: (LS, RS), trans: (LT, RT)) =>
      var ok := task.I0?;
      if ok then
        lfair(task.0, st.0, trans.0)
      else
        rfair(task.1, st.1, trans.1)
  }

  function Spec<LS, LT, LF, RS, RT, RF>(lspec: Base.T<LS, LT, LF>, rspec: Base.T<RS, RT, RF>) : Base.T<(LS, RS), (LT, RT), Copair.T<LF, RF>> {
    Base.T(
      init := And0(lspec.init, rspec.init),
      next := Next(lspec.next, rspec.next),
      invar := And(lspec.invar, rspec.invar),
      fair := Fair(lspec.fair, rspec.fair))
  }

  function InterpretFn<CL, CR, AL, AR>(lfn: CL -> AL, rfn: CR -> AR) : ((CL, CR)) -> (AL, AR) {
    (x: (CL, CR)) => (lfn(x.0), rfn(x.1))
  }

  function Interpret<CLS, CLT, CRS, CRT, ALS, ALT, ARS, ART>(
    linterp: Abstraction.T<CLS, CLT, ALS, ALT>,
    rinterp: Abstraction.T<CRS, CRT, ARS, ART>)
    : Abstraction.T<(CLS, CRS), (CLT, CRT), (ALS, ARS), (ALT, ART)>
  {
    Abstraction.T(
      st := InterpretFn(linterp.st, rinterp.st),
      trans := InterpretFn(linterp.trans, rinterp.trans))
  }

  function MeasureL<CLF, CRF, CC>(mu: Copair.T<CLF, CRF> -> CC) : CLF -> CC {
    (task: CLF) => mu(Copair.I0(task))
  }

  function MeasureR<CLF, CRF, CC>(mu: Copair.T<CLF, CRF> -> CC) : CRF -> CC {
    (task: CRF) => mu(Copair.I1(task))
  }

  function Measure<CLS, CLT, CLF, CRS, CRT, CRF, CC, ALF, ALC, ARF, ARC>(
    lmeasure: (Order.T<CC>, ALF, CLS, CLT, CLF -> CC) -> ALC,
    rmeasure: (Order.T<CC>, ARF, CRS, CRT, CRF -> CC) -> ARC)
    : (Order.T<CC>, Copair.T<ALF, ARF>, (CLS, CRS), (CLT, CRT), Copair.T<CLF, CRF> -> CC) -> Copair.T<ALC, ARC>
  {
    (less: Order.T<CC>, task: Copair.T<ALF, ARF>, st: (CLS, CRS), trans: (CLT, CRT), mu: Copair.T<CLF, CRF> -> CC) =>
      if task.I0? then
        Copair.I0(lmeasure(less, task.0, st.0, trans.0, MeasureL(mu)))
      else
        Copair.I1(rmeasure(less, task.1, st.1, trans.1, MeasureR(mu)))
  }

  function LessF<CC, ALC(!new), ARC(!new)>(llessf: Order.T<CC> -> Order.T<ALC>, rlessf: Order.T<CC> -> Order.T<ARC>) : Order.T<CC> -> Order.T<Copair.T<ALC, ARC>> {
    (less: Order.T<CC>) => Orders.Copair(llessf(less), rlessf(less))
  }

  function Refinement<CLS(!new), CLT(!new), CLF(!new), CRS(!new), CRT(!new), CRF(!new), CC(!new), ALS(!new), ALT(!new), ALF(!new), ALC(!new), ARS(!new), ART(!new), ARF(!new), ARC(!new)>(
    lref: Inductive.Refinement<CLS, CLT, CLF, CC, ALS, ALT, ALF, ALC>,
    rref: Inductive.Refinement<CRS, CRT, CRF, CC, ARS, ART, ARF, ARC>)
    : Inductive.Refinement<(CLS, CRS), (CLT, CRT), Copair.T<CLF, CRF>, CC, (ALS, ARS), (ALT, ART), Copair.T<ALF, ARF>, Copair.T<ALC, ARC>>
  {
    Inductive.Refinement(
      lessf := LessF(lref.lessf, rref.lessf),
      interp := Interpret<CLS, CLT, CRS, CRT, ALS, ALT, ARS, ART>(lref.interp, rref.interp),
      measure := Measure(lref.measure, rref.measure),
      invar := And0(lref.invar, rref.invar))
  }

  lemma Refines<CLS(!new), CLT(!new), CLF(!new), CRS(!new), CRT(!new), CRF(!new), CC(!new), ALS(!new), ALT(!new), ALF(!new), ALC(!new), ARS(!new), ART(!new), ARF(!new), ARC(!new)>(
    lref: Inductive.Refinement<CLS, CLT, CLF, CC, ALS, ALT, ALF, ALC>,
    rref: Inductive.Refinement<CRS, CRT, CRF, CC, ARS, ART, ARF, ARC>,
    lcspec: Base.T<CLS, CLT, CLF>, rcspec: Base.T<CRS, CRT, CRF>,
    laspec: Base.T<ALS, ALT, ALF>, raspec: Base.T<ARS, ART, ARF>)

    requires Inductive.Refines(lref, lcspec, laspec)
    requires Inductive.Refines(rref, rcspec, raspec)
    ensures Inductive.Refines(Refinement(lref, rref), Spec(lcspec, rcspec), Spec(laspec, raspec))
  {
    reveal Inductive.Refines();

    var ref := Refinement(lref, rref);
    var cspec := Spec(lcspec, rcspec);
    var aspec := Spec(laspec, raspec);

    forall st
      ensures Inductive.RefinesInit(Inductive.SafeCore(ref), cspec, aspec, st)
    {
      assert Inductive.RefinesInit(Inductive.SafeCore(lref), lcspec, laspec, st.0);
      assert Inductive.RefinesInit(Inductive.SafeCore(rref), rcspec, raspec, st.1);
    }

    forall st, trans
      ensures Inductive.RefinesLocal(Inductive.SafeCore(ref), cspec, aspec, st, trans)
    {
      assert Inductive.RefinesLocal(Inductive.SafeCore(lref), lcspec, laspec, st.0, trans.0);
      assert Inductive.RefinesLocal(Inductive.SafeCore(rref), rcspec, raspec, st.1, trans.1);
    }

    forall less, atask, st, st', trans, trans', mu, mu'
      ensures Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu')
    {
      if atask.I0? {
        assert Inductive.RefinesTask(lref, lcspec, laspec, less, atask.0, st.0, st'.0, trans.0, trans'.0, MeasureL(mu), MeasureL(mu'));
      } else {
        assert Inductive.RefinesTask(rref, rcspec, raspec, less, atask.1, st.1, st'.1, trans.1, trans'.1, MeasureR(mu), MeasureR(mu'));
      }        
    }
  }
}

module SpecMap {
  import Copair
  import Fn = Function
  import Base = SimpleSpec
  import Abstraction = SimpleSpecAbstraction
  import Inductive = SimpleInductive
  import Order
  import Orders
  import Trace

  ghost predicate AndCond0<K, S>(prop: S -> bool, st: imap<K, S>, k: K) {
    k in st ==> prop(st[k])
  }

  ghost predicate AndCond<K, S, T>(prop: (S, T) -> bool, st: imap<K, S>, trans: imap<K, T>, k: K) {
    k in st ==> (k in trans && prop(st[k], trans[k]))
  }

  lemma AndAt<K(!new), S, T, F>(kspec: K -> Base.T<S, T, F>, st: imap<K, S>, trans: imap<K, T>, k: K)
    requires And(kspec)(st, trans)
    ensures AndCond(kspec(k).invar, st, trans, k)
  {
  }

  ghost predicate KeyIn<K, S, T>(st: imap<K, S>, trans: imap<K, T>, k: K) {
    k in st && k in trans
  }

  ghost function NextK<K(!new), S, T>(next: (S, T) -> S, st: imap<K, S>, trans: imap<K, T>, k: K) : S
    requires KeyIn(st, trans, k)
  {
    next(st[k], trans[k])
  }

  ghost function And0<K(!new), S, T, F>(kspec: K -> Base.T<S, T, F>) : imap<K, S> -> bool {
    (st: imap<K, S>) => forall k :: AndCond0(kspec(k).init, st, k)
  }

  ghost function Next<K(!new), S, T, F>(kspec: K -> Base.T<S, T, F>) : (imap<K, S>, imap<K, T>) -> imap<K, S> {
    (st: imap<K, S>, trans: imap<K, T>) => imap k | KeyIn(st, trans, k) :: NextK(kspec(k).next, st, trans, k)
  }

  ghost function And<K(!new), S, T, F>(kspec: K -> Base.T<S, T, F>) : (imap<K, S>, imap<K, T>) -> bool {
    (st: imap<K, S>, trans: imap<K, T>) => forall k :: AndCond(kspec(k).invar, st, trans, k)
  }

  ghost function Fair<K, S, T, F>(kspec: K -> Base.T<S, T, F>) : ((K, F), imap<K, S>, imap<K, T>) -> bool {
    (task: (K, F), st: imap<K, S>, trans: imap<K, T>) => task.0 in st && task.0 in trans ==> kspec(task.0).fair(task.1, st[task.0], trans[task.0])
  }

  ghost function Spec<K(!new), S, T, F>(kspec: K -> Base.T<S, T, F>) : Base.T<imap<K, S>, imap<K, T>, (K, F)> {
    Base.T(
      init := And0(kspec),
      next := Next(kspec),
      invar := And(kspec),
      fair := Fair(kspec))
  }

  ghost function InterpretK<K(!new), CS, CT, AS, AT>(interp: (CS, CT) -> (AS, AT), st: imap<K, CS>, trans: imap<K, CT>, k: K) : (AS, AT)
    requires KeyIn(st, trans, k)
  {
    interp(st[k], trans[k])
  }

  ghost function {:opaque} InterpretState<K(!new), CS(!new,00), CT(!new,00), CF(!new), CC(!new), AS(!new), AT(!new), AF(!new), AC(!new)>(
    kref: K -> Inductive.Refinement<CS, CT, CF, CC, AS, AT, AF, AC>,
    xst: imap<K, CS>)
    : imap<K, AS>
  {
    imap k | k in xst :: kref(k).interp.st(xst[k])
  }

  ghost function {:opaque} InterpretTransition<K(!new), CS(!new,00), CT(!new,00), CF(!new), CC(!new), AS(!new), AT(!new), AF(!new), AC(!new)>(
    kref: K -> Inductive.Refinement<CS, CT, CF, CC, AS, AT, AF, AC>,
    xtrans: imap<K, CT>)
    : imap<K, AT>
  {
    imap k | k in xtrans :: kref(k).interp.trans(xtrans[k])
  }

  ghost function Interpret<K(!new), CS(!new,00), CT(!new,00), CF(!new), CC(!new), AS(!new), AT(!new), AF(!new), AC(!new)>(
    kref: K -> Inductive.Refinement<CS, CT, CF, CC, AS, AT, AF, AC>)
    : Abstraction.T<imap<K, CS>, imap<K, CT>, imap<K, AS>, imap<K, AT>>
  {
    Abstraction.T(
      // st := (xst: imap<K, CS>) => InterpretState(kref, xst),
      // trans := (xtrans: imap<K, CT>) => InterpretTransition(kref, xtrans))
      st := (xst: imap<K, CS>) => imap k | k in xst :: kref(k).interp.st(xst[k]),
      trans := (xtrans: imap<K, CT>) => imap k | k in xtrans :: kref(k).interp.trans(xtrans[k]))
  }

  lemma InterpretTransitionAt<K(!new), CS(!new,00), CT(!new,00), CF(!new), CC(!new), AS(!new), AT(!new), AF(!new), AC(!new)>(
    kref: K -> Inductive.Refinement<CS, CT, CF, CC, AS, AT, AF, AC>,
    xtrans: imap<K, CT>,
    k: K)

    requires k in xtrans
    ensures k in Interpret(kref).trans(xtrans) && (Interpret(kref).trans(xtrans)[k] == kref(k).interp.trans(xtrans[k]))
  {
  }

  ghost function Pick<X(00)>() : X {
    var x :| true;
    x
  }

  function MeasureXK<K, F, C>(k: K, mu: ((K, F)) -> C) : F -> C {
    (task: F) => mu((k, task))
  }

  ghost function MeasureHelper<K(!new), CS(!new,00), CT(!new,00), CF(!new), CC(!new), AS(!new), AT(!new), AF(!new), AC(!new)>(
    kref: K -> Inductive.Refinement<CS, CT, CF, CC, AS, AT, AF, AC>,
    less: Order.T<CC>,
    task: (K, AF),
    st: imap<K, CS>,
    trans: imap<K, CT>,
    mu: ((K, CF)) -> CC)
    : (K, AC)
  {
    var measure := kref(task.0).measure;
    (task.0, measure(less, task.1, if task.0 in st then st[task.0] else Pick(), if task.0 in trans then trans[task.0] else Pick(), MeasureXK(task.0, mu)))
  }

  ghost function Measure<K(!new), CS(!new,00), CT(!new,00), CF(!new), CC(!new), AS(!new), AT(!new), AF(!new), AC(!new)>(
    kref: K -> Inductive.Refinement<CS, CT, CF, CC, AS, AT, AF, AC>)
    : (Order.T<CC>, (K, AF), imap<K, CS>, imap<K, CT>, ((K, CF)) -> CC) -> (K, AC)
  {
    (less: Order.T<CC>, task: (K, AF), st: imap<K, CS>, trans: imap<K, CT>, mu: ((K, CF)) -> CC) =>
      MeasureHelper(kref, less, task, st, trans, mu)
  }

  ghost function LessMap<K(!new), CS(!new,00), CT(!new,00), CF(!new), CC(!new), AS(!new), AT(!new), AF(!new), AC(!new)>(
    ref: K -> Inductive.Refinement<CS, CT, CF, CC, AS, AT, AF, AC>)
    : K -> Order.T<CC> -> Order.T<AC>
  {
    k => ref(k).lessf
  }

  ghost function LessF<K(!new), CS(!new,00), CT(!new,00), CF(!new), CC(!new), AS(!new), AT(!new), AF(!new), AC(!new)>(
    ref: K -> Inductive.Refinement<CS, CT, CF, CC, AS, AT, AF, AC>)
    : Order.T<CC> -> Order.T<(K, AC)>
  {
    Orders.Scalar(LessMap(ref))
  }

  ghost function RefInvar<K(!new), CS(!new,00), CT(!new,00), CF(!new), CC(!new), AS(!new), AT(!new), AF(!new), AC(!new)>(
    kref: K -> Inductive.Refinement<CS, CT, CF, CC, AS, AT, AF, AC>)
    : imap<K, CS> -> bool
  {
    (st: imap<K, CS>) => forall k :: AndCond0(kref(k).invar, st, k)
  }

  ghost function Refinement<K(!new), CS(!new,00), CT(!new,00), CF(!new), CC(!new), AS(!new), AT(!new), AF(!new), AC(!new)>(
    kref: K -> Inductive.Refinement<CS, CT, CF, CC, AS, AT, AF, AC>)
    : Inductive.Refinement<imap<K, CS>, imap<K, CT>, (K, CF), CC, imap<K, AS>, imap<K, AT>, (K, AF), (K, AC)>
  {
    Inductive.Refinement(lessf := LessF(kref), interp := Interpret(kref), measure := Measure(kref), invar := RefInvar(kref))
  }

  lemma RefinesInit<K(!new), CS(!new,00), CT(!new,00), CF(!new), CC(!new), AS(!new), AT(!new), AF(!new), AC(!new)>(
    ref: K -> Inductive.Refinement<CS, CT, CF, CC, AS, AT, AF, AC>,
    cspec: K -> Base.T<CS, CT, CF>,
    aspec: K -> Base.T<AS, AT, AF>,
    st: imap<K, CS>)

    requires forall k :: Inductive.Refines(ref(k), cspec(k), aspec(k))
    ensures Inductive.RefinesInit(Inductive.SafeCore(Refinement<K, CS, CT, CF, CC, AS, AT, AF, AC>(ref)), Spec(cspec), Spec(aspec), st)
  {
    reveal Inductive.Refines();

    var kref := Refinement<K, CS, CT, CF, CC, AS, AT, AF, AC>(ref);
    var kcspec := Spec(cspec);
    var kaspec := Spec(aspec);

    var ast := kref.interp.st(st);

    if kcspec.init(st) {

      forall key | key in st
        ensures ref(key).invar(st[key])
        ensures aspec(key).init(ast[key])
      {
        assert AndCond0(cspec(key).init, st, key);
        assert Inductive.RefinesInit(Inductive.SafeCore(ref(key)), cspec(key), aspec(key), st[key]);
      }

      assert kref.invar(st);
      assert kaspec.init(ast);
    }
  }

  ghost function {:opaque} MapsEqKeys<K(!new), V>(mm: imap, mm': imap) : (res: bool) {
    forall key :: (key in mm <==> key in mm')
  }

  ghost function {:opaque} MapsEqVals<K(!new), V>(mm: imap, mm': imap) : (res: bool) {
    forall key :: ((key in mm && key in mm') ==> (mm[key] == mm'[key]))
  }

  ghost function MapsEq<K(!new), V>(mm: imap, mm': imap) : (res: bool)
    ensures res == (mm == mm')
  {
    reveal MapsEqKeys();
    reveal MapsEqVals();
    && MapsEqKeys(mm, mm')
    && MapsEqVals(mm, mm')
  }

  lemma RefinesLocal<K(!new), CS(!new,00), CT(!new,00), CF(!new), CC(!new), AS(!new), AT(!new), AF(!new), AC(!new)>(
    ref: K -> Inductive.Refinement<CS, CT, CF, CC, AS, AT, AF, AC>,
    cspec: K -> Base.T<CS, CT, CF>,
    aspec: K -> Base.T<AS, AT, AF>,
    st: imap<K, CS>,
    trans: imap<K, CT>)

    requires forall k :: Inductive.Refines(ref(k), cspec(k), aspec(k))
    ensures Inductive.RefinesLocal(Inductive.SafeCore(Refinement<K, CS, CT, CF, CC, AS, AT, AF, AC>(ref)), Spec(cspec), Spec(aspec), st, trans)
  {
    var kref := Refinement<K, CS, CT, CF, CC, AS, AT, AF, AC>(ref);
    var kcspec := Spec(cspec);
    var kaspec := Spec(aspec);

    var ast := kref.interp.st(st);
    var atrans := kref.interp.trans(trans);

    var st' := kcspec.next(st, trans);
    var ast' := kref.interp.st(st');

    assert MapsEqKeys(ast', kaspec.next(ast, atrans)) by {
      assert forall key :: key in ast' <==> key in kaspec.next(ast, atrans);
      reveal MapsEqKeys();
    }

    if kref.invar(st) && kcspec.invar(st, trans) {
      assert MapsEq(ast', kaspec.next(ast, atrans)) && kaspec.invar(ast, atrans) && kref.invar(st') by {
        forall key | key in st
          ensures KeyIn(st, trans, key)
          ensures aspec(key).invar(ast[key], atrans[key])
          ensures ref(key).invar(st'[key])
          ensures (ast'[key] == kaspec.next(ast, atrans)[key])
        {
          assert AndCond(cspec(key).invar, st, trans, key);
          assert AndCond0(ref(key).invar, st, key);
          var elem := (st[key], trans[key]);
          assert Inductive.RefinesLocal(Inductive.SafeCore(ref(key)), cspec(key), aspec(key), st[key], trans[key]) by {
            assert Inductive.Refines(ref(key), cspec(key), aspec(key));
            reveal Inductive.Refines();
          }
          assert AndCond0(ref(key).invar, st', key);
        }

        reveal MapsEqVals();
      }

      assert MapsEq(ast', kaspec.next(ast, atrans));
      assert ast' == kaspec.next(ast, atrans);
    }
  }

  lemma RefinesTask<K(!new), CS(!new,00), CT(!new,00), CF(!new), CC(!new), AS(!new), AT(!new), AF(!new), AC(!new)>(
    ref: K -> Inductive.Refinement<CS, CT, CF, CC, AS, AT, AF, AC>,
    cspec: K -> Base.T<CS, CT, CF>,
    aspec: K -> Base.T<AS, AT, AF>,
    less: Order.T<CC>,
    atask: (K, AF),
    st: imap<K, CS>, st': imap<K, CS>,
    trans: imap<K, CT>, trans': imap<K, CT>,
    mu: ((K, CF)) -> CC, mu': ((K, CF)) -> CC)

    requires forall k :: Inductive.Refines(ref(k), cspec(k), aspec(k))
    ensures Inductive.RefinesTask(Refinement<K, CS, CT, CF, CC, AS, AT, AF, AC>(ref), Spec(cspec), Spec(aspec), less, atask, st, st', trans, trans', mu, mu')
  {
    var kref := Refinement<K, CS, CT, CF, CC, AS, AT, AF, AC>(ref);
    var kcspec := Spec(cspec);
    var kaspec := Spec(aspec);

    var ast := kref.interp.st(st);
    var atrans := kref.interp.trans(trans);
    var amu := kref.measure(less, atask, st, trans, mu);
    var amu' := kref.measure(less, atask, st', trans', mu');

    if Inductive.LivenessAssumptions(kref, kcspec, less, st, st', trans, trans', mu, mu') {
      assert AndCond(cspec(atask.0).invar, st, trans, atask.0);
      assert AndCond(cspec(atask.0).invar, st', trans', atask.0);
      assert AndCond0(ref(atask.0).invar, st, atask.0);
      assert AndCond0(ref(atask.0).invar, st', atask.0);

      if atask.0 in st {
        assert atask.0 in trans;

        assert Inductive.LivenessAssumptions(ref(atask.0), cspec(atask.0), less, st[atask.0], st'[atask.0], trans[atask.0], trans'[atask.0], MeasureXK(atask.0, mu), MeasureXK(atask.0, mu'));
        assert Inductive.MeasuresFor(aspec(atask.0).fair, LessF(ref)(less), atask.1, ast[atask.0], atrans[atask.0], amu, amu') by {
          var kmu := ref(atask.0).measure(less, atask.1, st[atask.0], trans[atask.0], MeasureXK(atask.0, mu));
          var kmu' := ref(atask.0).measure(less, atask.1, st'[atask.0], trans'[atask.0], MeasureXK(atask.0, mu'));

          reveal Inductive.Refines();

          assert Inductive.RefinesTask(ref(atask.0), cspec(atask.0), aspec(atask.0), less, atask.1, st[atask.0], st'[atask.0], trans[atask.0], trans'[atask.0], MeasureXK(atask.0, mu), MeasureXK(atask.0, mu'));

          assert Inductive.MeasuresFor(aspec(atask.0).fair, ref(atask.0).lessf(less), atask.1, ast[atask.0], atrans[atask.0], kmu, kmu');
        }

        assert Inductive.MeasuresFor(kaspec.fair, LessF(ref)(less), atask, ast, atrans, amu, amu');
      }
    }
  }

  lemma Refines<K(!new), CS(!new,00), CT(!new,00), CF(!new), CC(!new), AS(!new), AT(!new), AF(!new), AC(!new)>(
    ref: K -> Inductive.Refinement<CS, CT, CF, CC, AS, AT, AF, AC>,
    cspec: K -> Base.T<CS, CT, CF>,
    aspec: K -> Base.T<AS, AT, AF>)

    requires forall k :: Inductive.Refines(ref(k), cspec(k), aspec(k))
    ensures Inductive.Refines(Refinement<K, CS, CT, CF, CC, AS, AT, AF, AC>(ref), Spec(cspec), Spec(aspec))
  {
    reveal Inductive.Refines();

    var kref := Refinement<K, CS, CT, CF, CC, AS, AT, AF, AC>(ref);
    var kcspec := Spec(cspec);
    var kaspec := Spec(aspec);

    forall st
      ensures Inductive.RefinesInit(Inductive.SafeCore(kref), kcspec, kaspec, st)
    {
      RefinesInit(ref, cspec, aspec, st);
    }

    forall st, trans
      ensures Inductive.RefinesLocal(Inductive.SafeCore(kref), kcspec, kaspec, st, trans)
    {
      RefinesLocal(ref, cspec, aspec, st, trans);
    }

    forall less, atask, st, st', trans, trans', mu, mu'
      ensures Inductive.RefinesTask(kref, kcspec, kaspec, less, atask, st, st', trans, trans', mu, mu')
    {
      RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu');
    }
  }
}

// module SpecPair {
//   import Copair
//   import Fn = Function
//   import Base = SimpleSpec
//   import Abstraction = SpecAbstraction
//   import Contextual = SpecContextual
//   import Trace

//   function And0<LS, RS>(lprop: LS -> bool, rprop: RS -> bool) : ((LS, RS)) -> bool {
//     (st: (LS, RS)) => lprop(st.0) && rprop(st.1)
//   }

//   function And<LS, LT, RS, RT>(lprop: (LS, LT) -> bool, rprop: (RS, RT) -> bool) : ((LS, RS), (LT, RT)) -> bool {
//     (st: (LS, RS), trans: (LT, RT)) => lprop(st.0, trans.0) && rprop(st.1, trans.1)
//   }

//   function Next<LS, LT, RS, RT>(lnext: (LS, LT) -> LS, rnext: (RS, RT) -> RS) : ((LS, RS), (LT, RT)) -> (LS, RS) {
//     (st: (LS, RS), trans: (LT, RT)) => (lnext(st.0, trans.0), rnext(st.1, trans.1))
//   }

//   function Fair<LS, LT, LF, RS, RT, RF>(lfair: (LF, LS, LT) -> bool, rfair: (RF, RS, RT) -> bool) : (Copair.T<LF, RF>, (LS, RS), (LT, RT)) -> bool {
//     (task: Copair.T<LF, RF>, st: (LS, RS), trans: (LT, RT)) => var ok := task.I0?; if ok then lfair(task.0, st.0, trans.0) else rfair(task.1, st.1, trans.1)
//   }

//   function Spec<LS, LT, LF, RS, RT, RF>(lspec: Base.T<LS, LT, LF>, rspec: Base.T<RS, RT, RF>) : Base.T<(LS, RS), (LT, RT), Copair.T<LF, RF>> {
//     Base.T(
//       init := And0(lspec.init, rspec.init),
//       next := Next(lspec.next, rspec.next),
//       invar := And(lspec.invar, rspec.invar),
//       fair := Fair(lspec.fair, rspec.fair))
//   }

//   function Interpret<CLS, CLT, CRS, CRT, ALS, ALT, ARS, ART>(
//     linterp: (CLS, CLT) -> (ALS, ALT),
//     rinterp: (CRS, CRT) -> (ARS, ART))
//     : ((CLS, CRS), (CLT, CRT)) -> ((ALS, ARS), (ALT, ART))
//   {
//     (st: (CLS, CRS), trans: (CLT, CRT)) =>
//       var (last, latrans) := linterp(st.0, trans.0);
//       var (rast, ratrans) := rinterp(st.1, trans.1);
//       ((last, rast), (latrans, ratrans))
//   }

//   function TraceElemL<LS, RS, LT, RT>(elem: ((LS, RS), (LT, RT))) : (LS, LT) {
//     (elem.0.0, elem.1.0)
//   }

//   function TraceL<LS, RS, LT, RT>(tr: Trace.T<((LS, RS), (LT, RT))>) : Trace.T<(LS, LT)> {
//     Trace.Map(TraceElemL, tr)
//   }

//   function MeasureElemL<LF, RF>(mu: Copair.T<LF, RF> -> nat) : LF -> nat {
//     (task: LF) => mu(Copair.I0(task))
//   }

//   function MeasureL<LF, RF>(mu: Trace.T<Copair.T<LF, RF> -> nat>) : Trace.T<LF -> nat> {
//     Trace.Map(MeasureElemL, mu)
//   }

//   function TraceElemR<LS, RS, LT, RT>(elem: ((LS, RS), (LT, RT))) : (RS, RT) {
//     (elem.0.1, elem.1.1)
//   }

//   function TraceR<LS, RS, LT, RT>(tr: Trace.T<((LS, RS), (LT, RT))>) : Trace.T<(RS, RT)> {
//     Trace.Map(TraceElemR, tr)
//   }

//   function MeasureElemR<LF, RF>(mu: Copair.T<LF, RF> -> nat) : RF -> nat {
//     (task: RF) => mu(Copair.I1(task))
//   }

//   function MeasureR<LF, RF>(mu: Trace.T<Copair.T<LF, RF> -> nat>) : Trace.T<RF -> nat> {
//     Trace.Map(MeasureElemR, mu)
//   }

//   function Measure<CLS, CLT, CLF, CRS, CRT, CRF, ALF, ARF>(
//     lmeasure: (ALF, Trace.T<(CLS, CLT)>, Trace.T<CLF -> nat>, nat) -> nat,
//     rmeasure: (ARF, Trace.T<(CRS, CRT)>, Trace.T<CRF -> nat>, nat) -> nat)
//     : (Copair.T<ALF, ARF>, Trace.T<((CLS, CRS), (CLT, CRT))>, Trace.T<Copair.T<CLF, CRF> -> nat>, nat) -> nat
//   {
//     (task: Copair.T<ALF, ARF>, tr: Trace.T<((CLS, CRS), (CLT, CRT))>, mu: Trace.T<Copair.T<CLF, CRF> -> nat>, k: nat) =>
//       if task.I0? then
//         lmeasure(task.0, TraceL(tr), MeasureL(mu), k)
//       else
//         rmeasure(task.1, TraceR(tr), MeasureR(mu), k)
//   }

//   function Refinement<CLS, CLT, CLF, CRS, CRT, CRF, ALS, ALT, ALF, ARS, ART, ARF>(
//     lref: Contextual.Refinement<CLS, CLT, CLF, ALS, ALT, ALF>,
//     rref: Contextual.Refinement<CRS, CRT, CRF, ARS, ART, ARF>)
//     : Contextual.Refinement<(CLS, CRS), (CLT, CRT), Copair.T<CLF, CRF>, (ALS, ARS), (ALT, ART), Copair.T<ALF, ARF>>
//   {
//     Contextual.Refinement(
//       interp := Interpret(lref.interp, rref.interp),
//       measure := Measure(lref.measure, rref.measure),
//       invar := And(lref.invar, rref.invar))
//   }

//   lemma Refines<CLS(!new), CLT(!new), CLF(!new), CRS(!new), CRT(!new), CRF(!new), ALS(!new), ALT(!new), ALF(!new), ARS(!new), ART(!new), ARF(!new)>(
//     lref: Contextual.Refinement<CLS, CLT, CLF, ALS, ALT, ALF>,
//     rref: Contextual.Refinement<CRS, CRT, CRF, ARS, ART, ARF>,
//     lcspec: Base.T<CLS, CLT, CLF>, rcspec: Base.T<CRS, CRT, CRF>,
//     laspec: Base.T<ALS, ALT, ALF>, raspec: Base.T<ARS, ART, ARF>)

//     requires Contextual.Refines(lref, Base.Embed(lcspec), Base.Embed(laspec))
//     requires Contextual.Refines(rref, Base.Embed(rcspec), Base.Embed(raspec))
//     ensures Contextual.Refines(Refinement(lref, rref), Base.Embed(Spec(lcspec, rcspec)), Base.Embed(Spec(laspec, raspec)))
//   {
//     reveal Contextual.Refines();

//     var ref := Refinement(lref, rref);
//     var cspec := Base.Embed(Spec(lcspec, rcspec));
//     var aspec := Base.Embed(Spec(laspec, raspec));

//     forall trace, k, st, trans
//       ensures Contextual.RefinesLocal(ref, cspec, aspec, trace, k, st, trans)
//     {
//       assert Contextual.RefinesLocal(lref, Base.Embed(lcspec), Base.Embed(laspec), TraceL(trace), k, st.0, trans.0);
//       assert Contextual.RefinesLocal(rref, Base.Embed(rcspec), Base.Embed(raspec), TraceR(trace), k, st.1, trans.1);
//     }

//     forall trace, k, st, st', trans, trans'
//       ensures Contextual.RefinesLocal2(ref, cspec, aspec, trace, k, st, st', trans, trans')
//     {
//       assert Contextual.RefinesLocal2(lref, Base.Embed(lcspec), Base.Embed(laspec), TraceL(trace), k, st.0, st'.0, trans.0, trans'.0);
//       assert Contextual.RefinesLocal2(rref, Base.Embed(rcspec), Base.Embed(raspec), TraceR(trace), k, st.1, st'.1, trans.1, trans'.1);
//     }

//     forall trace, cmu, k, atask, st, st', trans, trans', mu, mu'
//       ensures Contextual.RefinesTask(ref, cspec, aspec, trace, cmu, k, atask, st, st', trans, trans', mu, mu')
//     {
//       if atask.I0? {
//         assert Contextual.RefinesTask(lref, Base.Embed(lcspec), Base.Embed(laspec), TraceL(trace), MeasureL(cmu), k, atask.0, st.0, st'.0, trans.0, trans'.0, MeasureElemL(mu), MeasureElemL(mu'));
//       } else {
//         assert Contextual.RefinesTask(rref, Base.Embed(rcspec), Base.Embed(raspec), TraceR(trace), MeasureR(cmu), k, atask.1, st.1, st'.1, trans.1, trans'.1, MeasureElemR(mu), MeasureElemR(mu'));
//       }        
//     }
//   }
// }

// module SpecMap {
//   import Copair
//   import Fn = Function
//   import Base = SimpleSpec
//   import Abstraction = SpecAbstraction
//   import Contextual = SpecContextual
//   import Trace

//   ghost predicate AndCond0<K, S>(prop: S -> bool, st: imap<K, S>, k: K) {
//     k in st ==> prop(st[k])
//   }

//   ghost function And0<K(!new), S>(prop: S -> bool) : imap<K, S> -> bool {
//     (st: imap<K, S>) => forall k :: AndCond0(prop, st, k)
//   }

//   ghost predicate AndCond<K, S, T>(prop: (S, T) -> bool, st: imap<K, S>, trans: imap<K, T>, k: K) {
//     k in st ==> k in trans && prop(st[k], trans[k])
//   }

//   ghost function And<K(!new), S, T>(prop: (S, T) -> bool) : (imap<K, S>, imap<K, T>) -> bool {
//     (st: imap<K, S>, trans: imap<K, T>) => forall k :: AndCond(prop, st, trans, k)
//   }

//   ghost predicate KeyIn<K, S, T>(st: imap<K, S>, trans: imap<K, T>, k: K) {
//     k in st && k in trans
//   }

//   ghost function NextK<K(!new), S, T>(next: (S, T) -> S, st: imap<K, S>, trans: imap<K, T>, k: K) : S
//     requires KeyIn(st, trans, k)
//   {
//     next(st[k], trans[k])
//   }

//   ghost function Next<K(!new), S, T>(next: (S, T) -> S) : (imap<K, S>, imap<K, T>) -> imap<K, S> {
//     (st: imap<K, S>, trans: imap<K, T>) => imap k | KeyIn(st, trans, k) :: NextK(next, st, trans, k)
//   }

//   ghost function Fair<K, S, T, F>(fair: (F, S, T) -> bool) : ((K, F), imap<K, S>, imap<K, T>) -> bool {
//     (task: (K, F), st: imap<K, S>, trans: imap<K, T>) => task.0 in st && task.0 in trans ==> fair(task.1, st[task.0], trans[task.0])
//   }

//   ghost function Spec<K(!new), S, T, F>(spec: Base.T<S, T, F>) : Base.T<imap<K, S>, imap<K, T>, (K, F)> {
//     Base.T(
//       init := And0(spec.init),
//       next := Next(spec.next),
//       invar := And(spec.invar),
//       fair := Fair(spec.fair))
//   }

//   ghost function InterpretK<K(!new), CS, CT, AS, AT>(interp: (CS, CT) -> (AS, AT), st: imap<K, CS>, trans: imap<K, CT>, k: K) : (AS, AT)
//     requires KeyIn(st, trans, k)
//   {
//     interp(st[k], trans[k])
//   }

//   ghost function Interpret<K(!new), CS, CT, AS, AT>(interp: (CS, CT) -> (AS, AT)) : (imap<K, CS>, imap<K, CT>) -> (imap<K, AS>, imap<K, AT>)
//   {
//     (st: imap<K, CS>, trans: imap<K, CT>) =>
//       var ast := imap k | KeyIn(st, trans, k) :: InterpretK(interp, st, trans, k).0;
//       var atrans := imap k | KeyIn(st, trans, k) :: InterpretK(interp, st, trans, k).1;
//       (ast, atrans)
//   }

//   ghost function Pick<X(00)>() : X {
//     var x :| true;
//     x
//   }

//   ghost function TraceElemK<K, S(00), T(00)>(k: K) : ((imap<K, S>, imap<K, T>)) -> (S, T) {
//     (elem: (imap<K, S>, imap<K, T>)) => if k in elem.0 && k in elem.1 then (elem.0[k], elem.1[k]) else Pick()
//   }

//   ghost function TraceK<K, S(00), T(00)>(tr: Trace.T<(imap<K, S>, imap<K, T>)>, k: K) : Trace.T<(S, T)> {
//     Trace.Map(TraceElemK(k), tr)
//   }

//   function MeasureElemK<K, F>(k: K) : (((K, F)) -> nat) -> (F -> nat) {
//     (mu: ((K, F)) -> nat) => (task: F) => mu((k, task))
//   }

//   function MeasureK<K, F>(mu: Trace.T<((K, F)) -> nat>, k: K) : Trace.T<F -> nat> {
//     Trace.Map(MeasureElemK(k), mu)
//   }

//   ghost function MeasureHelper<K, CS(00), CT(00), CF, AF>(
//     measure: (AF, Trace.T<(CS, CT)>, Trace.T<CF -> nat>, nat) -> nat,
//     task: (K, AF), 
//     tr: Trace.T<(imap<K, CS>, imap<K, CT>)>,
//     mu: Trace.T<((K, CF)) -> nat>,
//     k: nat)
//     : nat
//   {
//     var elem0 := Trace.At(tr, 0);
//     measure(task.1, TraceK(tr, task.0), MeasureK(mu, task.0), k)
//   }

//   ghost function Measure<K, CS(00), CT(00), CF, AF>(
//     measure: (AF, Trace.T<(CS, CT)>, Trace.T<CF -> nat>, nat) -> nat)
//     : ((K, AF), Trace.T<(imap<K, CS>, imap<K, CT>)>, Trace.T<((K, CF)) -> nat>, nat) -> nat
//   {
//     (task: (K, AF), tr: Trace.T<(imap<K, CS>, imap<K, CT>)>, mu: Trace.T<((K, CF)) -> nat>, k: nat) =>
//       MeasureHelper(measure, task, tr, mu, k)
//   }

//   ghost function Refinement<K(!new), CS(00), CT(00), CF, AS, AT, AF>(
//     ref: Contextual.Refinement<CS, CT, CF, AS, AT, AF>)
//     : Contextual.Refinement<imap<K, CS>, imap<K, CT>, (K, CF), imap<K, AS>, imap<K, AT>, (K, AF)>
//   {
//     Contextual.Refinement(interp := Interpret(ref.interp), measure := Measure(ref.measure), invar := And(ref.invar))
//   }

//   lemma RefinesLocal<K(!new), CS(!new,00), CT(!new,00), CF(!new), AS(!new), AT(!new), AF(!new)>(
//     ref: Contextual.Refinement<CS, CT, CF, AS, AT, AF>,
//     cspec: Base.T<CS, CT, CF>,
//     aspec: Base.T<AS, AT, AF>,
//     trace: Trace.T<(imap<K, CS>, imap<K, CT>)>,
//     k: nat,
//     st: imap<K, CS>,
//     trans: imap<K, CT>)

//     requires Contextual.Refines(ref, Base.Embed(cspec), Base.Embed(aspec))
//     ensures Contextual.RefinesLocal(Refinement<K, CS, CT, CF, AS, AT, AF>(ref), Base.Embed(Spec(cspec)), Base.Embed(Spec(aspec)), trace, k, st, trans)
//   {
//     reveal Contextual.Refines();

//     var kref := Refinement<K, CS, CT, CF, AS, AT, AF>(ref);
//     var kcspec := Spec(cspec);
//     var kaspec := Spec(aspec);

//     var (ast, atrans) := kref.interp(st, trans);

//     if (Trace.At(trace, 0) == (st, trans)) && kcspec.init(st) && kcspec.invar(st, trans) {
//       forall key | key in st
//         ensures KeyIn(st, trans, key)
//         ensures ref.invar(st[key], trans[key])
//         ensures aspec.init(ast[key])
//       {
//         assert AndCond0(cspec.init, st, key);
//         assert AndCond(cspec.invar, st, trans, key);
//         assert Contextual.RefinesLocal(ref, Base.Embed(cspec), Base.Embed(aspec), TraceK(trace, key), k, st[key], trans[key]);
//       }

//       assert kref.invar(st, trans) && kaspec.init(ast);
//     }

//     if (Trace.At(trace, k) == (st, trans)) && kref.invar(st, trans) && kcspec.invar(st, trans) {
//       forall key | key in st
//         ensures KeyIn(st, trans, key)
//         ensures aspec.invar(ast[key], atrans[key])
//       {
//         assert AndCond(cspec.invar, st, trans, key);
//         assert AndCond(ref.invar, st, trans, key);
//         var elem := (st[key], trans[key]);
//         assert Contextual.RefinesLocal(ref, Base.Embed(cspec), Base.Embed(aspec), TraceK(trace, key), k, st[key], trans[key]);
//       }

//       assert kaspec.invar(ast, atrans);
//     }
//   }    

//   lemma RefinesLocal2<K(!new), CS(!new,00), CT(!new,00), CF(!new), AS(!new), AT(!new), AF(!new)>(
//     ref: Contextual.Refinement<CS, CT, CF, AS, AT, AF>,
//     cspec: Base.T<CS, CT, CF>,
//     aspec: Base.T<AS, AT, AF>,
//     trace: Trace.T<(imap<K, CS>, imap<K, CT>)>,
//     k: nat,
//     st: imap<K, CS>, st': imap<K, CS>,
//     trans: imap<K, CT>, trans': imap<K, CT>)

//     requires Contextual.Refines(ref, Base.Embed(cspec), Base.Embed(aspec))
//     ensures Contextual.RefinesLocal2(Refinement<K, CS, CT, CF, AS, AT, AF>(ref), Base.Embed(Spec(cspec)), Base.Embed(Spec(aspec)), trace, k, st, st', trans, trans')
//   {
//     var kref := Refinement<K, CS, CT, CF, AS, AT, AF>(ref);
//     var kcspec := Base.Embed(Spec(cspec));
//     var kaspec := Base.Embed(Spec(aspec));

//     var (ast, atrans) := kref.interp(st, trans);
//     var (ast', atrans') := kref.interp(st', trans');

//     var cond := 
//       && (Trace.At(trace, k) == (st, trans))
//       && (Trace.At(trace, k+1) == (st', trans'))
//       && (st' == kcspec.next(st, trans))
//       && kref.invar(st, trans)
//       && kcspec.invar(st, trans)
//       && kcspec.invar(st', trans');

//     if cond {
//       forall key
//         ensures (key in kaspec.next(ast, atrans)) == (key in ast')
//         ensures key in ast' ==> (ast'[key] == kaspec.next(ast, atrans)[key])
//         ensures AndCond(ref.invar, st', trans', key)
//       {
//         assert AndCond(cspec.invar, st, trans, key);
//         assert AndCond(cspec.invar, st', trans', key);
//         assert AndCond(ref.invar, st, trans, key);
        
//         if key in st {
//           assert key in trans;

//           var tracek := TraceK(trace, key);

//           assert Contextual.RefinesLocal2(ref, Base.Embed(cspec), Base.Embed(aspec), tracek, k, st[key], st'[key], trans[key], trans'[key]) by {
//             reveal Contextual.Refines();
//           }
//         }

//         assert AndCond(ref.invar, st', trans', key);
//       }

//       assert ast' == kaspec.next(ast, atrans);
//     }
//   }

//   lemma RefinesTask<K(!new), CS(!new,00), CT(!new,00), CF(!new), AS(!new), AT(!new), AF(!new)>(
//     ref: Contextual.Refinement<CS, CT, CF, AS, AT, AF>,
//     cspec: Base.T<CS, CT, CF>,
//     aspec: Base.T<AS, AT, AF>,
//     trace: Trace.T<(imap<K, CS>, imap<K, CT>)>,
//     cmu: Trace.T<((K, CF)) -> nat>,
//     k: nat,
//     atask: (K, AF),
//     st: imap<K, CS>, st': imap<K, CS>,
//     trans: imap<K, CT>, trans': imap<K, CT>,
//     mu: ((K, CF)) -> nat, mu': ((K, CF)) -> nat)

//     requires Contextual.Refines(ref, Base.Embed(cspec), Base.Embed(aspec))
//     ensures Contextual.RefinesTask(Refinement<K, CS, CT, CF, AS, AT, AF>(ref), Base.Embed(Spec(cspec)), Base.Embed(Spec(aspec)), trace, cmu, k, atask, st, st', trans, trans', mu, mu')
//   {
//     var kref := Refinement<K, CS, CT, CF, AS, AT, AF>(ref);
//     var kcspec := Base.Embed(Spec(cspec));
//     var kaspec := Base.Embed(Spec(aspec));

//     var (ast, atrans) := kref.interp(st, trans);
//     var amu := kref.measure(atask, trace, cmu, k);
//     var amu' := kref.measure(atask, trace, cmu, k+1);

//     if Contextual.LivenessAssumptions(kref, kcspec, trace, cmu, k, st, st', trans, trans', mu, mu') {
//       assert AndCond(cspec.invar, st, trans, atask.0);
//       assert AndCond(cspec.invar, st', trans', atask.0);
//       assert AndCond(ref.invar, st, trans, atask.0);
//       assert AndCond(ref.invar, st', trans', atask.0);

//       if atask.0 in st {

//         assert atask.0 in trans;

//         var tracek := TraceK(trace, atask.0);
//         var cmuk := MeasureK(cmu, atask.0);

//         assert Contextual.LivenessAssumptions(ref, Base.Embed(cspec), tracek, cmuk, k, st[atask.0], st'[atask.0], trans[atask.0], trans'[atask.0], MeasureElemK(atask.0)(mu), MeasureElemK(atask.0)(mu'));
//         assert Contextual.MeasuresFor(aspec.fair, atask.1, ast[atask.0], atrans[atask.0], amu, amu') by {
//           var kmu := ref.measure(atask.1, tracek, cmuk, k);
//           var kmu' := ref.measure(atask.1, tracek, cmuk, k+1);

//           reveal Contextual.Refines();

//           assert Contextual.RefinesTask(ref, Base.Embed(cspec), Base.Embed(aspec), tracek, cmuk, k, atask.1, st[atask.0], st'[atask.0], trans[atask.0], trans'[atask.0], MeasureElemK(atask.0)(mu), MeasureElemK(atask.0)(mu'));

//           assert Contextual.MeasuresFor(aspec.fair, atask.1, ast[atask.0], atrans[atask.0], kmu, kmu');
//         }

//         assert Contextual.MeasuresFor(kaspec.fair, atask, ast, atrans, amu, amu');
//       }
//     }
//   }

//   lemma Refines<K(!new), CS(!new,00), CT(!new,00), CF(!new), AS(!new), AT(!new), AF(!new)>(
//     ref: Contextual.Refinement<CS, CT, CF, AS, AT, AF>,
//     cspec: Base.T<CS, CT, CF>,
//     aspec: Base.T<AS, AT, AF>)

//     requires Contextual.Refines(ref, Base.Embed(cspec), Base.Embed(aspec))
//     ensures Contextual.Refines(Refinement<K, CS, CT, CF, AS, AT, AF>(ref), Base.Embed(Spec(cspec)), Base.Embed(Spec(aspec)))
//   {
//     reveal Contextual.Refines();

//     var kref := Refinement<K, CS, CT, CF, AS, AT, AF>(ref);
//     var kcspec := Base.Embed(Spec(cspec));
//     var kaspec := Base.Embed(Spec(aspec));

//     forall trace, k, st, trans
//       ensures Contextual.RefinesLocal(kref, kcspec, kaspec, trace, k, st, trans)
//     {
//       RefinesLocal(ref, cspec, aspec, trace, k, st, trans);
//     }

//     forall trace, k:nat, st, st', trans, trans'
//       ensures Contextual.RefinesLocal2(kref, kcspec, kaspec, trace, k, st, st', trans, trans')
//     {
//       RefinesLocal2(ref, cspec, aspec, trace, k, st, st', trans, trans');
//     }

//     forall trace, cmu, k, atask, st, st', trans, trans', mu, mu'
//       ensures Contextual.RefinesTask(kref, kcspec, kaspec, trace, cmu, k, atask, st, st', trans, trans', mu, mu')
//     {
//       RefinesTask(ref, cspec, aspec, trace, cmu, k, atask, st, st', trans, trans', mu, mu');
//     }
//   }
// }
