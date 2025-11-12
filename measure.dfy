include "std.dfy"
include "temporal.dfy"

module Order {
  import Function
  import Trace
  // import Set

  type T<!Carrier> = Function.Property2<Carrier>

  // ghost function Measure<Carrier>(tr: Trace.T, fn: Carrier -> nat) : Trace.T<nat> {
  //   Trace.Map(tr, fn)
  // }

  ghost predicate TraceLess(less: T, tr: Trace.T, k: nat) {
    less(Trace.At(tr, k+1), Trace.At(tr, k))
  }

  ghost predicate {:opaque} WellFoundedTraceMeasure<Carrier(!new)>(less: T, tr: Trace.T, fn: Trace.T -> Trace.T<nat>) {
    forall k: nat | TraceLess(less, tr, k) :: TraceLess(NatLess, fn(tr), k)
  }

  ghost predicate WellFoundedTrace<Carrier(!new)>(less: T, tr: Trace.T) {
    exists fn :: WellFoundedTraceMeasure(less, tr, fn)
  }

  ghost predicate {:opaque} WellFounded<Carrier(!new)>(less: T) {
    forall tr :: WellFoundedTrace(less, tr)
  }

  predicate NatLess(n: nat, m: nat) {
    n < m
  }

  lemma NatWellFounded()
    ensures WellFounded(NatLess)
  {
    reveal WellFounded();
    reveal WellFoundedTraceMeasure();
    forall tr: Trace.T<nat>
      ensures WellFoundedTrace(NatLess, tr)
    {
      var fn := Function.Identity;
      assert WellFoundedTraceMeasure(NatLess, tr, fn);
    }
  }

  // function LessThan<Carrier>(less: T<Carrier>, x: Carrier) : Function.Property<Carrier> {
  //   (y: Carrier) => less(y, x)
  // }

  // ghost function SubsetLess<Carrier, Elem>(less: T<Carrier>, fn: Elem -> Carrier, elems: set<Elem>, elem: Elem) : set<Elem> {
  //   var filter := Function.Compose(fn, LessThan(less, fn(elem)));
  //   Set.Filter(filter, elems)
  // }

  // ghost predicate Minimal<Carrier, Elem>(less: T<Carrier>, fn: Elem -> Carrier, elems: set<Elem>, min: Elem) {
  //   forall elem | elem in elems :: (fn(min) == fn(elem)) || less(fn(min), fn(elem))
  // }

  // // note: ill-defined result if less is not a valid total order
  // ghost function {:opaque} ArgMin<Carrier, Elem>(less: T<Carrier>, fn: Elem -> Carrier, elems: set<Elem>) : (min: Elem)
  //   requires |elems| > 0
  //   ensures Minimal(less, fn, elems, min)
  // {
  //   var cand := Set.Pick(elems);
  //   var ok := Minimal(less, fn, elems, cand);
  //   if ok then
  //     cand
  //   else
  //     ArgMin(less, fn, elems - {cand})
  // }
}

module Orders {
  import CPair = Copair
  import Order
  import Trace
  import Function

  function Nat() : (less: Order.T<nat>)
    ensures Order.WellFounded(less)
  {
    Order.NatWellFounded();
    Order.NatLess
  }

  function NatNatLess() : (less: Order.T<(nat, nat)>) {
    (x:(nat, nat), y:(nat, nat)) => (x.0 < y.0) || (x.0 == y.0 && x.1 < y.1)
  }

  function NatNatLessSearch(tr: Trace.T<(nat, nat)>, k: nat) : nat
    decreases Trace.At(tr, k).0, Trace.At(tr, k).1
  {
    if !NatNatLess()(Trace.At(tr, k+1), Trace.At(tr, k)) then
      0
    else
      1 + NatNatLessSearch(tr, k+1)
  }

  lemma NatNatLessFact()
    ensures Order.WellFounded(NatNatLess())
  {
    reveal Order.WellFounded();
    reveal Order.WellFoundedTraceMeasure();
    forall tr
      ensures Order.WellFoundedTrace(NatNatLess(), tr)
    {
      var fn := (tr:Trace.T<(nat, nat)>) => Trace.T(states := (k:nat) => NatNatLessSearch(tr, k), offset := 0);
      assert Order.WellFoundedTraceMeasure(NatNatLess(), tr, fn);
    }
  }

  function NatNat() : (less: Order.T<(nat, nat)>)
    ensures Order.WellFounded(less)
  {
    NatNatLessFact();
    NatNatLess()
  }

  function NatThenLess<Carrier>(less: Order.T<Carrier>) : Order.T<(nat, Carrier)> {
    (x:(nat, Carrier), y:(nat, Carrier)) => (x.0 < y.0) || (x.0 == y.0 && less(x.1, y.1))
  }

  lemma NatThenLessFact<Carrier(!new)>(less: Order.T<Carrier>)
    requires Order.WellFounded(less)
    ensures Order.WellFounded(NatThenLess(less))
  {
    forall tr
      ensures Order.WellFoundedTrace(NatThenLess(less), tr)
    {
      var proj0 := (x:(nat, Carrier)) => x.0;
      var proj1 := (x:(nat, Carrier)) => x.1;

      assert exists fn' :: Order.WellFoundedTraceMeasure(less, Trace.Map(proj1, tr), fn') by {
        reveal Order.WellFounded();
        assert Order.WellFoundedTrace(less, Trace.Map(proj1, tr));
      }

      var fn' :| Order.WellFoundedTraceMeasure(less, Trace.Map(proj1, tr), fn');
      var fn1 := (tr0: Trace.T<(nat, Carrier)>) => Trace.Zip(Trace.Map(proj0, tr0), fn'(Trace.Map(proj1, tr0)));
      var tr' := fn1(tr);

      assert exists fn2 :: Order.WellFoundedTraceMeasure(NatNat(), tr', fn2) by {
        reveal Order.WellFounded();
        assert Order.WellFoundedTrace(NatNat(), tr');
      }
      var fn2 :| Order.WellFoundedTraceMeasure(NatNat(), tr', fn2);

      var fn := Function.Compose(fn1, fn2);

      forall k:nat | Order.TraceLess(NatThenLess(less), tr, k)
        ensures Order.TraceLess(Order.NatLess, fn(tr), k)
      {
        assert Order.TraceLess(less, Trace.Map(proj1, tr), k) ==> Order.TraceLess(Order.NatLess, fn'(Trace.Map(proj1, tr)), k) by {
          reveal Order.WellFoundedTraceMeasure();
        }
        assert Order.TraceLess(NatNatLess(), tr', k) ==> Order.TraceLess(Order.NatLess, fn2(tr'), k) by {
          reveal Order.WellFoundedTraceMeasure();
        }
      }
      assert Order.WellFoundedTraceMeasure(NatThenLess(less), tr, fn) by {
        reveal Order.WellFoundedTraceMeasure();
      }
   }
   reveal Order.WellFounded();
  }

  function NatThen<Carrier(!new)>(less: Order.T<Carrier>) : (less': Order.T<(nat, Carrier)>)
    ensures Order.WellFounded(less) ==> Order.WellFounded(less')
  {
    assert Order.WellFounded(less) ==> Order.WellFounded(NatThenLess(less)) by {
      if Order.WellFounded(less) {
        NatThenLessFact(less);
      }
    }
    NatThenLess(less)
  }

  function NatThenNatThen<Carrier(!new)>(less: Order.T<Carrier>) : (less': Order.T<(nat, (nat, Carrier))>)
    ensures Order.WellFounded(less) ==> Order.WellFounded(less')
  {
    NatThen(NatThen(less))
  }

  function NatThenNatThenNatThen<Carrier(!new)>(less: Order.T<Carrier>) : (less': Order.T<(nat, (nat, (nat, Carrier)))>)
    ensures Order.WellFounded(less) ==> Order.WellFounded(less')
  {
    NatThen(NatThen(NatThen(less)))
  }

  function NatThenNatThenNatThenNatThen<Carrier(!new)>(less: Order.T<Carrier>) : (less': Order.T<(nat, (nat, (nat, (nat, Carrier))))>)
    ensures Order.WellFounded(less) ==> Order.WellFounded(less')
  {
    NatThen(NatThen(NatThen(NatThen(less))))
  }

  lemma BijectionHelper<Carrier(!new), Carrier'(!new)>(less: Order.T<Carrier>, less': Order.T<Carrier'>, fn: Carrier -> Carrier', fn': Carrier' -> Carrier)
    requires Function.Inverse(fn, fn')
    requires Function.MapsRelation(fn', less', less)
    requires Order.WellFounded(less)
    ensures Order.WellFounded(less')
  {
    reveal Order.WellFounded();
    forall tr'
      ensures Order.WellFoundedTrace(less', tr')
    {
      var tr := Trace.Map(fn', tr');
      assert Order.WellFoundedTrace(less, tr);
      var trfn :| Order.WellFoundedTraceMeasure(less, tr, trfn);

      var trfn' := Function.Compose(Trace.Functor(fn'), trfn);

      forall k:nat | Order.TraceLess(less', tr', k)
        ensures Order.TraceLess(Order.NatLess, trfn'(tr'), k)
      {
        assert Order.TraceLess(less, tr, k) ==> Order.TraceLess(Order.NatLess, trfn(tr), k) by {
          reveal Order.WellFoundedTraceMeasure();
        }

        assert Trace.At(tr, k) == fn'(Trace.At(tr', k));
        assert Trace.At(tr, k+1) == fn'(Trace.At(tr', k+1));
        assert Order.TraceLess(less, tr, k) by {
          assert less(Trace.At(tr, k+1), Trace.At(tr, k)) == Function.Arity1(less)((Trace.At(tr, k+1), Trace.At(tr, k)));
          assert less'(Trace.At(tr', k+1), Trace.At(tr', k)) == Function.Arity1(less')((Trace.At(tr', k+1), Trace.At(tr', k)));
          reveal Function.Equiv();
        }
      }

      reveal Order.WellFoundedTraceMeasure();
      assert Order.WellFoundedTraceMeasure(less', tr', trfn');
    }
  }

  lemma Bijection<Carrier(!new), Carrier'(!new)>(less: Order.T<Carrier>, less': Order.T<Carrier'>, fn: Carrier -> Carrier', fn': Carrier' -> Carrier)
    requires Function.Inverse(fn, fn')
    requires Function.MapsRelation(fn, less, less')
    ensures Order.WellFounded(less) == Order.WellFounded(less')
  {
    if Order.WellFounded(less) {
      Function.InversePreservesRelation(fn, fn', less, less');
      BijectionHelper(less, less', fn, fn');
    }
    if Order.WellFounded(less') {
      BijectionHelper(less', less, fn', fn);
    }
  }

  function NatNatThenToNatThenNatThen<Carrier>(x:(nat, nat, Carrier)) : (nat, (nat, Carrier)) {
    (x.0, (x.1, x.2))
  }

  function NatThenNatThenToNatNatThen<Carrier>(x:(nat, (nat, Carrier))) : (nat, nat, Carrier) {
    (x.0, x.1.0, x.1.1)
  }

  function NatNatThen<Carrier(!new)>(less: Order.T<Carrier>) : (less': Order.T<(nat, nat, Carrier)>)
    ensures Order.WellFounded(less) ==> Order.WellFounded(less')
  {
    var res := Function.Arity12(Function.Cofunctor(Function.Pair(NatNatThenToNatThenNatThen))(Function.Arity1(NatThenNatThen(less))));
    reveal Function.InverseL();
    reveal Function.Equiv();
    Bijection(NatThen(NatThen(less)), res, NatThenNatThenToNatNatThen, NatNatThenToNatThenNatThen);
    res
  }

  function NatNatNatThenToNatThenNatThenNatThen<Carrier>(x:(nat, nat, nat, Carrier)) : (nat, (nat, (nat, Carrier))) {
    (x.0, (x.1, (x.2, x.3)))
  }

  function NatThenNatThenNatThenToNatNatNatThen<Carrier>(x:(nat, (nat, (nat, Carrier)))) : (nat, nat, nat, Carrier) {
    (x.0, x.1.0, x.1.1.0, x.1.1.1)
  }

  function NatNatNatThen<Carrier(!new)>(less: Order.T<Carrier>) : (less': Order.T<(nat, nat, nat, Carrier)>)
    ensures Order.WellFounded(less) ==> Order.WellFounded(less')
  {
    var res := Function.Arity12(Function.Cofunctor(Function.Pair(NatNatNatThenToNatThenNatThenNatThen))(Function.Arity1(NatThenNatThenNatThen(less))));
    reveal Function.InverseL();
    reveal Function.Equiv();
    Bijection(NatThen(NatThen(NatThen(less))), res, NatThenNatThenNatThenToNatNatNatThen, NatNatNatThenToNatThenNatThenNatThen);
    res
  }

  function NatNatNatNatThenToNatThenNatThenNatThenNatThen<Carrier>(x:(nat, nat, nat, nat, Carrier)) : (nat, (nat, (nat, (nat, Carrier)))) {
    (x.0, (x.1, (x.2, (x.3, x.4))))
  }

  function NatThenNatThenNatThenNatThenToNatNatNatNatThen<Carrier>(x:(nat, (nat, (nat, (nat, Carrier))))) : (nat, nat, nat, nat, Carrier) {
    (x.0, x.1.0, x.1.1.0, x.1.1.1.0, x.1.1.1.1)
  }

  function NatNatNatNatThen<Carrier(!new)>(less: Order.T<Carrier>) : (less': Order.T<(nat, nat, nat, nat, Carrier)>)
    ensures Order.WellFounded(less) ==> Order.WellFounded(less')
  {
    var res := Function.Arity12(Function.Cofunctor(Function.Pair(NatNatNatNatThenToNatThenNatThenNatThenNatThen))(Function.Arity1(NatThenNatThenNatThenNatThen(less))));
    reveal Function.InverseL();
    reveal Function.Equiv();
    Bijection(NatThen(NatThen(NatThen(NatThen(less)))), res, NatThenNatThenNatThenNatThenToNatNatNatNatThen, NatNatNatNatThenToNatThenNatThenNatThenNatThen);
    res
  }

  function CopairLess<Carrier0, Carrier1>(less0: Order.T<Carrier0>, less1: Order.T<Carrier1>) : Order.T<CPair.T> {
    (x:CPair.T, y:CPair.T) => (x.I0? && y.I0? && less0(x.0, y.0)) || (x.I1? && y.I1? && less1(x.1, y.1))
  }

  lemma CopairLessFact<Carrier0(!new), Carrier1(!new)>(less0: Order.T<Carrier0>, less1: Order.T<Carrier1>)
    requires Order.WellFounded(less0)
    requires Order.WellFounded(less1)
    ensures Order.WellFounded(CopairLess(less0, less1))
  {
    forall tr
      ensures Order.WellFoundedTrace(CopairLess(less0, less1), tr)
    {
      var less := CopairLess(less0, less1);

      var all0 := forall k: nat :: Trace.At(tr, k).I0?;
      var all1 := forall k: nat :: Trace.At(tr, k).I1?;
      if all0 {
        var df0 := Trace.At(tr, 0).0;
        var proj0 := (x: CPair.T<Carrier0, Carrier1>) => if x.I0? then x.0 else df0;
        var tr0 := Trace.Map(proj0, tr);
        assert exists fn0 :: Order.WellFoundedTraceMeasure(less0, tr0, fn0) by {
          reveal Order.WellFounded();
          assert Order.WellFoundedTrace(less0, tr0);
        }
        var fn0 :| Order.WellFoundedTraceMeasure(less0, tr0, fn0);

        var fn := (trx: Trace.T<CPair.T<Carrier0, Carrier1>>) => fn0(Trace.Map(proj0, trx));
        forall k:nat | Order.TraceLess(less, tr, k)
          ensures Order.TraceLess(Order.NatLess, fn(tr), k)
        {
          assert Order.TraceLess(less0, tr0, k);
          reveal Order.WellFoundedTraceMeasure();
        }
        assert Order.WellFoundedTraceMeasure(less, tr, fn) by { reveal Order.WellFoundedTraceMeasure(); }
        assert Order.WellFoundedTrace(less, tr);
      } else if all1 {
        var df1 := Trace.At(tr, 0).1;
        var proj1 := (x: CPair.T<Carrier0, Carrier1>) => if x.I1? then x.1 else df1;
        var tr1 := Trace.Map(proj1, tr);
        assert exists fn1 :: Order.WellFoundedTraceMeasure(less1, tr1, fn1) by {
          reveal Order.WellFounded();
          assert Order.WellFoundedTrace(less1, tr1);
        }
        var fn1 :| Order.WellFoundedTraceMeasure(less1, tr1, fn1);

        var fn := (trx: Trace.T<CPair.T<Carrier0, Carrier1>>) => fn1(Trace.Map(proj1, trx));
        forall k:nat | Order.TraceLess(less, tr, k)
          ensures Order.TraceLess(Order.NatLess, fn(tr), k)
        {
          assert Order.TraceLess(less1, tr1, k);
          reveal Order.WellFoundedTraceMeasure();
        }
        assert Order.WellFoundedTraceMeasure(less, tr, fn) by { reveal Order.WellFoundedTraceMeasure(); }
        assert Order.WellFoundedTrace(less, tr);
      } else {
        var k0 :| Trace.At(tr, k0).I0?;
        var k1 :| Trace.At(tr, k1).I1?;

        var df0 := Trace.At(tr, k0).0;
        var proj0 := (x: CPair.T<Carrier0, Carrier1>) => if x.I0? then x.0 else df0;
        var tr0 := Trace.Map(proj0, tr);
        assert exists fn0 :: Order.WellFoundedTraceMeasure(less0, tr0, fn0) by {
          reveal Order.WellFounded();
          assert Order.WellFoundedTrace(less0, tr0);
        }
        var fn0 :| Order.WellFoundedTraceMeasure(less0, tr0, fn0);
        var trc0: Trace.T<nat> := fn0(tr0);

        var df1 := Trace.At(tr, k1).1;
        var proj1 := (x: CPair.T<Carrier0, Carrier1>) => if x.I1? then x.1 else df1;
        var tr1 := Trace.Map(proj1, tr);
        assert exists fn1 :: Order.WellFoundedTraceMeasure(less1, tr1, fn1) by {
          reveal Order.WellFounded();
          assert Order.WellFoundedTrace(less1, tr1);
        }
        var fn1 :| Order.WellFoundedTraceMeasure(less1, tr1, fn1);
        var trc1: Trace.T<nat> := fn1(tr1);

        var fn := (trx: Trace.T<CPair.T<Carrier0, Carrier1>>) => Trace.T(
          states := (k: nat) => if Trace.At(trx, k).I0? then Trace.At(trc0, k) else Trace.At(trc1, k),
          offset := 0);
        forall k:nat | Order.TraceLess(less, tr, k)
          ensures Order.TraceLess(Order.NatLess, fn(tr), k)
        {
          if Trace.At(tr, k).I0? && Trace.At(tr, k+1).I0? {
            assert Order.TraceLess(less0, tr0, k);
          }
          if Trace.At(tr, k).I1? && Trace.At(tr, k+1).I1? {
            assert Order.TraceLess(less1, tr1, k);
          }
          reveal Order.WellFoundedTraceMeasure();
        }
        assert Order.WellFoundedTraceMeasure(less, tr, fn) by { reveal Order.WellFoundedTraceMeasure(); }
        assert Order.WellFoundedTrace(less, tr);
      }
    }
    reveal Order.WellFounded();
  }

  function Copair<Carrier0(!new), Carrier1(!new)>(less0: Order.T<Carrier0>, less1: Order.T<Carrier1>) : (less: Order.T<CPair.T>)
    ensures Order.WellFounded(less0) && Order.WellFounded(less1) ==> Order.WellFounded(less)
  {
    var less' := CopairLess(less0, less1);
    assert Order.WellFounded(less0) && Order.WellFounded(less1) ==> Order.WellFounded(less') by {
      if Order.WellFounded(less0) && Order.WellFounded(less1) {
        CopairLessFact(less0, less1);
      }
    }
    less'
  }

  function ScalarLessFor<K(==), CC, AC>(klessf: K -> Order.T<CC> -> Order.T<AC>, less: Order.T<CC>) : Order.T<(K, AC)> {
    (x1: (K, AC), x2: (K, AC)) =>
      && (x1.0 == x2.0)
      && klessf(x1.0)(less)(x1.1, x2.1)
  }

  function ScalarLess<K(==), CC, AC>(klessf: K -> Order.T<CC> -> Order.T<AC>) : Order.T<CC> -> Order.T<(K, AC)> {
    (less: Order.T<CC>) => ScalarLessFor(klessf, less)
  }

  function Proj1<K, C>(x: (K, C)) : C {
    x.1
  }

  ghost function PickWellFoundedAt<Carrier(!new)>(less: Order.T, tr: Trace.T) : Trace.T -> Trace.T<nat> {
    if Order.WellFounded(less) then
      reveal Order.WellFounded();
      assert Order.WellFoundedTrace(less, tr);
      var fn: Trace.T -> Trace.T<nat> :| Order.WellFoundedTraceMeasure(less, tr, fn);
      fn
    else
      (tr: Trace.T) => Trace.T(states := (k: nat) => 0, offset := 0)
  }

  ghost function ConstructScalarTraceMeasureFnAt<K(!new), CC(!new), AC(!new)>(klessf: K -> Order.T<CC> -> Order.T<AC>, less: Order.T<CC>, tr: Trace.T<(K, AC)>, i: nat) : nat {
    var x := Trace.At(tr, i);
    var k := x.0;
    var ac := x.1;
    var aless := klessf(k)(less);
    if Order.WellFounded(aless) then
      reveal Order.WellFounded();
      var ktr := Trace.Map(Proj1, tr);
      var fn := PickWellFoundedAt(aless, ktr);
      Trace.At(fn(ktr), i)
    else
      0
  }

  ghost function ConstructScalarTraceMeasureFnFor<K(!new), CC(!new), AC(!new)>(klessf: K -> Order.T<CC> -> Order.T<AC>, less: Order.T<CC>, tr: Trace.T<(K, AC)>) : nat -> nat {
    (i: nat) => ConstructScalarTraceMeasureFnAt(klessf, less, tr, i)
  }

  ghost function ConstructScalarTraceMeasureFn<K(!new), CC(!new), AC(!new)>(klessf: K -> Order.T<CC> -> Order.T<AC>, less: Order.T<CC>) : Trace.T<(K, AC)> -> Trace.T<nat> {
    (tr: Trace.T<(K, AC)>) => Trace.T(states := ConstructScalarTraceMeasureFnFor(klessf, less, tr), offset := 0)
  }

  lemma ScalarLessFact<K(!new), CC(!new), AC(!new)>(klessf: K -> Order.T<CC> -> Order.T<AC>, less: Order.T<CC>)
    ensures (forall k :: Order.WellFounded(klessf(k)(less))) ==> Order.WellFounded(ScalarLess(klessf)(less))
  {
    if forall k :: Order.WellFounded(klessf(k)(less)) {
      var kless := ScalarLess(klessf)(less);
      forall tr
        ensures Order.WellFoundedTrace(kless, tr)
      {
        var kfn := ConstructScalarTraceMeasureFn(klessf, less);
        forall i: nat | Order.TraceLess(kless, tr, i)
          ensures Order.TraceLess(Order.NatLess, kfn(tr), i)
        {
          var x0 := Trace.At(kfn(tr), i);
          var x1 := Trace.At(kfn(tr), i+1);

          var y0 := Trace.At(tr, i);
          var y1 := Trace.At(tr, i+1);
          assert kless(y1, y0);

          var aless := klessf(y0.0)(less);
          assert y0.0 == y1.0;
          assert aless(y1.1, y0.1);

          var ktr := Trace.Map(Proj1, tr);
          var fn := PickWellFoundedAt(aless, ktr);

          assert Order.WellFoundedTraceMeasure(aless, ktr, fn);
          assert Order.TraceLess(aless, ktr, i);
          assert Order.TraceLess(Order.NatLess, fn(ktr), i) by {
            reveal Order.WellFoundedTraceMeasure();
          }

          assert x1 < x0;
        }
        reveal Order.WellFoundedTraceMeasure();
        assert Order.WellFoundedTraceMeasure(kless, tr, kfn);
      }
      reveal Order.WellFounded();
    }
  }

  function Scalar<K(==,!new), CC(!new), AC(!new)>(klessf: K -> Order.T<CC> -> Order.T<AC>) : Order.T<CC> -> Order.T<(K, AC)>
    ensures forall less :: (forall k :: Order.WellFounded(klessf(k)(less))) ==> Order.WellFounded(ScalarLess(klessf)(less))
  {
    assert forall less :: (forall k :: Order.WellFounded(klessf(k)(less))) ==> Order.WellFounded(ScalarLess(klessf)(less)) by {
      forall less
        ensures (forall k :: Order.WellFounded(klessf(k)(less))) ==> Order.WellFounded(ScalarLess(klessf)(less))
      {
        ScalarLessFact(klessf, less);
      }
    }
    ScalarLess(klessf)
  }
}

module Measure {
  import Function
  import Trace
  import Temporal = BaseTemporal
  import Order

  function AEProp(prop: Function.Property) : Temporal.T {
    Temporal.Always(Temporal.Eventually(Temporal.T(prop)))
  }

  function TracksAE<State, Carrier>(prop: Function.Property<State>, less: Order.T<Carrier>) : ((State, Carrier), (State, Carrier)) -> bool {
    (stmu: (State, Carrier), stmu': (State, Carrier)) =>
      || prop(stmu.0)
      || less(stmu'.1, stmu.1)
  }

  function TemporalTracksAE<State, Carrier>(prop: Function.Property<State>, less: Order.T<Carrier>) : Temporal.T<(State, Carrier)> {
    Temporal.Always(Temporal.T2(Function.Arity1(TracksAE(prop, less))))
  }

  ghost function BuildTraceExpansionAtHelper(tr: Trace.T, prop: Function.Property, k: nat, limit: nat) : nat
    requires Temporal.Property(Temporal.T(prop))(Trace.Shift(Trace.Shift(tr, k), limit))
    decreases limit
  {
    if limit == 0 then
      0
    else if Temporal.Property(Temporal.T(prop))(Trace.Shift(Trace.Shift(tr, k), 0)) then
      0
    else
      1 + BuildTraceExpansionAtHelper(tr, prop, k+1, limit-1)
  }

  lemma BuildTraceExpansionAtHelperLimit(tr: Trace.T, prop: Function.Property, k: nat, limit: nat, limit': nat)
    requires Temporal.Property(Temporal.T(prop))(Trace.Shift(Trace.Shift(tr, k), limit))
    requires Temporal.Property(Temporal.T(prop))(Trace.Shift(Trace.Shift(tr, k), limit'))
    ensures BuildTraceExpansionAtHelper(tr, prop, k, limit) == BuildTraceExpansionAtHelper(tr, prop, k, limit')
    decreases limit
  {
    reveal Temporal.Property();
    if limit > 0 && limit' > 0 {
      BuildTraceExpansionAtHelperLimit(tr, prop, k+1, limit-1, limit'-1);
    }
  }
    
  ghost function BuildTraceExpansionAt(tr: Trace.T, prop: Function.Property, k: nat) : nat
    requires Temporal.Property(AEProp(prop))(tr)
  {
    reveal Temporal.Property();
    assert Temporal.Property(Temporal.Eventually(Temporal.T(prop)))(Trace.Shift(tr, k));
    var l := Temporal.Index(Temporal.T(prop), Trace.Shift(tr, k));
    BuildTraceExpansionAtHelper(tr, prop, k, l)
  }

  ghost function BuildTraceExpansion(tr: Trace.T, prop: Function.Property) : nat -> nat
    requires Temporal.Property(AEProp(prop))(tr)
  {
    (k:nat) => BuildTraceExpansionAt(tr, prop, k)
  }

  ghost predicate {:opaque} TraceExpansionBase(tr: Trace.T, prop: Function.Property, mu: Trace.T<nat>) {
    Temporal.Property(TemporalTracksAE(prop, Order.NatLess))(Trace.Zip(tr, mu))
  }

  lemma TraceExpansion<State>(tr: Trace.T, prop: Function.Property)
    requires Temporal.Property(AEProp(prop))(tr)
    ensures exists mu: Trace.T<nat> :: Temporal.Property(TemporalTracksAE(prop, Order.NatLess))(Trace.Zip(tr, mu))
    ensures exists mu :: TraceExpansionBase(tr, prop, mu)
  {
    var mu := Trace.T(states := BuildTraceExpansion(tr, prop), offset := 0);
    reveal Temporal.Property();
    forall k:nat
      ensures Temporal.Property(Temporal.T2(Function.Arity1(TracksAE(prop, Order.NatLess))))(Trace.Shift(Trace.Zip(tr, mu), k))
    {
      var stmu := Trace.At(Trace.Shift(Trace.Zip(tr, mu), k), 0);
      var stmu' := Trace.At(Trace.Shift(Trace.Zip(tr, mu), k+1), 0);
      if !prop(stmu.0) {
        assert Temporal.Property(Temporal.Eventually(Temporal.T(prop)))(Trace.Shift(tr, k));
        assert Temporal.Property(Temporal.Eventually(Temporal.T(prop)))(Trace.Shift(tr, k+1));
        var l := Temporal.Index(Temporal.T(prop), Trace.Shift(tr, k));
        var l' := Temporal.Index(Temporal.T(prop), Trace.Shift(tr, k+1));
        BuildTraceExpansionAtHelperLimit(tr, prop, k+1, l-1, l');
        assert Order.NatLess(stmu'.1, stmu.1);
      }
    }
    assert Temporal.Property(TemporalTracksAE(prop, Order.NatLess))(Trace.Zip(tr, mu));
    reveal TraceExpansionBase();
    assert TraceExpansionBase(tr, prop, mu);
  }

  ghost function TraceExpansionMeasure<State>(tr: Trace.T, prop: Function.Property) : (mu: Trace.T<nat>)
    requires Temporal.Property(AEProp(prop))(tr)
    ensures TraceExpansionBase(tr, prop, mu)
  {
    reveal Temporal.Property();
    TraceExpansion(tr, prop);
    var mu' :| TraceExpansionBase(tr, prop, mu');
    mu'
  }

  lemma TraceContractionHelper<State, Carrier(!new)>(tr: Trace.T<State>, prop: Function.Property<State>, mu: Trace.T<Carrier>, less: Order.T<Carrier>) returns (fn: Trace.T<Carrier> -> Trace.T<nat>)
    requires Order.WellFounded(less)
    requires Temporal.Property(TemporalTracksAE(prop, less))(Trace.Zip(tr, mu))
    ensures Temporal.Property(TemporalTracksAE(prop, Order.NatLess))(Trace.Zip(tr, fn(mu)))
  {
    reveal Temporal.Property();
    reveal Order.WellFounded();
    reveal Order.WellFoundedTraceMeasure();
    assert Order.WellFoundedTrace(less, mu);
    fn :| Order.WellFoundedTraceMeasure(less, mu, fn);
    forall k:nat
      ensures Temporal.Property(Temporal.T2(Function.Arity1(TracksAE(prop, Order.NatLess))))(Trace.Shift(Trace.Zip(tr, fn(mu)), k))
    {
      assert Temporal.Property(Temporal.T2(Function.Arity1(TracksAE(prop, less))))(Trace.Shift(Trace.Zip(tr, mu), k));
      assert Order.TraceLess(less, mu, k) ==> Order.TraceLess(Order.NatLess, fn(mu), k);
    }
  }

  ghost function TraceContractionSearch<State, Carrier(!new)>(tr: Trace.T<State>, prop: Function.Property<State>, mu: Trace.T<nat>, less: Order.T<Carrier>, k: nat) : (l: nat)
    requires Temporal.Property(TemporalTracksAE(prop, Order.NatLess))(Trace.Zip(tr, mu))
    ensures Temporal.Property(Temporal.T(prop))(Trace.Shift(Trace.Shift(tr, k), l))
    decreases Trace.At(mu, k)
  {
    reveal Temporal.Property();
    if prop(Trace.At(Trace.Shift(Trace.Zip(tr, mu), k), 0).0) then
      0
    else
      var l' := TraceContractionSearch(tr, prop, mu, Order.NatLess, k+1);
      assert Temporal.Property(Temporal.T(prop))(Trace.Shift(Trace.Shift(tr, k), l'+1));
      l'+1
  }

  lemma TraceContraction<State, Carrier(!new)>(tr: Trace.T<State>, prop: Function.Property<State>, mu: Trace.T<Carrier>, less: Order.T<Carrier>)
    requires Order.WellFounded(less)
    requires Temporal.Property(TemporalTracksAE(prop, less))(Trace.Zip(tr, mu))
    ensures Temporal.Property(AEProp(prop))(tr)
  {
    reveal Temporal.Property();
    var fn := TraceContractionHelper(tr, prop, mu, less);
    var mu' := fn(mu);
    forall k:nat
      ensures Temporal.Property(Temporal.Eventually(Temporal.T(prop)))(Trace.Shift(tr, k))
    {
      var l := TraceContractionSearch(tr, prop, mu', less, k);
    }
  }
}
