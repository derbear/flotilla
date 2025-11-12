module Function {
  type Property<!Domain> = Domain -> bool
  type Property2<!Domain> = (Domain, Domain) -> bool

  ghost predicate {:opaque} Implies<Domain(!new)>(prop1: Property, prop2: Property) {
    forall x :: prop1(x) ==> prop2(x)
  }

  function And<Domain(!new)>(prop1: Property, prop2: Property) : Property {
    (x: Domain) => prop1(x) && prop2(x)
  }

  function Not<Domain(!new)>(prop: Property) : Property {
    (x: Domain) => !prop(x)
  }

  function Indicator(flag: bool) : nat {
    if flag then 1 else 0
  }

  function Constant<Domain, Codomain>(val: Codomain) : Domain -> Codomain {
    (x: Domain) => val
  }

  // datatype Functor<!Domain, !Inter, Codomain> = 
  // | Functor(fn: Domain -> Codomain)
  // | Composition(fnc: Functor<Domain, Inter>, dfn: Inter -> Codomain)

  // function Eval(fn: Functor, x: Domain) : Codomain {
  //   if fn.Functor? then fn.fn(x) else Eval(fn.fnc, fn.dfn)
  // }

  function Compose<Domain, Inter, Codomain>(fn1: Domain -> Inter, fn2: Inter -> Codomain) : Domain -> Codomain {
    (x: Domain) => fn2(fn1(x))
  }

  // function Curry<Domain, Inter, Codomain>(fn: Domain -> Inter -> Codomain, val: Domain) : Inter -> Codomain {
  //   (x: Inter) => fn(val)(x)
  // }

  function Eager<Domain, Inter, Codomain>(fn: Domain -> Inter -> Codomain) : (Domain, Inter) -> Codomain {
    (x0: Domain, x1: Inter) => fn(x0)(x1)
  }

  function Arity1<LDomain, RDomain, Codomain>(fn: (LDomain, RDomain) -> Codomain) : ((LDomain, RDomain)) -> Codomain {
    (x: (LDomain, RDomain)) => fn(x.0, x.1)
  }

  function Pair<T, U>(fn: T -> U) : ((T, T)) -> (U, U) {
    (x: (T, T)) => (fn(x.0), fn(x.1))
  }

  function Pair0<T0, T1, U>(fn: T0 -> U) : ((T0, T1)) -> U {
    (x: (T0, T1)) => fn(x.0)
  }

  function Identity<T>(x: T) : T {
    x
  }

  ghost function EqTo<T>(x: T) : Property<T> {
    (x': T) => x == x'
  }

  ghost predicate {:opaque} InverseL<Domain(!new), Codomain>(fn1: Domain -> Codomain, fn2: Codomain -> Domain) {
    forall x :: Compose(fn1, fn2)(x) == x
  }

  ghost predicate Inverse<Domain(!new), Codomain(!new)>(fn1: Domain -> Codomain, fn2: Codomain -> Domain) {
    && InverseL(fn1, fn2)
    && InverseL(fn2, fn1)
  }

  function Arity12<LDomain, RDomain, Codomain>(fn: ((LDomain, RDomain)) -> Codomain) : (LDomain, RDomain) -> Codomain {
    (x: LDomain, y: RDomain) => fn((x, y))
  }

  function Cofunctor<Domain(!new), Codomain>(fn: Domain -> Codomain) : Property<Codomain> -> Property<Domain> {
    (rel2:Property<Codomain>) => (x: Domain) => rel2(fn(x))
  }

  function Cofunctor2<Domain(!new), Codomain>(fn: Domain -> Codomain) : Property2<Codomain> -> Property2<Domain> {
    (rel2:Property2<Codomain>) => (x: Domain, y: Domain) => rel2(fn(x), fn(y))
  }

  // ghost predicate {:opaque} All<Domain(!new)>(prop: Property) {
  //   forall x :: prop(x)
  // }

  // ghost function EqualAt<Domain, Codomain>(fn1: Domain -> Codomain, fn2: Domain -> Codomain) : Property<Domain> {
  //   (x: Domain) => fn1(x) == fn2(x)
  // }

  // ghost function EqualAt2<Domain, Codomain>(fn1: (Domain, Domain) -> Codomain, fn2: (Domain, Domain) -> Codomain) : Property2<Domain> {
  //   (x: Domain, y: Domain) => fn1(x, y) == fn2(x, y)
  // }

  // ghost predicate Equiv<Domain(!new), Codomain(!new)>(fn1: Domain -> Codomain, fn2: Domain -> Codomain) {
  //   All(EqualAt(fn1, fn2))
  // }

  // ghost predicate Equiv2<Domain(!new), Codomain(!new)>(fn1: (Domain, Domain) -> Codomain, fn2: (Domain, Domain) -> Codomain) {
  //   All(Arity1(EqualAt2(fn1, fn2)))
  // }


  ghost predicate {:opaque} EquivOn<Domain(!new), Codomain>(guard: Domain -> bool, fn1: Domain -> Codomain, fn2: Domain -> Codomain) {
    forall x | guard(x) :: fn1(x) == fn2(x)
  }

  ghost predicate {:opaque} Equiv<Domain(!new), Codomain>(fn1: Domain -> Codomain, fn2: Domain -> Codomain) {
    forall x :: fn1(x) == fn2(x)
  }

  ghost predicate MapsRelation<Domain(!new), Codomain>(fn:Domain -> Codomain, rel1:Property2<Domain>, rel2:Property2<Codomain>) {
    Equiv(Arity1(rel1), Cofunctor(Pair(fn))(Arity1(rel2)))

    // Equiv2(rel1, Compose(Arity12(Cofunctor(Pair(fn))), rel2))
    // Equiv(Arity1(rel1), Cofunctor(Pair(fn))(Arity1(rel2)))
    // Equiv(Arity1(rel1), Arity1(Cofunctor2(fn)(rel2)))
  }

  // ghost predicate {:opaque} MapsRelation<Domain(!new), Codomain>(fn:Domain -> Codomain, rel1:Property2<Domain>, rel2:Property2<Codomain>) {
  //   forall x, y :: rel1(x, y) == Cofunctor2(fn)(rel2)(x, y)
  //   // forall x, y :: rel1(x, y) == rel2(fn(x), fn(y))
  //   // forall x, y :: Arity1(rel1)((x, y)) == Arity1(rel2)(Pair(fn)((x, y)))
  // }

  lemma InversePreservesRelation<Domain(!new), Codomain(!new)>(fn1: Domain -> Codomain, fn2: Codomain -> Domain, rel1:Property2<Domain>, rel2:Property2<Codomain>)
    requires Inverse(fn1, fn2)
    requires MapsRelation(fn1, rel1, rel2)
    ensures MapsRelation(fn2, rel2, rel1)
  {
    reveal InverseL();
    reveal Equiv();
    forall x, y
      ensures rel2(x, y) == rel1(fn2(x), fn2(y))
    {
      assert Compose(fn2, fn1)(x) == x;
      assert Compose(fn2, fn1)(y) == y;

      // assert Equiv(Arity1(rel1), Cofunctor(Pair(fn))(Arity1(rel2)));

      assert rel1(fn2(x), fn2(y)) == Arity1(rel1)((fn2(x), fn2(y)));
    }
  }

}

module Copair {
  datatype T<T0, T1> =
    | I0(0: T0)
    | I1(1: T1)
}

module Option {
  import Fn = Function

  datatype T<Value> =
    | Some(v: Value)
    | None

  // function Map<Domain, Codomain>(fn: Domain -> Codomain, opt: T<Domain>) : T<Codomain> {
  //   if opt.Some? then Some(fn(opt.v)) else None
  // }

  // function Functor<Domain, Codomain>(fn: Domain -> Codomain) : T<Domain> -> T<Codomain> {
  //   (opt: T<Domain>) => Map(fn, opt)
  // }

  // predicate Somep(opt: T) {
  //   opt.Some?
  // }

  // predicate Nonep(opt: T) {
  //   opt.None?
  // }

  // function Embed<Value>(v: Value) : T -> Value {
  //   (opt: T) => if opt.Some? then opt.v else v
  // }

  // function EmbedFn<Domain, Codomain>(fn: Domain -> Codomain, v: Codomain) : T<Domain> -> Codomain {
  //   Fn.Compose(Functor(fn), Embed(v))
  // }
}

module Seq {
  import Fn = Function

  type T<Value> = seq<Value>

  function {:opaque} Map<Domain, Codomain>(fn: Domain -> Codomain, elems: T<Domain>) : (image: T<Codomain>)
    ensures |elems| == |image|
  {
    seq(|elems|, (i:nat) requires i < |elems| => fn(elems[i]))
  }

  function {:opaque} Set(elems: T) : set {
    set i: nat | i < |elems| :: elems[i]
  }

  lemma FindFirstTrueAt(elems: T<bool>, idx': nat)
    ensures idx' < Find(elems) ==> !elems[idx']
  {
    FindFirstTrueGlobal(elems);
  }


  lemma FindFirstTrueGlobal(elems: T<bool>)
    ensures forall idx': nat | idx' < Find(elems) :: !elems[idx']
  {
    reveal Find();
  }

  function {:opaque} Find(elems: T<bool>) : (idx: nat)
    ensures idx <= |elems|
    ensures idx < |elems| ==> elems[idx]
    // ensures forall idx': nat | idx' < idx :: !elems[idx']
  {
    if |elems| == 0 then
      0
    else if elems[0] then
      0
    else
      1 + Find(elems[1..])
  }

  // lemma FindMaxBound(elems: T<nat>, bound: nat)
  //   requires forall idx: nat | idx < |elems| :: elems[idx] <= bound
  //   ensures |elems| > 0 ==> elems[FindMax(elems)] <= bound
  // {
  // }

  lemma FindMaxAt(elems: T<nat>, idx: nat)
    ensures idx < |elems| ==> elems[idx] <= elems[FindMax(elems)]
    ensures idx < FindMax(elems) ==> elems[idx] < elems[FindMax(elems)]
  {
    FindMaxGlobal(elems);
  }

  lemma FindMaxGlobal(elems: T<nat>)
    ensures forall idx: nat | idx < |elems| :: elems[idx] <= elems[FindMax(elems)]
    ensures forall idx: nat | idx < FindMax(elems) :: elems[idx] < elems[FindMax(elems)]
  {
    reveal FindMax();
  }

  function {:opaque} FindMax(elems: T<nat>) : (idx: nat)
    ensures idx <= |elems|
    ensures |elems| == 0 <==> idx == |elems|
  {
    if |elems| == 0 then
      0
    else if |elems| == 1 then
      0
    else
      var cand := FindMax(elems[1..]);
      if elems[0] >= elems[1 + cand] then
        0
      else
        1 + cand
  }

  lemma FindMinAt(elems: T<nat>, idx: nat)
    ensures idx < |elems| ==> elems[FindMin(elems)] <= elems[idx]
    ensures idx < FindMin(elems) ==> elems[FindMin(elems)] < elems[idx]
  {
    FindMinGlobal(elems);
  }

  lemma FindMinGlobal(elems: T<nat>)
    ensures forall idx: nat | idx < |elems| :: elems[FindMin(elems)] <= elems[idx]
    ensures forall idx: nat | idx < FindMin(elems) :: elems[FindMin(elems)] < elems[idx]
  {
    reveal FindMin();
  }

  function {:opaque} FindMin(elems: T<nat>) : (idx: nat)
    ensures idx <= |elems|
    ensures |elems| == 0 <==> idx == |elems|
  {
    if |elems| == 0 then
      0
    else if |elems| == 1 then
      0
    else
      var cand := FindMin(elems[1..]);
      if elems[0] <= elems[1 + cand] then
        0
      else
        1 + cand
  }

  function {:opaque} Rank(elems: T<nat>, k: nat) : (elem: nat)
    ensures k < |elems| ==> elem in elems
  {
    var idx := FindMin(elems);
    if idx == |elems| then
      0
    else if k == 0 then
      elems[idx]
    else
      var prefix := elems[..idx];
      var suffix := elems[idx+1..];
      Rank(prefix + suffix, k - 1)
  }

  // function At<Elem>(default: Elem, elems: T) : int -> Elem {
  //   (i: int) => if 0 <= i < |elems| then elems[i] else default
  // }

  // lemma AsEnum<Elem>(elems: T<Elem>)
  //   ensures |elems| > 0 ==> elems == Functor(At(elems[0], elems))(N(|elems|))
  // {
  //   reveal Map();
  // }

  // function Guard(n: nat) : nat -> bool {
  //   (x: nat) => x < n
  // }

  // lemma NatEq<Codomain>(fn1: nat -> Codomain, fn2: nat -> Codomain, n: nat)
  //   requires Fn.EquivOn(Guard(n), fn1, fn2)
  //   ensures Map(fn1, N(n)) == Map(fn2, N(n))
  // {
  //   var elems1 := Map(fn1, N(n));
  //   var elems2 := Map(fn2, N(n));
  //   forall i: nat | i < n
  //     ensures elems1[i] == elems2[i]
  //   {
  //     reveal Map();
  //     reveal Fn.EquivOn();
  //   }
  // }

  // lemma Eq<Domain(!new), Codomain>(fn1: Domain -> Codomain, fn2: Domain -> Codomain, elems: T<Domain>)
  //   requires Fn.Equiv(fn1, fn2)
  //   ensures Map(fn1, elems) == Map(fn2, elems)
  // {
  //   var elems1 := Map(fn1, elems);
  //   var elems2 := Map(fn2, elems);
  //   forall i: nat | i < |elems|
  //     ensures elems1[i] == elems2[i]
  //   {
  //     reveal Map();
  //     reveal Fn.Equiv();
  //   }
  // }

  // lemma MapCompose<Domain, Inter, Codomain>(fn1: Domain -> Inter, fn2: Inter -> Codomain, elems: T<Domain>)
  //   ensures Map(fn2, Map(fn1, elems)) == Map(Fn.Compose(fn1, fn2), elems)
  // {
  //   reveal Map(); 
  // }

  // function Functor<Domain, Codomain>(fn: Domain -> Codomain) : T<Domain> -> T<Codomain> {
  //   (elems: T<Domain>) => Map(fn, elems)
  // }

  // lemma FunctorAt<Domain, Codomain>(fn: Domain -> Codomain, elems: T<Domain>, i: nat)
  //   requires i < |elems|
  //   ensures Functor(fn)(elems)[i] == fn(elems[i])
  // {
  //   reveal Map();
  // }

  // ghost predicate FunctorCompose<Domain(!new), Inter, Codomain>(fn1: Domain -> Inter, fn2: Inter -> Codomain) {
  //   forall elems {:trigger Functor(fn2)(Functor(fn1)(elems))} :: Functor(fn2)(Functor(fn1)(elems)) == Functor(Fn.Compose(fn1, fn2))(elems)
  // }

  // lemma FunctorComposeAt<Domain(!new), Inter, Codomain>(fn1: Domain -> Inter, fn2: Inter -> Codomain, elems: T<Domain>)
  //   requires FunctorCompose(fn1, fn2)
  //   ensures Functor(fn2)(Functor(fn1)(elems)) == Functor(Fn.Compose(fn1, fn2))(elems)
  // {
  // }

  // lemma AutoFunctorCompose<Domain(!new), Inter, Codomain>(fn1: Domain -> Inter, fn2: Inter -> Codomain)
  //   ensures FunctorCompose(fn1, fn2)
  // {
  //   reveal Map();
  // }

  function {:opaque} Sum(elems: T<nat>) : nat {
    if |elems| == 0 then 0 else elems[0] + Sum(elems[1..])
  }

  predicate {:opaque} All(elems: T<bool>) {
    forall i: nat | i < |elems| :: elems[i]
  }

  // lemma AllFunctorNat<Domain>(fn: Domain -> bool, elems: T<Domain>)
  //   requires (forall i: nat | Guard(|elems|)(i) :: fn(elems[i]))
  //   ensures All(Functor(fn)(elems))
  // {
  //   reveal Map();
  //   reveal All();
  // }

  // lemma AllFunctorNatAt<Domain>(fn: Domain -> bool, elems: T<Domain>, i: nat)
  //   requires All(Functor(fn)(elems))
  //   requires Guard(|elems|)(i)
  //   ensures fn(elems[i])
  // {
  //   reveal Map();
  //   reveal All();
  //   assert Functor(fn)(elems)[i];
  // }

  // lemma AllFunctor<Domain>(fn: Domain -> bool, elems: T<Domain>)
  //   requires (forall elem: Domain :: fn(elem))
  //   ensures All(Functor(fn)(elems))
  // {
  //   reveal Map();
  //   reveal All();
  // }
}

module Set {
//   import Fn = Function

//   lemma SizeLess(xs: set, ys: set)
//     ensures xs < ys ==> |xs| < |ys|
//   {
//     if xs != {} {
//       var x := Pick(xs);
//       SizeLess(xs - {x}, ys - {x});
//     }
//   }

//   lemma SizeLessEq(xs: set, ys: set)
//     ensures xs <= ys ==> |xs| <= |ys|
//   {
//     assert (xs == ys) ==> (|xs| == |ys|);
//     SizeLess(xs, ys);
//   }

//   function Functor<Domain, Codomain>(fn: Domain -> Codomain) : set<Domain> -> set<Codomain> {
//     (elems: set<Domain>) => Map(fn, elems)
//   }

//   lemma FunctorSize<Domain, Codomain>(fn: Domain -> Codomain, elems: set<Domain>)
//     ensures |Functor(fn)(elems)| <= |elems|
//   {
//     reveal Map();
//     if elems != {} {
//       var elem := Pick(elems);
//       var elems' := elems - {elem};
//       FunctorSize(fn, elems');
//       assert Functor(fn)(elems) == Functor(fn)(elems') + {fn(elem)};
//     }
//   }

//   lemma AutoFunctorSize<Domain, Codomain>(elems: set<Domain>)
//     ensures forall fn: Domain -> Codomain :: |Functor(fn)(elems)| <= |elems|
//   {
//     forall fn: Domain -> Codomain
//       ensures |Functor(fn)(elems)| <= |elems|
//     {
//       FunctorSize(fn, elems);
//     }
//   }

//   function {:opaque} Map<Domain, Codomain>(fn: Domain -> Codomain, elems: set<Domain>) : set<Codomain> {
//     set elem | elem in elems :: fn(elem)
//   }

//   function {:opaque} Filter<Domain>(fn: Fn.Property<Domain>, elems: set<Domain>) : set<Domain> {
//     set elem | elem in elems && fn(elem)
//   }

//   ghost function MapPreimage<Domain, Codomain>(fn: Domain -> Codomain, elems: set<Domain>, fnelem: Codomain) : (elem: Domain)
//     requires fnelem in Map(fn, elems)
//     ensures elem in elems && fn(elem) == fnelem
//   {
//     reveal Map();
//     var elem :| elem in elems && fn(elem) == fnelem;
//     elem
//   }

//   lemma MapFrom<Domain, Codomain>(fn: Domain -> Codomain, elems: set<Domain>, fnelem: Codomain)
//     requires fnelem in Map(fn, elems)
//     ensures exists elem :: elem in elems && fn(elem) == fnelem
//   {
//     reveal Map();
//   }

//   lemma MapIn<Domain, Codomain>(fn: Domain -> Codomain, elems: set<Domain>, elem: Domain)
//     requires elem in elems
//     ensures fn(elem) in Map(fn, elems)
//   {
//     reveal Map();
//   }

//   lemma MapAll<Domain, Codomain>(fn: Domain -> Codomain, prop: Fn.Property<Codomain>, elems: set<Domain>)
//     requires forall elem | elem in elems :: Fn.Compose(fn, prop)(elem)
//     ensures forall fnelem | fnelem in Map(fn, elems) :: prop(fnelem)
//   {
//     reveal Map();
//   }

//   lemma FilterProp<Domain>(fn: Fn.Property<Domain>, elems: set<Domain>, elem: Domain)
//     ensures (elem in Filter(fn, elems)) == (elem in elems && fn(elem))
//   {
//     reveal Filter();
//   }

//   lemma FilterSubset<Domain>(fn: Fn.Property<Domain>, sub: set<Domain>, elems: set<Domain>)
//     requires sub <= elems
//     ensures Filter(fn, sub) <= Filter(fn, elems)
//   {
//     reveal Filter();
//   }

//   // note weak: may want only to hold over elems
//   lemma FilterImplies<Domain(!new)>(fn1: Fn.Property, fn2: Fn.Property, elems: set)
//     requires Fn.Implies(fn1, fn2)
//     ensures Filter(fn1, elems) <= Filter(fn2, elems)
//   {
//     reveal Filter();
//     reveal Fn.Implies();
//   }

//   lemma FilterPartition<Domain(!new)>(fn: Fn.Property, elems: set)
//     ensures Filter(fn, elems) + Filter(Fn.Not(fn), elems) == elems
//     ensures Filter(fn, elems) * Filter(Fn.Not(fn), elems) == {}
//   {
//     reveal Filter();
//   }
  
  lemma ComputeMinUnique(xs: set<nat>)
    requires |xs| > 0
    ensures exists x :: x in xs && forall y | y in xs :: x <= y
  {
    var goal := exists x :: x in xs && forall y | y in xs :: x <= y;

    var x0 :| x0 in xs;
    if forall y | y in xs :: x0 <= y {
      assert goal;
    } else {
      var y0 :| y0 in xs && y0 < x0;
      assert y0 != x0;
      var xs' := xs - {x0};
      assert y0 in xs';
      ComputeMinUnique(xs');
      var min :| min in xs' && forall y | y in xs' :: min <= y;
      forall y | y in xs
        ensures min <= y
      {
        assert min <= y0;
        if y == x0 {
          assert min < x0;
        } else {
          assert y in xs';
          assert min <= y;
        }
      }
      assert goal;
    }
  }

  function ComputeMin(xs: set<nat>) : nat {
    if |xs| == 0 then
      0
    else
      ComputeMinUnique(xs);
      var x :| x in xs && forall y | y in xs :: x <= y;
      x
  }

  ghost function Pick<Elem>(elems: set<Elem>) : Elem
    requires |elems| > 0
  {
    var elem :| elem in elems;
    elem
  }

  lemma AllEqual<T>(xs: set, x: T)
    requires forall x' | x' in xs :: x' == x
    ensures |xs| <= 1
  {
    if |xs| > 1 {
      assert |xs - {x}| > 0;
      var y :| y in xs - {x};
      assert false;
    }
  }

  lemma Singleton(xs: set<nat>, x: nat)
    requires |xs| == 1
    requires x in xs
    ensures xs == {x}
  {
    forall x' | x' in xs
      ensures x == x'
    {
      if x' != x {
        assert |xs| > |xs - {x}|;
        assert false;
      }
    }
  }

  lemma PickMinHelperOut(xs: set<nat>, x0: nat, x1: nat)
    requires x0 <= x1
    requires x0 in xs
    requires Min(xs - {x0}, x1)
    ensures Min(xs, x0)
  {
    reveal Min();
    forall x | x in xs
      ensures x0 <= x
    {
      if x != x0 {
        assert x in xs - {x0};
      }
    }
  }

  lemma PickMinHelperIn(xs: set<nat>, x0: nat, x1: nat)
    requires x0 <= x1
    requires Min(xs - {x1}, x0)
    ensures Min(xs, x0)
  {
    reveal Min();
    forall x | x in xs
      ensures x0 <= x
    {
      if x != x1 {
        assert x in xs - {x1};
      }
    }
  }

  ghost predicate {:opaque} Min(xs: set<nat>, x: nat) {
    && x in xs
    && (forall x' | x' in xs :: x <= x')
  }

  ghost function {:opaque} PickMin(xs: set<nat>) : (x: nat)
    requires |xs| > 0
    ensures Min(xs, x)
    ensures x in xs // partially reveal Min
  {
    if |xs| == 1 then
      var z := Pick(xs);
      Singleton(xs, z);
      reveal Min();
      z
    else
      var z0 := Pick(xs);
      var xs' := xs - {z0};
      var z' := PickMin(xs');
      if z0 <= z' then
        PickMinHelperOut(xs, z0, z');
        z0
      else
        PickMinHelperIn(xs, z', z0);
        z'
  }

//   lemma PickMaxHelperOut(xs: set<nat>, x0: nat, x1: nat)
//     requires x0 >= x1
//     requires x0 in xs
//     requires Max(xs - {x0}, x1)
//     ensures Max(xs, x0)
//   {
//     reveal Max();
//     forall x | x in xs
//       ensures x0 >= x
//     {
//       if x != x0 {
//         assert x in xs - {x0};
//       }
//     }
//   }

//   lemma PickMaxHelperIn(xs: set<nat>, x0: nat, x1: nat)
//     requires x0 >= x1
//     requires Max(xs - {x1}, x0)
//     ensures Max(xs, x0)
//   {
//     reveal Max();
//     forall x | x in xs
//       ensures x0 >= x
//     {
//       if x != x1 {
//         assert x in xs - {x1};
//       }
//     }
//   }

//   ghost predicate {:opaque} Max(xs: set<nat>, x: nat) {
//     && x in xs
//     && (forall x' | x' in xs :: x >= x')
//   }

//   ghost function {:opaque} PickMax(xs: set<nat>) : (x: nat)
//     requires |xs| > 0
//     ensures Max(xs, x)
//   {
//     if |xs| == 1 then
//       var z := Pick(xs);
//       Singleton(xs, z);
//       reveal Max();
//       z
//     else
//       var z0 := Pick(xs);
//       var xs' := xs - {z0};
//       var z' := PickMax(xs');
//       if z0 >= z' then
//         PickMaxHelperOut(xs, z0, z');
//         z0
//       else
//         PickMaxHelperIn(xs, z', z0);
//         z'
//   }

//   predicate All(elems: set<bool>) {
//     && false !in elems
//   }

//   lemma AllFunctor<Domain>(fn: Domain -> bool, elems: set<Domain>)
//     requires forall elem | elem in elems :: fn(elem)
//     ensures All(Functor(fn)(elems))
//   {
//     reveal Map();
//   }

//   lemma AllFunctorAt<Domain>(fn: Domain -> bool, elems: set<Domain>, elem: Domain)
//     requires All(Functor(fn)(elems))
//     requires elem in elems
//     ensures fn(elem)
//   {
//     reveal Map();

//     assert fn(elem) in Functor(fn)(elems);
//     if !fn(elem) {
//       assert false;
//     }
//   }
}

module InfiniteMap {
  datatype Bijection<!Tag> = Bijection(f: Tag -> nat, g: nat -> Tag)

  ghost predicate {:opaque} BoundedMap<Tag>(im: imap<Tag, bool>, phi: Bijection, k: nat) {
    && (forall tag | tag in im && im[tag] :: phi.g(phi.f(tag)) == tag)
    && (forall tag | tag in im && im[tag] :: phi.f(tag) < k)
  }

  ghost predicate {:opaque} Finite<Tag(!new)>(im: imap<Tag, bool>) {
    exists bound :: Bounded(im, bound)
  }

  ghost predicate {:opaque} Bounded<Tag(!new)>(im: imap<Tag, bool>, bound: nat) {
    exists phi, k: nat :: BoundedMap(im, phi, k) && k < bound
  }

  lemma BoundedMonotonicNat<Tag(!new)>(im: imap<Tag, bool>, bound: nat, bound': nat)
    ensures Bounded(im, bound) && bound <= bound' ==> Bounded(im, bound')
  {
    reveal Bounded();
  }

  lemma BoundedMonotonicMap<Tag(!new)>(im: imap<Tag, bool>, tag: Tag, bound: nat)
    ensures tag in im && !im[tag] ==> (Bounded(im, bound) <==> Bounded(im[tag := true], bound+1))
  {
    reveal Bounded();
    if tag in im && !im[tag] {
      var im' := im[tag := true];
      if Bounded(im, bound) {
        var phi, k: nat :| BoundedMap(im, phi, k) && k < bound;
        reveal BoundedMap();

        var f' := (ftag: Tag) => if ftag == tag then k else phi.f(ftag);
        var g' := (k0: nat) => if k0 == k then tag else phi.g(k0);
        var phi' := Bijection(f', g');

        assert BoundedMap(im', phi', k+1) && k+1 < bound+1;
        assert Bounded(im', bound+1);
      }
      if Bounded(im', bound+1) {
        var phi', k': nat :| BoundedMap(im', phi', k') && k' < bound+1;
        reveal BoundedMap();

        if k' == 0 {
          assert im'[tag];
          assert false;
        }
        assert k' > 0;

        var f := (ftag: Tag) => if phi'.f(ftag) + 1 == k' then phi'.f(tag) else phi'.f(ftag);
        var g := (k0: nat) => if k0 == phi'.f(tag) then phi'.g(k' - 1) else phi'.g(k0);
        var phi := Bijection(f, g);

        assert BoundedMap(im, phi, k'-1) && k'-1 < bound;
        assert Bounded(im, bound);
      }
    }
  }

  ghost function ArbitraryBound<Tag(!new)>(im: imap<Tag, bool>) : nat {
    reveal Finite();
    if Finite(im) then
      var bound: nat :| Bounded(im, bound);
      bound
    else
      0
  }

  ghost predicate {:opaque} ComputesSupremum<Tag(!new)>(im: imap<Tag, bool>, bound: nat, m: nat) {
    forall m' | m < m' && m' <= bound :: Bounded(im, m')
  }

  ghost function {:opaque} Supremum<Tag(!new)>(im: imap<Tag, bool>, bound: nat) : (m: nat)
    ensures m <= bound
    ensures m == 0 || !Bounded(im, m)
    ensures ComputesSupremum(im, bound, m)
  {
    reveal ComputesSupremum();
    if bound > 0 && Bounded(im, bound) then
      Supremum(im, bound - 1)
    else
      bound
  }

  ghost function {:opaque} PickTag<Tag(!new)>(im: imap<Tag, bool>) : (otag': seq<Tag>)
    ensures (exists tag :: tag in im && im[tag]) ==> 1 == |otag'| && otag'[0] in im && im[otag'[0]]
  {
    if exists tag :: tag in im && im[tag] then
      var tag :| tag in im && im[tag];
      [tag]
    else
      []
  }

  ghost function {:opaque} FiniteKeysRemaining<Tag(!new)>(im: imap<Tag, bool>, k: nat) : (keys: set<Tag>) {
    if exists tag :: tag in im && im[tag] then
      var otag := PickTag(im);
      var tag := otag[0];
      var im' := im[tag := false];
      if k > 0 then
        {tag} + FiniteKeysRemaining(im', k-1)
      else
        {tag}
    else
      {}
  }

  ghost function FiniteKeys<Tag(!new)>(im: imap<Tag, bool>) : set<Tag> {
    var k := Supremum(im, ArbitraryBound(im));
    FiniteKeysRemaining(im, k)
  }

  ghost function {:opaque} Embed<Tag(!new)>(tags: set<Tag>) : imap<Tag, bool> {
    imap tag :: tag in tags
  }

  predicate False<Tag>(tag: Tag) {
    false
  }

  predicate True<Tag>(tag: Tag) {
    true
  }

  ghost function {:opaque} Empty<Tag(!new)>() : imap<Tag, bool> {
    imap tag :: False(tag)
  }

  ghost predicate Inhabited<Tag(!new)>() {
    exists tag: Tag :: True(tag)
  }

  lemma EmptyFiniteKeys<Tag(!new)>(phi0: Bijection)
    ensures FiniteKeys(Empty<Tag>()) == {}
  {
    var im := Empty<Tag>();
    if ArbitraryBound(im) != 0 {
      reveal ComputesSupremum();
      assert Bounded(im, 1) by {
        reveal Bounded();
        reveal BoundedMap();
        reveal Empty();
        assert BoundedMap<Tag>(im, phi0, 0);
      }
      if Supremum(im, ArbitraryBound(im)) > 0 {
        assert !Bounded(im, Supremum(im, ArbitraryBound(im)));
        BoundedMonotonicNat(im, 1, Supremum(im, ArbitraryBound(im)));
        assert false;
      }
      assert Supremum(im, ArbitraryBound(im)) == 0;
    }

    reveal FiniteKeysRemaining();
    if exists tag :: tag in im && im[tag] {
      reveal Empty();
      assert false;
    }
  }

  lemma EmbedFinite<Tag(!new)>(tags: set<Tag>)
    ensures (Inhabited<Tag>()) ==> Finite(Embed(tags))
  {
    if tags == {} {
      var falsef := Empty<Tag>();
      assert Embed(tags) == falsef by {
        reveal Empty();
        reveal Embed();
      }

      if Inhabited<Tag>() {
        var f := (tag: Tag) => 0;
        var tag :| true;
        var g := (k: nat) => tag;
        var phi := Bijection(f, g);

        assert Bounded(falsef, 1) by {
          reveal Bounded();
          reveal BoundedMap();
          reveal Empty();
          assert BoundedMap<Tag>(falsef, phi, 0);
        }
        reveal Finite();
      }
    } else {
      var im := Embed(tags);

      assert exists tag :: tag in im && im[tag] by {
        reveal Embed();
        var tag :| tag in tags;
        assert tag in im && im[tag];
      }

      var tag := PickTag(im)[0];
      var tags' := tags - {tag};
      assert tag in tags by {
        reveal PickTag();
        reveal Embed();
      }
      EmbedFinite(tags');

      var im' := Embed(tags');

      assert tag in im' && !im'[tag] by {
        reveal Embed();
      }
      assert im == im'[tag := true] by {
        reveal Embed();
      }

      assert True(tag);
      assert Finite(im');
      assert Finite(im) by {
        reveal Finite();
        var bound' :| Bounded(im', bound');
        BoundedMonotonicMap(im', tag, bound');
      }
    }
  }

  lemma EmbedFiniteKeys<Tag(!new)>(tags: set<Tag>)
    ensures FiniteKeys(Embed(tags)) == tags
  {
    if tags == {} {
      var falsef := Empty<Tag>();
      assert Embed(tags) == falsef by {
        reveal Empty();
        reveal Embed();
      }

      if Inhabited<Tag>() {
        var f := (tag: Tag) => 0;
        var tag :| true;
        var g := (k: nat) => tag;
        var phi := Bijection(f, g);

        assert Bounded(falsef, 1) by {
          reveal Bounded();
          reveal BoundedMap();
          reveal Empty();
          assert BoundedMap<Tag>(falsef, phi, 0);
        }
        reveal Finite();

        EmptyFiniteKeys<Tag>(phi);
      } else {
        if FiniteKeys(Embed(tags)) != {} {
          var tag :| tag in FiniteKeys(Embed(tags));
          assert True(tag);
          assert false;
        }
        assert FiniteKeys(Embed(tags)) == tags;
      }
      assert FiniteKeys(Embed(tags)) == tags;
    } else {
      var im := Embed(tags);

      assert exists tag :: tag in im && im[tag] by {
        reveal Embed();
        var tag :| tag in tags;
        assert tag in im && im[tag];
      }

      var tag := PickTag(im)[0];
      assert True(tag);
      var tags' := tags - {tag};
      assert tag in tags by {
        reveal PickTag();
        reveal Embed();
      }
      EmbedFiniteKeys(tags');

      var im' := Embed(tags');

      assert FiniteKeys(im') == tags';
      assert tag in im' && !im'[tag] by {
        reveal Embed();
      }
      assert im == im'[tag := true] by {
        reveal Embed();
      }

      EmbedFinite(tags');
      assert Finite(im) by {
        reveal Finite();
        var bound' :| Bounded(im', bound');
        BoundedMonotonicMap(im', tag, bound');
      }

      var k' := Supremum(im', ArbitraryBound(im'));
      var k := Supremum(im, ArbitraryBound(im));

      if k == 0 {
        BoundedMonotonicMap(im', tag, k);
        reveal ComputesSupremum();
        reveal Bounded();
        assert false;
      }

      assert !Bounded(im, k);
      BoundedMonotonicNat(im, k-1, k);
      assert !Bounded(im, k-1);

      assert Bounded(im, k+1) by {
        reveal ComputesSupremum();
      }
      BoundedMonotonicMap(im', tag, k);
      assert Bounded(im', k);

      BoundedMonotonicMap(im', tag, k-1);
      assert !Bounded(im', k-1);

      assert Bounded(im', k);
      assert !Bounded(im', k-1);
      BoundedMonotonicNat(im', k, k');
      assert k' <= k-1;

      if ArbitraryBound(im') >= k-1 {
        reveal ComputesSupremum();
        assert k' >= k-1;
      } else {
        BoundedMonotonicNat(im', ArbitraryBound(im'), k-1);
        assert k' >= k-1;
      }
      assert k'+1 == k;

      assert FiniteKeysRemaining(im, k) == {tag} + FiniteKeysRemaining(im', k') by {
        assert k > 0;
        assert tag in im && im[tag];
        assert im[tag := false] == im';
        assert k' == k-1;
        reveal FiniteKeysRemaining();
      }
    }
  }

  ghost predicate {:opaque} FiniteRepresentation<Tag(!new)>(im: imap<Tag, bool>, fs: set<Tag>) {
    forall tag :: tag in im && (im[tag] <==> tag in fs)
  }

  lemma UniqueFiniteRepresentation<Tag(!new)>(im: imap<Tag, bool>, fs: set<Tag>)
    requires FiniteRepresentation(im, fs)
    ensures im == Embed(fs)
  {
    reveal FiniteRepresentation();
    reveal Embed();
  }
}
