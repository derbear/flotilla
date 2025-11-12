include "std.dfy"

module Quorum {
  predicate Supermajority(n: nat, k: nat) {
    // k > 2n / 3
    // 3k > 2n
    k + k + k > n + n
  }

  predicate Majority(n: nat, k: nat) {
    k + k > n
  }

  predicate Superminority(n: nat, k: nat) {
    // k > n / 3
    // 3k > n
    k + k + k > n
  }

  function {:opaque} SmallestMajorityAt(n: nat, k: nat) : (k': nat)
    decreases n - k
    ensures Majority(n, k')
    ensures k <= k'
    ensures k <= n && !Majority(n, k) ==> k < k'
    ensures Majority(n, k) ==> k' == k
  {
    if n < k then
      k
    else if Majority(n, k) then
      k
    else
      SmallestMajorityAt(n, k+1)
  }

  function SmallestMajority(n: nat) : nat {
    SmallestMajorityAt(n, 0)
  }
   
  lemma MajorityMonotonic(n: nat, k: nat, k': nat)
    requires k' >= k
    requires Majority(n, k)
    ensures Majority(n, k')
  {
  }

  // lemma SmallestMajorityAtPlus(n: nat, k: nat, l: nat)
  //   requires SmallestMajorityAt(n, k) != k
  //   requires SmallestMajorityAt(n, k+l) != k+l
  //   ensures SmallestMajorityAt(n, k) == SmallestMajorityAt(n, k+l)
  // {
  //   reveal SmallestMajorityAt();
  //   if l > 0 {
  //     SmallestMajorityAtPlus(n, k, l-1);
  //   }
  // }

  lemma SmallestMajorityAtBound(n: nat, k: nat)
    requires k <= SmallestMajority(n)
    ensures SmallestMajorityAt(n, k) == SmallestMajority(n)
  {
    reveal SmallestMajorityAt();
    if k == 0 {
      assert SmallestMajorityAt(n, k) == SmallestMajority(n);
    } else {
      SmallestMajorityAtBound(n, k-1);
      assert SmallestMajorityAt(n, k) == SmallestMajority(n);
    }
  }

  // lemma Test3(n: nat)
  //   ensures SmallestMajorityAt(n, SmallestMajority(n)-1) == SmallestMajorityAt(n, SmallestMajority(n))
  // {
  //   // Test2(n, SmallestMajority(n));
  //   SmallestMajorityAtBound(n, SmallestMajority(n)-1);
  // }

  // lemma Test4(n: nat)
  //   ensures SmallestMajorityAt(n, SmallestMajority(n)) == SmallestMajority(n)
  // {
  // }
   
  lemma SmallestMajorityMinimal(n: nat, k: nat)
    requires Majority(n, k)
    ensures k >= SmallestMajority(n)
  {
    if k > SmallestMajority(n) {
      SmallestMajorityMinimal(n, k-1);
    } else {
      assert k <= SmallestMajority(n);
      SmallestMajorityAtBound(n, k);
    }
  }

  // lemma Test(n: nat, k: nat)
  //   requires Majority(n, k)
  //   ensures SmallestMajority(n) <= k
  // {
  //   reveal SmallestMajorityAt();
  //   if SmallestMajority(n) > k {
  //     assert SmallestMajority(n) == SmallestMajorityAt(n, 0);
  //     assert SmallestMajorityAt(n, 0) != 0;

  //     assert SmallestMajorityAt(n, SmallestMajority(n)) == SmallestMajority(n);
  //     if SmallestMajorityAt(n, SmallestMajority(n)-1) != SmallestMajority(n) {
        
  //       assert false;
  //     }
  //     assert SmallestMajorityAt(n, SmallestMajority(n)-1) == SmallestMajority(n);
   
  //     assert false;

  //     // if SmallestMajority(n) == k + 1 {
  //     //   assert SmallestMajorityAt(n, 0) == k+1;
  //     //   assert SmallestMajorityAt(n, 0) == SmallestMajorityAt(n, 1);
  //     //   assert false;
  //     // } else {
  //     //   assert false;
  //     // }
  //   }
  // }

  // lemma SmallestMajorityAtRange(n: nat, k: nat, k': nat)
  //   requires k' < SmallestMajorityAt(n, k)
  //   requires k <= k'
  //   ensures !Majority(n, k')
  // {
  //   // var k0 := SmallestMajorityAt(n, k);
  //   // assert Majority(n, k0);
  //   // assert k' < k0;

  //   // if Majority(n, k') {
  //   //   reveal SmallestMajorityAt();
  //   //   if n == 0 {
  //   //     assert false;
  //   //   } else {
  //   //     if k' < SmallestMajorityAt(n-1, k) {
  //   //       SmallestMajorityAtRange(n-1, k, k');
  //   //       assert false;
  //   //     } else {
  //   //       assert k' >= SmallestMajorityAt(n-1, k);
  //   //       assert false;
  //   //     }
  //   //   }
  //   // }
  // }

  // lemma MinimalSmallestMajorityAt(n: nat, k': nat)
  //   requires k' < SmallestMajorityAt(n, 0)
  //   ensures !Majority(n, k')
  //   decreases if k' > n then 0 else n - k'
  // {
  //   var k := SmallestMajorityAt(n, 0);
  //   assert Majority(n, k);
  //   assert k' < k;

  //   if Majority(n, k') {
  //     assert false;
  //   }

  //   // reveal SmallestMajorityAt();
  //   // if k' > n {
  //   //   assert Majority(n, k');
  //   //   assert false;
  //   // } else if k' == 0 {
  //   //   assert !Majority(n, k');
  //   // } else {
  //   //   MinimalSmallestMajorityAt(n, k'+1);
  //   //   assert !Majority(n, k');
  //   // }
  // }

}

module Partition {
  type T = seq<bool>

  function {:opaque} Count(part: T) : (count: nat)
    ensures count <= |part|
  {
    if |part| == 0 then
      0
    else
      var first := if part[0] then 1 else 0;
      first + Count(part[1..])
  }

  lemma Set(part: T, i: nat)
    ensures i < |part| && !part[i] ==> Count(part) + 1 == Count(part[i := true])
    ensures i < |part| && part[i] ==> Count(part) == Count(part[i := false]) + 1
  {
    if i < |part| {
      reveal Count();
      if i > 0 {
        Set(part[1..], i-1);
      }
    }
  }

  lemma Count1(part: T)
    ensures Count(part) > 0 <==> exists i: nat | i < |part| :: part[i]
  { 
    reveal Count();

    if Count(part) > 0 {
      assert part[0] || !part[0];
      if !part[0] {
        assert Count(part[1..]) > 0;
        Count1(part[1..]);
        var j: nat :| j < |part[1..]| && part[1..][j];
        assert part[j+1];
      }
    }
    if exists i: nat | i < |part| :: part[i] {
      var i: nat :| i < |part| && part[i];
      if i == 0 {
        assert Count(part) > 0;
      } else {
        assert Count(part[1..]) > 0;
      }
    }
  }

  function {:opaque} AllN(n: nat) : (all: T)
    ensures |all| == n
  {
    seq(n, (i: nat) => true)
  }

  lemma CountAll(part: T)
    ensures part == AllN(|part|) <==> Count(part) == |part|
  {
    reveal Count();
    reveal AllN();
  }

  predicate Sub(part1: T, part2: T) {
    && |part1| == |part2|
    && SubOver(part1, part2)
  }

  predicate {:opaque} SubOver(part1: T, part2: T) {
    && |part1| == |part2|
    && (forall i: nat | i < |part1| && part1[i] :: part2[i])
  }

  lemma SubRefl(part: T)
    ensures Sub(part, part)
  {
    reveal SubOver();
  }
    
  lemma SubAllN(part: T)
    ensures Sub(part, AllN(|part|))
  {
    reveal SubOver();
    reveal AllN();
  }

  lemma LessEq(part1: T, part2: T)
    requires Sub(part1, part2)
    ensures Count(part1) <= Count(part2)
  {
    reveal SubOver();
    reveal Count();
    if |part1| > 0 {
      LessEq(part1[1..], part2[1..]);
    }
  }

  lemma Less(part1: T, part2: T)
    requires Sub(part1, part2)
    requires part1 != part2
    ensures Count(part1) < Count(part2)
  {
    reveal SubOver();
    reveal Count();
    if |part1| > 0 {
      if part1[1..] != part2[1..] {
        Less(part1[1..], part2[1..]);
      }
    }
  }

  function {:opaque} Compl(partsub: T, part: T) : (compl: T)
    ensures Sub(partsub, part) ==> |compl| == |part|
  {
    if Sub(partsub, part) then
      seq(|part|, (i: nat) requires i < |part| => !partsub[i] && part[i])
    else
      []
  }

  lemma Negate(partsub: T, part: T)
    requires Sub(partsub, part)
    ensures Sub(Compl(partsub, part), part)
    ensures Count(partsub) + Count(Compl(partsub, part)) == Count(part)
  {
    reveal Compl();
    reveal Count();
    reveal SubOver();
    if |part| > 0 {
      assert (!partsub[0] && part[0]) == Compl(partsub, part)[0];
      Negate(partsub[1..], part[1..]);
      assert Compl(partsub, part)[1..] == Compl(partsub[1..], part[1..]);
    }
  }

  function {:opaque} NoneN(n: nat) : (none: T)
    ensures |none| == n
  {
    seq(n, (i: nat) => false)
  }

  lemma ComplSelf(part: T)
    ensures NoneN(|part|) == Compl(part, part)
  {
    reveal NoneN();
    reveal Compl();
    SubRefl(part);
  }

  lemma CountNone(part: T)
    ensures part == NoneN(|part|) <==> Count(part) == 0
  {
    reveal NoneN();
    reveal Count();
  }

  function {:opaque} And(part1: T, part2: T) : (part: T)
    ensures |part1| == |part2| ==> |part| == |part1|
    ensures |part1| == |part2| ==> Sub(part, part1)
    ensures |part1| == |part2| ==> Sub(part, part2)
  {
    reveal SubOver();
    if |part1| == |part2| then
      seq(|part1|, (i: nat) requires i < |part1| => part1[i] && part2[i])
    else
      []
  }

  lemma AndSub(part1: T, part2: T)
    requires |part1| == |part2|
    ensures Sub(And(part1, part2), part1)
    ensures Sub(And(part1, part2), part2)
  {
    reveal And();
    reveal SubOver();
  }

  lemma Multiply(part1: T, part2: T, part: T)
    requires Sub(part1, part)
    requires Sub(part2, part)
    ensures Sub(And(part1, part2), part)
    ensures Sub(And(Compl(part1, part), Compl(part2, part)), part)
    ensures Count(part1) == Count(And(part1, part2)) + Count(Compl(And(part1, part2), part1))
    ensures Count(part2) == Count(And(part1, part2)) + Count(Compl(And(part1, part2), part2))
    ensures Count(part) == Count(And(part1, part2)) + Count(And(Compl(part1, part), Compl(part2, part))) + Count(Compl(And(part1, part2), part1)) + Count(Compl(And(part1, part2), part2))
  {
    reveal SubOver();
    reveal And();
    reveal Compl();

    var partp := And(part1, part2);

    Negate(part1, part);
    Negate(partp, part1);
    Negate(partp, part2);
    Negate(And(Compl(part1, part), Compl(part2, part)), Compl(part1, part));

    assert Compl(And(Compl(part1, part), Compl(part2, part)), Compl(part1, part)) == Compl(partp, part2);
  }

  // lemma ComplAllNoneN(n: nat)
  //   ensures NoneN(n) == Compl(AllN(n), AllN(n))
  // {
  //   ComplSelf(AllN(n));
  // }
}

// module Partition {
//   import Fn = Function
//   import Seq
//   // import Set

//   datatype T =
//     | T0
//     | T(pred: nat -> bool, of: T)

//   type Size = T -> nat
//   type Pick = T -> nat

//   datatype Measure = Measure(size: Size, pick: Pick, sel: T)

//   function Compute(mu: Measure) : nat {
//     mu.size(mu.sel)
//   }

//   function Sub(pred: nat -> bool, mu: Measure) : Measure
//     ensures SizeOk(mu.size, mu.pick) ==> SizeDecomposition(mu.size, mu.sel, pred)
//   {
//     reveal SizeOk();
//     Measure(mu.size, mu.pick, T(pred, mu.sel))
//   }

//   predicate {:opaque} Eval(part: T, k: nat) {
//     part.T? ==> part.pred(k) && Eval(part.of, k)
//   }

//   function Compile(part: T) : nat -> bool {
//     (k: nat) => Eval(part, k)
//   }

//   ghost predicate SizeLessEq(size: Size) {
//     forall part, pred :: size(T(pred, part)) <= size(part)
//   }

//   predicate SizeDecomposition(size: Size, part: T, pred: nat -> bool) {
//     size(T(pred, part)) + size(T(Fn.Not(pred), part)) == size(part)
//   }

//   ghost predicate SizeComplement(size: Size) {
//     forall part, pred :: SizeDecomposition(size, part, pred)
//   }

//   ghost predicate SizeAnd(size: Size) {
//     forall part, pred1, pred2 :: size(T(pred2, T(pred1, part))) == size(T(Fn.And(pred1, pred2), part))
//   }

//   ghost predicate SizeIncl(size: Size) {
//     forall part1, part2 {:trigger Fn.Implies(Compile(part1), Compile(part2))} :: Fn.Implies(Compile(part1), Compile(part2)) ==> size(part1) <= size(part2)
//   }

//   ghost predicate SizePick(size: Size, pick: Pick) {
//     forall part {:trigger Compile(part)(pick(part))} :: size(part) > 0 ==> Compile(part)(pick(part))
//   }

//   // ghost predicate SizeIntersect(size: Size) {
//   //   forall part1, part2 :: 

//   // ghost predicate SizeOkFor(size: Size, pick: Pick, part: T, part2: T, pred: nat -> bool, pred2: nat -> bool) {
//   //   && SizeLessEq(size, part, pred)
//   //   && SizeComplement(size, part, pred)
//   //   && SizeAnd(size, part, pred, pred2)
//   //   && SizeIncl(size, part, part2)
//   //   && SizePick(size, pick, part)
//   // }

//   lemma SizeCompare(size: Size, pick: Pick, part1: T, part2: T)
//     requires SizeOk(size, pick)
//     requires Fn.Implies(Compile(part1), Compile(part2))
//     ensures size(part1) <= size(part2)
//   {
//     reveal SizeOk();
//   }

//   ghost predicate SizeInclMeasure(size: Size, pick: Pick) {
//     forall part1, part2 {:trigger Fn.Implies(Compile(part1), Compile(part2))} :: Fn.Implies(Compile(part1), Compile(part2)) ==> Compute(Measure(size, pick, part1)) <= Compute(Measure(size, pick, part2))
//   }

//   lemma AutoSizeIncl(size: Size, pick: Pick)
//     requires SizeOk(size, pick)
//     ensures SizeInclMeasure(size, pick)
//   {
//     reveal SizeOk();
//   }

//   // lemma AutoSizeIncl(size: Size, pick: Pick)
//   //   requires SizeOk(size, pick)
//   //   ensures SizeIncl(size)
//   // {
//   //   reveal SizeOk();
//   // }

//   ghost predicate {:opaque} SizeOk(size: Size, pick: Pick) {
//     && SizeComplement(size)
//     && SizeIncl(size)
//     // && SizeLessEq(size)
//     // && SizeAnd(size)
//     // && SizePick(size, pick)

//     // && (forall part :: SizePick(size, pick, part))
//     // && (forall part, pred :: SizeComplement(size, part, pred))
//     // && (forall part, pred1, pred2 :: SizeAnd(size, part, pred1, pred2))
//     // && (forall part1, part2 :: SizeIncl(size, part1, part2))
//     // forall part, part2, pred, pred2 :: SizeOkFor(size, pick, part, part2, pred, pred2)
//   }

//   // function {:opaque} ForSet(xs: set<nat>, part: T) : set<nat> {
//   //   Set.Filter(Compile(part), xs)
//   //   // set k | k in xs && Compile(part)(k)
//   // }

//   // function SetSize(xs: set<nat>) : T -> nat {
//   //   (part: T) => |ForSet(xs, part)|
//   // }

//   // ghost function SetPick(xs: set<nat>) : T -> nat {
//   //   (part: T) => if ForSet(xs, part) == {} then 0 else Set.Pick(ForSet(xs, part))
//   // }

//   // lemma ForSetFilter(xs: set<nat>, part: T, pred: nat -> bool)
//   //   ensures ForSet(xs, T(pred, part)) == Set.Filter(pred, ForSet(xs, part))
//   // {
//   //   reveal ForSet();
//   //   reveal Eval();
//   //   forall x
//   //     ensures x in ForSet(xs, T(pred, part)) <==> x in Set.Filter(pred, ForSet(xs, part))
//   //   {
//   //     assert ForSet(xs, T(pred, part)) == Set.Filter(Compile(T(pred, part)), xs);
//   //     Set.FilterProp(pred, ForSet(xs, part), x);
//   //     Set.FilterProp(Compile(T(pred, part)), xs, x);
//   //     Set.FilterProp(Compile(part), xs, x);
//   //   }
//   // }

//   // lemma ForSetAnd(xs: set<nat>, part: T, pred: nat -> bool, pred2: nat -> bool)
//   //   ensures Set.Filter(Compile(T(Fn.And(pred, pred2), part)), xs) == Set.Filter(Compile(T(pred2, T(pred, part))), xs)
//   // {
//   //   forall x
//   //     ensures x in Set.Filter(Compile(T(Fn.And(pred, pred2), part)), xs) <==> x in Set.Filter(Compile(T(pred2, T(pred, part))), xs)
//   //   {
//   //     reveal Eval();
//   //     Set.FilterProp(Compile(T(Fn.And(pred, pred2), part)), xs, x);
//   //     Set.FilterProp(Compile(T(pred2, T(pred, part))), xs, x);
//   //     assert Eval(T(Fn.And(pred, pred2), part), x) == Eval(T(pred2, T(pred, part)), x);
//   //   }
//   // }

//   // lemma ForSetOk(xs: set<nat>)
//   //   ensures SizeOk(SetSize(xs), SetPick(xs))
//   // {
//   //   var size := SetSize(xs);
//   //   var pick := SetPick(xs);
//   //   forall part
//   //     ensures size(part) > 0 ==> Compile(part)(pick(part))
//   //   {
//   //     reveal Set.Filter();
//   //     reveal ForSet();
//   //   }

//   //   forall part, pred
//   //     ensures size(T(pred, part)) <= size(part)
//   //     ensures size(T(pred, part)) + size(T(Fn.Not(pred), part)) == size(part)
//   //   {
//   //     Set.SizeLessEq(ForSet(xs, T(pred, part)), ForSet(xs, part));

//   //     Set.FilterPartition(pred, ForSet(xs, part));
//   //     ForSetFilter(xs, part, pred);
//   //     ForSetFilter(xs, part, Fn.Not(pred));
//   //   }

//   //   forall part, pred1, pred2
//   //     ensures size(T(pred2, T(pred1, part))) == size(T(Fn.And(pred1, pred2), part))
//   //   {
//   //     reveal ForSet();
//   //     ForSetAnd(xs, part, pred1, pred2);
//   //   }

//   //   forall part1, part2
//   //     ensures Fn.Implies(Compile(part1), Compile(part2)) ==> size(part1) <= size(part2)
//   //   {
//   //     reveal ForSet();
//   //     if Fn.Implies(Compile(part1), Compile(part2)) {
//   //       Set.FilterImplies(Compile(part1), Compile(part2), xs);
//   //       Set.SizeLessEq(ForSet(xs, part1), ForSet(xs, part2));
//   //     }
//   //   }

//   //   reveal SizeOk();
//   // }

//   ghost function {:opaque} SetN(k: nat) : (res: (Size, Pick))
//     ensures var (size, pick) := res; SizeOk(size, pick)
//   // {
//   //   var ids := Seq.Set(Seq.N(k));
//   //   var size := SetSize(ids);
//   //   var pick := SetPick(ids);
//   //   ForSetOk(ids);
//   //   (size, pick)
//   // }


//   // ////////////////

//   // // lemma Incl(part1: T, part2: T) {
//   // // }

//   // // datatype Selector<!Value> =
//   // //   | Unit(pred: Value -> bool)
//   // //   | And(sel1: Selector, sel2: Selector)
//   // //   // | Implies(sel1: Selector, sel2: Selector)

//   // // predicate Eval<Value>(sel: Selector, x: Value) {
//   // //   if sel.Unit? then
//   // //     sel.pred(x)
//   // //   else if sel.And? then
//   // //     Eval(sel.sel1, x) && Eval(sel.sel2, x)
//   // //   else
//   // //     assert false;
//   // //     false
//   // // }

//   // // predicate Ok(sel: Selector) {
//   // //   if sel.Unit? then
//   // //     true
//   // //   else if sel.And? then
//   // //     true
//   // //   else
//   // //     forall 

//   // // datatype T<!Value> =
//   // //   | T
//   // //   | Select(pred: Value -> bool)

//   // // function {:opaque} Eval(sel: T, xs: set) : set {
//   // //   if sel.T? then
//   // //     xs
//   // //   else if sel.Select? then
//   // //     set x | x in xs && sel.pred(x)
//   // // }


//   // // datatype Selector<!T> =
//   // //   | Unit
//   // //   | Keep(of: Selector, pred: T -> bool)
//   // //   | Drop(of: Selector, pred: T -> bool)

//   // // function {:opaque} Eval(sel: Selector, xs: set) : set {
//   // //   if sel.Unit? then
//   // //     xs
//   // //   else if sel.Keep? then
//   // //     set x | x in Eval(sel.of, xs) && sel.pred(x)
//   // //   else
//   // //     assert sel.Drop?;
//   // //     set x | x in Eval(sel.of, xs) && !sel.pred(x)
//   // // }
  

//   // // datatype Subset<!T> = Subset(pred1: T -> bool, pred2: T -> bool)

//   // // datatype Fact<!T> =
//   // //   | Set(xs: set)
//   // //   | FilterTrue(of: Fact, pred: T -> bool)
//   // //   | FilterFalse(of: Fact, pred: T -> bool)
//   // //   // | Implies(of: Fact, pred: T -> bool)

//   // // function Items(fact: Fact) : set {
//   // //   if fact.Set? then
//   // //     fact.xs
//   // //   else if fact.FilterTrue? then
//   // //     set x | x in Items(fact.of) && fact.pred(x)
//   // //   else
//   // //     assert fact.FilterFalse?;
//   // //     set x | x in Items(fact.of) && !fact.pred(x)
//   // //   // else
//   // //   //   assert fact.Implies?;
//   // // }

//   // // datatype 

//   // // predicate LowerBound(fact: Fact) {
//   // //   if fact.Set? then
//   // //     |xs|
//   // //   else if fact.FilterTrue? then
//   // //     0
//   // //   else if 
//   // // }
// }
