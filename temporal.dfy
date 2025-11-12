include "std.dfy"

module Trace {
  import Function

  datatype T<State> = T(states: nat -> State, offset: nat)

  function Shift(trace: T, k: nat) : T {
    trace.(offset := trace.offset + k)
  }

  function At<State>(trace: T, k: nat) : State {
    trace.states(trace.offset + k)
  }

  function Functor<Domain, Codomain>(fn: Domain -> Codomain) : T<Domain> -> T<Codomain> {
    arg => Map(fn, arg)
  }

  function Map<Domain, Codomain>(fn: Domain -> Codomain, trace: T<Domain>) : T<Codomain> {
    T(states := Function.Compose(trace.states, fn), offset := trace.offset)
  }

  function Zip<LState, RState>(ltrace: T<LState>, rtrace: T<RState>) : T<(LState, RState)> {
    var states := (k: nat) => (At(ltrace, k), At(rtrace, k));
    T(states, 0)
  }
}

module BaseTemporal {
  import Function
  import Trace

  datatype T<!State> =
    | T(prop: Function.Property)
    | T2(prop2: Function.Property<(State, State)>)
    | Always(temp: T)
    | Eventually(temp: T)
    // | And(ltemp: T, rtemp: T)
  
  ghost function {:opaque} Property(temp: T) : Function.Property<Trace.T> {
    (trace: Trace.T) =>
      if temp.T? then
        temp.prop(Trace.At(trace, 0))
      else if temp.T2? then
        temp.prop2((Trace.At(trace, 0), Trace.At(trace, 1)))
      else if temp.Always? then
        forall k :: Property(temp.temp)(Trace.Shift(trace, k))
      else if temp.Eventually? then
        exists k :: Property(temp.temp)(Trace.Shift(trace, k))
      // else if temp.And? then
      //   Property(temp.ltemp)(trace) && Property(temp.rtemp)(trace)
      else
        assert false;
        true
  }

  ghost function Index(temp: T, trace: Trace.T) : (k: nat)
    requires Property(Eventually(temp))(trace)
    ensures Property(temp)(Trace.Shift(trace, k))
  {
    reveal Property();
    var k' :| Property(temp)(Trace.Shift(trace, k'));
    k'
  }

  ghost function Cofunctor<Domain, Codomain>(fn: Domain -> Codomain) : T<Codomain> -> T<Domain> {
    arg => Map(fn, arg)
  }

  lemma Variance<Domain, Codomain>(fn: Domain -> Codomain, temp: T<Codomain>, tr: Trace.T<Domain>)
    ensures Property(Cofunctor(fn)(temp))(tr) == Property(temp)(Trace.Functor(fn)(tr))
  {
    reveal Property();
    reveal Map();

    if temp.Always? {
      forall k:nat
        ensures Property(Cofunctor(fn)(temp.temp))(Trace.Shift(tr, k)) == Property(temp.temp)(Trace.Shift(Trace.Functor(fn)(tr), k))
      {
        Variance(fn, temp.temp, Trace.Shift(tr, k));
      }
    } else if temp.Eventually? {
      if Property(Cofunctor(fn)(temp))(tr) {
        var k:nat :| Property(Cofunctor(fn)(temp.temp))(Trace.Shift(tr, k));
        Variance(fn, temp.temp, Trace.Shift(tr, k));
        assert Property(temp.temp)(Trace.Shift(Trace.Functor(fn)(tr), k));
      }
      if Property(temp)(Trace.Functor(fn)(tr)) {
        var k:nat :| Property(temp.temp)(Trace.Shift(Trace.Functor(fn)(tr), k));
        Variance(fn, temp.temp, Trace.Shift(tr, k));
        assert Property(Cofunctor(fn)(temp.temp))(Trace.Shift(tr, k));
      }
    }
  }

  ghost function {:opaque} Map<Concrete, Abstract>(fn: Concrete -> Abstract, temp: T<Abstract>) : T<Concrete> {
    if temp.T? then
      T(Function.Compose(fn, temp.prop))
    else if temp.T2? then
      T2(Function.Compose(Function.Pair(fn), temp.prop2))
    else if temp.Always? then
      Always(Map(fn, temp.temp))
    else
      assert temp.Eventually?;
      Eventually(Map(fn, temp.temp))
    // else
    //   assert temp.And?;
    //   And(Map(fn, temp.ltemp), Map(fn, temp.rtemp))
  }
}

module QuantifiedTemporal {
  import Function
  import Trace
  import Base = BaseTemporal

  datatype T<!State, !Carrier> =
    | Embed(temp: Base.T)
    | ForAll(pretemp: Carrier -> Base.T)
  
  ghost function {:opaque} Property<State, Carrier(!new)>(temp: T) : Function.Property<Trace.T> {
    (trace: Trace.T) =>
      if temp.Embed? then
        Base.Property(temp.temp)(trace)
      else if temp.ForAll? then
        forall elem :: Base.Property(temp.pretemp(elem))(trace)
      else
        assert false;
        true
  }

  ghost function Cofunctor<Domain, Codomain, Carrier>(fn: Domain -> Codomain) : T<Codomain, Carrier> -> T<Domain, Carrier> {
    arg => Map(fn, arg)
  }

  ghost function Map<Concrete, Abstract, Carrier>(fn: Concrete -> Abstract, temp: T<Abstract, Carrier>) : T<Concrete, Carrier> {
    if temp.Embed? then
      Embed(Base.Map(fn, temp.temp))
    else
      ForAll(Function.Compose(temp.pretemp, Base.Cofunctor(fn)))
  }

  // ghost predicate {:opaque} Eval(temp: T, trace: Trace.T) {
  //   if temp.T? then
  //     temp.prop(Trace.At(trace, 0))
  //   else if temp.T2? then
  //     temp.prop2(Trace.At(trace, 0), Trace.At(trace, 1))
  //   else if temp.Always? then
  //     forall k :: Eval(temp.temp, Trace.Shift(trace, k))
  //   else if temp.Eventually? then
  //     exists k :: Eval(temp.temp, Trace.Shift(trace, k))
  //   else if temp.And? then
  //     Eval(temp.ltemp, trace) && Eval(temp.rtemp, trace)
  //   else
  //     assert false;
  //     true
  // }
}
  
  // type T<!State> = Trace.T<State> -> bool

  // ghost function New(prop: Function.Property) : T {
  //   (trace: Trace.T) => prop(Trace.At(trace, 0))
  // }

  // ghost function {:opaque} Always(temp: T) : T {
  //   (trace: Trace.T) => forall k :: temp(Trace.Shift(trace, k))
  // }

  // lemma _Always(temp: T, trace: Trace.T, k: nat)
  //   requires Always(temp)
  //   ensures temp(Trace.Shift(trace, k))
  // {
  //   reveal Always(temp, 

  // ghost function {:opaque} Eventually(temp: T) : T {
  //   (trace: Trace.T) => exists k :: temp(Trace.Shift(trace, k))
  // }

