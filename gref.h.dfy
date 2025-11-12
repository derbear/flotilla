include "std.dfy"
include "api.dfy"
include "net.dfy"
include "net2.dfy"
include "spec.dfy"
include "pbft.dfy"
include "label.dfy"
include "principle.dfy"

include "vref.h.dfy" 
include "pref.h.dfy"

module ConcreteGradecastBase {
  import Net = Network
  import NetA = SimpleNetwork
  import Impl = ByzantineGradecastImplementation
  import Spec = SimpleSpec

  type State<Value(==), Sig(==)> = Net.State<Impl.Node<Value, Sig>, Impl.Message<Value, Sig>>
  type Transition<Value(==), Sig(==)> = Net.Transition<Impl.Message<Value, Sig>, Impl.Argument<Value, Sig>, Sig>
  type Task<Value(==), Sig> = Net.Task<Impl.Message<Value, Sig>>

  type T<!Value(==), !Sig(==)> = NetA.T<Impl.Node<Value, Sig>, Impl.Message<Value, Sig>, Impl.Argument<Value, Sig>, Sig>

  ghost function New<Value(!new), Sig(!new,00)>(sign: Net.Signer<Impl.Message<Value, Sig>, Sig>, delay: nat, leader0: nat, duration0: nat) : T {
    NetA.New(delay, sign, Impl.Program(leader0, duration0))
  }

  lemma TypeCheck<Value(!new), Sig(!new,00)>(sign: Net.Signer<Impl.Message<Value, Sig>, Sig>, delay: nat, leader0: nat, duration0: nat) {
    var spec := New(sign, delay, leader0, duration0);
    var check: Spec.T<State, Transition, Task> := spec;
  }
}

module ConcreteGradecast {
  import Physical = ConcreteGradecastBase
  import Impl = ByzantineGradecastImplementation
  import ImplRight = ByzantineGradedVoterImplementation

  import Fn = Function
  import Option

  import Spec = SimpleSpec
  import Decor = Decoration
  import Inductive = SimpleInductive

  import API
  import Net = Network
  import NetD = DecoratedNetwork

  import Monolith = DecoratedNet2Monolith
  import Left = ConcreteProposal
  import Right = ConcreteVoterPoll

  type Node<Value(==), Sig> = Impl.Node<Value, Sig>
  type Message<Value(==), Sig> = Impl.Message<Value, Sig>
  type Argument<Value(==), Sig> = Impl.Argument<Value, Sig>
  type Interface<Value> = Impl.Metadata
  
  type State<Value(==), Sig(==)> = Net.State<Node, Message<Value, Sig>>
  type Task<Value(==), Sig> = Net.Task<Message<Value, Sig>>

  type Signer<!Value(==), !Sig> = Net.Signer<Message<Value, Sig>, Sig>

  datatype Transition<Value, Sig> =
    | Stabilize
    | Tick
    | Noop(dest: nat)
    | Fault(dest: nat, tx: API.Transmit<Message<Value, Sig>>)
    | Call(dest: nat, arg: Argument<Value, Sig>, meta: Option.T<Interface>)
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

  ghost function Relabel<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, leader0: nat, duration0: nat) : (Physical.State, Physical.Transition) -> Transition {
    (st: Physical.State, trans: Physical.Transition) =>
      var st' := Physical.New(sign, delay, leader0, duration0).next(st, trans);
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
            Call(trans.dest, trans.l.arg, meta)
          else if trans.l.Timeout? then
            Timeout(trans.dest, trans.l.time, meta)
          else
            assert trans.l.Message?;
            Message(trans.dest, trans.l.created, trans.l.src, trans.l.msg, trans.l.presig, meta)
  }

  type T<!Value(==), !Sig> = Spec.T<State, Transition, Task>

  ghost function Decoration<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, leader0: nat, duration0: nat) : Decor.Refinement<Physical.State, Physical.Transition, Transition> {
    Decor.Refinement(relabel := Relabel(sign, delay, leader0, duration0), base := Base)
  }

  ghost function Labeler<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, leader0: nat, duration0: nat) : NetD.Labeler<Impl.Node<Value, Sig>, Message<Value, Sig>, Argument<Value, Sig>, Sig, Transition, Interface> {
    NetD.Labeler(
      decor := Decoration(sign, delay, leader0, duration0),
      interface := Impl.NodeInfo,
      localize := Localize)
  }

  ghost function New<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, leader0: nat, duration0: nat) : T {
    NetD.Spec(sign, Physical.New(sign, delay, leader0, duration0), Labeler(sign, delay, leader0, duration0))
  }

  ghost function Decorated<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, leader0: nat, duration0: nat) : T {
    Decor.Spec(Labeler(sign, delay, leader0, duration0).decor, Physical.New(sign, delay, leader0, duration0))
  }

  type Transition2<Value, Sig> = (Transition, (Left.Transition<Value, Sig>, Right.Transition2<Option.T<Value>, Sig>))

  type Labeler2<!Value(==), !Sig(==)> = Monolith.Labeler<
    Left.Node<Value, Sig>, Right.Node<Option.T<Value>, Sig>,
    Left.Message<Value, Sig>, Right.Message<Option.T<Value>, Sig>,
    Argument, Left.Argument<Value, Sig>, Right.Argument<Option.T<Value>, Sig>,
    Sig,
    Transition, Left.Transition<Value, Sig>, Right.Transition2<Option.T<Value>, Sig>,
    Interface, Left.Interface<Value>, Right.Interface<Option.T<Value>, Sig>>

  ghost function DecomposeLabeler<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, leader0: nat, duration0: nat) : Labeler2 {
    var lblr := Monolith.Embed(Monolith.Sign1(sign), ImplRight.Coupling<Option.T<Value>, Sig>(duration0), Right.DecomposeLabeler(Monolith.Sign1(sign), delay, duration0));
    Monolith.Labeler(
      v := Labeler(sign, delay, leader0, duration0),
      0 := Left.Labeler(Monolith.Sign0(sign), delay, leader0),
      1 := lblr)
  }

  ghost function Composite<Value(!new), Sig(!new,00)>(sign: Signer, delay: nat, leader0: nat, duration0: nat) : Monolith.SpecT<Transition, Left.Transition<Value, Sig>, Right.Transition2<Option.T<Value>, Sig>, Left.Node<Value, Sig>, Right.Node<Option.T<Value>, Sig>, Left.Message<Value, Sig>, Right.Message<Option.T<Value>, Sig>> {
    Monolith.Decorated(delay, sign, Impl.Coupling(leader0, duration0), DecomposeLabeler(sign, delay, leader0, duration0))
  }

  lemma Decorates<Value(!new), Sig(!new,00), Carrier(!new)>(sign: Signer, delay: nat, leader0: nat, duration0: nat)
    ensures Decor.RefinesT(Decoration(sign, delay, leader0, duration0), Physical.New(sign, delay, leader0, duration0), Fn.Identity<Carrier>)
  {
    reveal NetD.Refines();
    reveal NetD.ConsistentInterface();
    NetD.DecoratesT(sign, Physical.New(sign, delay, leader0, duration0), Labeler(sign, delay, leader0, duration0), Fn.Identity<Carrier>);
  }

  lemma Refines<Value(!new), Sig(!new,00), Carrier(!new)>(sign: Signer, delay: nat, leader0: nat, duration0: nat)
    ensures Inductive.Refines(
      Inductive.IdentityRefinementT(Fn.Identity<Carrier>),
      Decorated(sign, delay, leader0, duration0),
      New(sign, delay, leader0, duration0))
  {
    reveal NetD.Refines();
    reveal NetD.ConsistentInterface();
    NetD.SoundnessT(sign, Physical.New(sign, delay, leader0, duration0), Labeler(sign, delay, leader0, duration0), Fn.Identity<Carrier>);
  }
}

module GradecastAgreement {
  import Option

  import Spec = SimpleSpec

  datatype Node<Value> = Node(commit: bool, next: Option.T<bool>)

  datatype State<Value> = State(val: Option.T, nocommit: bool, noabort: bool, ecommit: bool, eabort: bool, nodes: seq<Option.T<Node>>)

  predicate Honest(st: State, i: nat) {
    && i < |st.nodes|
    && st.nodes[i].Some?
  }

  ghost predicate Init(st: State) {
    && st.val.None?
    && !st.nocommit
    && !st.noabort
    && !st.ecommit
    && !st.eabort
    && (forall i: nat | Honest(st, i) :: !st.nodes[i].v.commit && st.nodes[i].v.next.None?)
  }

  datatype Transition<Value> =
    | Noop
    | Set(v: Value)
    | NoCommit
    | NoAbort
    | Commit(id: nat)
    | Retry(id: nat, entry: bool, nocommit: bool)

  function Next(st: State, trans: Transition) : State {
    if trans.Set? then
      if st.val.None? then
        st.(val := Option.Some(trans.v))
      else
        st
    else if trans.NoCommit? then
      if !st.ecommit && !st.noabort then
        st.(nocommit := true)
      else
        st
    else if trans.NoAbort? then
      if !st.eabort && !st.nocommit then
        st.(noabort := true)
      else
        st
    else if trans.Commit? then
      if Honest(st, trans.id) then
        var node := st.nodes[trans.id].v;
        if !st.nocommit && !st.eabort then
          var node' := node.(commit := true);
          var nodes := st.nodes[trans.id := Option.Some(node')];
          st.(ecommit := true, noabort := true, nodes := nodes)
        else
          st
      else
        st
    else if trans.Retry? then
      if Honest(st, trans.id) then
        var node := st.nodes[trans.id].v;

        var nocommit := if (!st.ecommit && !st.noabort) then st.nocommit || trans.nocommit else st.nocommit;
        if trans.entry then
          if st.val.Some? && node.next.None? then
            var node' := node.(next := Option.Some(true));
            var nodes := st.nodes[trans.id := Option.Some(node')];
            st.(nodes := nodes, nocommit := nocommit)
          else if st.val.Some? then
            st.(nocommit := nocommit)
          else
            st
        else 
          if !st.noabort && !st.ecommit then
            if node.next.None? then
              var node' := node.(next := Option.Some(false));
              var nodes := st.nodes[trans.id := Option.Some(node')];
              st.(nodes := nodes, nocommit := true, eabort := true)
            else
              st.(nocommit := nocommit)
          else
            st
      else
        st
    else
      assert trans.Noop?;
      st
  }

  ghost predicate Invar(st: State, trans: Transition) {
    true
  }

  type Task = ()

  ghost predicate Fair(task: Task, st: State, trans: Transition) {
    true
  }

  type T<!Value> = Spec.T<State, Transition, Task>

  ghost function New() : T {
    Spec.T(init := Init, next := Next, invar := Invar, fair := Fair)
  }
}

// module RefineGradecastCheckAgremeent {
//   import Fn = Function
//   import Option

//   import Concrete = GradecastQuorum
//   import Abstract = GradecastAgreement

//   import Order
//   import Inductive = SimpleInductive
//   import Abstraction = SimpleSpecAbstraction

//   function {:opaque} InterpretNodes(nodes: seq<Option.T<Concrete.Node>>) : seq<Option.T<Abstract.Node>> {
//     seq(|nodes|, (i: nat) requires i < |nodes| => if nodes[i].Some? then Option.Some(Abstract.Node(nodes[i].v.commit, nodes[i].v.next)) else Option.None)
//   }

//   ghost function InterpretState(st: Concrete.State) : Abstract.State {
//     Abstract.State(
//       val := st.reg,
//       nocommit := st.commitmutex.Some? && !st.commitmutex.v,
//       noabort := st.commitmutex.Some? && st.commitmutex.v,
//       ecommit := exists i: nat :: Concrete.Honest(st, i) && st.nodes[i].v.commit,
//       eabort := exists i: nat :: Concrete.Honest(st, i) && st.nodes[i].v.next.Some? && !st.nodes[i].v.next.v,
//       nodes := InterpretNodes(st.nodes))
//   }

//   function InterpretTransition(trans: Concrete.Transition) : Abstract.Transition {
//     if trans.Noop? then
//       Abstract.Noop
//     else if trans.Stabilize? then
//       Abstract.Noop
//     else if trans.Tick? then
//       Abstract.Noop
//     else if trans.Start? then
//       Abstract.Noop
//     else if trans.Advance? then
//       Abstract.Noop
//     else if trans.Extend? then
//       Abstract.Noop
//     else if trans.Set? then
//       Abstract.Set(trans.v)
//     else if trans.Lock? then
//       if trans.commit.Some? then
//         Abstract.NoAbort
//       else
//         Abstract.NoCommit
//     else if trans.Terminate? then
//       Abstract.Commit(trans.id)
//     else if trans.Restart? then
//       Abstract.Retry(trans.id, trans.next.Some?, trans.failq)
//     else
//       assert false;
//       Abstract.Noop
//   }

//   ghost predicate {:opaque} AllUncommitted(st: Concrete.State) {
//     forall i: nat | Concrete.Honest(st, i) :: !st.nodes[i].v.commit
//   }

//   ghost predicate {:opaque} NoAborted(st: Concrete.State) {
//     forall i: nat | Concrete.Honest(st, i) && st.nodes[i].v.next.Some? :: st.nodes[i].v.next.v
//   }

//   ghost predicate Invar(st: Concrete.State) {
//     && (st.reg.None? ==> AllUncommitted(st))
//     && (st.commitmutex.None? ==> AllUncommitted(st))
//     && (st.commitmutex.None? ==> NoAborted(st))
//     && (st.commitmutex.Some? && st.commitmutex.v ==> NoAborted(st))
//     && (st.commitmutex.Some? && !st.commitmutex.v ==> AllUncommitted(st))
//   }

//   ghost function Measure<Value, Carrier>(
//     less: Order.T<Carrier>,
//     task: Abstract.Task,
//     st: Concrete.State<Value>,
//     trans: Concrete.Transition<Value>,
//     mu: Concrete.Task -> Carrier)
//     : Carrier
//   {
//     mu(Concrete.TickF) // irrelevant
//   }

//   type Refinement<!Value(!new), !Carrier(!new)> = Inductive.Refinement<
//     Concrete.State<Value>,
//     Concrete.Transition<Value>,
//     Concrete.Task,
//     Carrier,
//     Abstract.State<Value>,
//     Abstract.Transition<Value>,
//     Abstract.Task,
//     Carrier>

//   ghost function New<Value(!new), Carrier(!new)>(delay: nat) : Refinement {
//     Inductive.Refinement(
//       lessf := Fn.Identity,
//       interp := Abstraction.T(InterpretState, InterpretTransition),
//       measure := Measure,
//       invar := Invar)
//   }

//   lemma SoundnessNext<Value(!new), Carrier(!new)>(delay: nat, leader0: nat, duration0: nat, st: Concrete.State, st': Concrete.State, trans: Concrete.Transition)
//     requires Concrete.New(delay, leader0, duration0).invar(st, trans)
//     requires New<Value, Carrier>(delay).invar(st)
//     requires st' == Concrete.New(delay, leader0, duration0).next(st, trans)
//     ensures New<Value, Carrier>(delay).invar(st')
//   {
//     var ref := New<Value, Carrier>(delay);
//     if st'.reg.None? {
//       assert AllUncommitted(st);
//       reveal AllUncommitted();
//       forall i: nat | Concrete.Honest(st', i)
//         ensures !st'.nodes[i].v.commit
//       {
//         assert !st.nodes[i].v.commit;
//       }
//       assert AllUncommitted(st');
//     }
//     if st'.commitmutex.None? {
//       assert AllUncommitted(st);
//       assert NoAborted(st);
//       reveal AllUncommitted();
//       reveal NoAborted();
//       forall i: nat | Concrete.Honest(st', i)
//         ensures !st'.nodes[i].v.commit
//       {
//         assert !st.nodes[i].v.commit;
//       }
//       assert AllUncommitted(st');
//       assert NoAborted(st');
//     }
//     if st'.commitmutex.Some? && !st'.commitmutex.v {
//       if st.commitmutex.Some? && !st.commitmutex.v {
//         assert AllUncommitted(st);
//         reveal AllUncommitted();
//         assert AllUncommitted(st');
//       } else {
//         reveal AllUncommitted();
//         if st.commitmutex.Some? {
//           assert AllUncommitted(st');
//         } else {
//           reveal AllUncommitted();
//           assert AllUncommitted(st');
//         }
//       }
//       assert AllUncommitted(st');
//     }
//     if st'.commitmutex.Some? && st'.commitmutex.v {
//       if st.commitmutex.Some? && st.commitmutex.v {
//         assert NoAborted(st);
//         reveal NoAborted();
//         assert NoAborted(st');
//       } else {
//         reveal NoAborted();
//         reveal AllUncommitted();
//         assert NoAborted(st');
//       }
//       assert NoAborted(st');
//     }

//     assert Invar(st');
//     assert ref.invar(st');
//   }

//   lemma Soundness<Value(!new), Carrier(!new)>(delay: nat, leader0: nat, duration0: nat)
//     ensures Inductive.Refines(New<Value, Carrier>(delay), Concrete.New(delay, leader0, duration0), Abstract.New())
//   {
//     reveal Inductive.Refines();

//     var ref := New<Value, Carrier>(delay);
//     var cspec := Concrete.New(delay, leader0, duration0);
//     var aspec := Abstract.New();

//     assert (forall less :: Order.WellFounded(less) ==> Order.WellFounded(ref.lessf(less)));

//     forall st
//       ensures Inductive.RefinesInit(Inductive.SafeCore(ref), cspec, aspec, st)
//     {
//       reveal InterpretNodes();
//       reveal NoAborted();
//       reveal AllUncommitted();
//     }

//     forall st, trans
//       ensures Inductive.RefinesLocal(Inductive.SafeCore(ref), cspec, aspec, st, trans)
//     {
//       var st' := cspec.next(st, trans);
//       var ast' := InterpretState(st');
//       var ast := InterpretState(st);
//       var atrans := InterpretTransition(trans);

//       reveal InterpretNodes();

//       if cspec.invar(st, trans) && ref.invar(st) {
//         SoundnessNext<Value, Carrier>(delay, leader0, duration0, st, st', trans);

//         if trans.Restart? {
//           if Concrete.Honest(st, trans.id) {
//             var node := st.nodes[trans.id].v;

//             if trans.failq {
//               assert !ast.noabort;
//               reveal AllUncommitted();
//               assert !ast.ecommit;
//             }

//             if node.next.None? {
//               if st.commitmutex.None? || (st.commitmutex.Some? && st.commitmutex.v) {
//                 assert st'.nodes[trans.id].v.next == Option.Some(true);
//                 assert ast'.nodes[trans.id].v.next == Option.Some(true);
//                 assert st.reg.Some?;
//                 assert trans.next.Some?;

//                 assert atrans.Retry?;
//                 assert atrans.entry;
//                 assert ast.val.Some?;
//                 assert ast.nodes[trans.id].v.next.None?;

//                 assert aspec.next(ast, atrans).nodes[trans.id].v.next == Option.Some(true);
                

//                 assert ast'.noabort == aspec.next(ast, atrans).noabort;

//                 if atrans.nocommit {
//                   assert trans.failq;
//                   assert !ast.ecommit;
//                   assert !ast.noabort;

//                   assert ast'.nocommit;
//                   assert ast'.nocommit == aspec.next(ast, atrans).nocommit;
//                 } else {
//                   assert ast'.nocommit == aspec.next(ast, atrans).nocommit;
//                 }
//                 assert ast'.nodes == aspec.next(ast, atrans).nodes;

//                 reveal NoAborted();

//                 if ast.ecommit {
//                   var i: nat :| Concrete.Honest(st, i) && st.nodes[i].v.commit;
//                   assert Concrete.Honest(st', i) && st'.nodes[i].v.commit;
//                   assert ast'.ecommit;
//                 }
//                 if ast'.ecommit {
//                   assert ast.ecommit;
//                 }
//                 assert ast'.ecommit == ast.ecommit;

//                 assert ast'.ecommit == aspec.next(ast, atrans).ecommit;
//                 assert ast'.eabort == aspec.next(ast, atrans).eabort;

//                 assert ast' == aspec.next(ast, atrans);
//               } else if st.reg.None? {
//                 assert st'.nodes[trans.id].v.next == Option.Some(false);
//                 assert ast'.nodes[trans.id].v.next == Option.Some(false);

//                 reveal AllUncommitted();

//                 assert !ast.noabort;
//                 assert !ast.ecommit;
//                 assert trans.next.None?;

//                 assert aspec.next(ast, atrans).nodes[trans.id].v.next == Option.Some(false);
//                 assert ast'.noabort == aspec.next(ast, atrans).noabort;
//                 assert ast'.nocommit == aspec.next(ast, atrans).nocommit;
//                 assert ast'.nodes == aspec.next(ast, atrans).nodes;
//                 assert ast'.ecommit == aspec.next(ast, atrans).ecommit;

//                 assert Concrete.Honest(st', trans.id) && st'.nodes[trans.id].v.next.Some? && !st'.nodes[trans.id].v.next.v;
//                 assert ast'.eabort;
//                 assert aspec.next(ast, atrans).eabort;
//                 assert ast'.eabort == aspec.next(ast, atrans).eabort;
//                 assert ast' == aspec.next(ast, atrans);
//               } else {
//                 assert st'.nodes[trans.id].v.next == Option.Some(trans.next.Some?);
//                 assert ast'.nodes[trans.id].v.next == Option.Some(trans.next.Some?);

//                 if trans.next.Some? {
//                   assert aspec.next(ast, atrans).nodes[trans.id].v.next == Option.Some(trans.next.Some?);
//                 } else {
//                   reveal AllUncommitted();

//                   assert !ast.noabort;
//                   assert !ast.ecommit;

//                   assert aspec.next(ast, atrans).nodes[trans.id].v.next == Option.Some(trans.next.Some?);
//                 }

//                 assert ast'.noabort == aspec.next(ast, atrans).noabort;
//                 assert ast'.nocommit == aspec.next(ast, atrans).nocommit;
//                 assert ast'.nodes == aspec.next(ast, atrans).nodes;
//                 if ast.ecommit {
//                   var i: nat :| Concrete.Honest(st, i) && st.nodes[i].v.commit;
//                   assert Concrete.Honest(st', i) && st'.nodes[i].v.commit;
//                   assert ast'.ecommit;
//                 }
//                 if ast'.ecommit {
//                   assert ast.ecommit;
//                 }
//                 assert ast'.ecommit == aspec.next(ast, atrans).ecommit;

//                 if trans.next.Some? {
//                   if ast.eabort {
//                     var i: nat :| Concrete.Honest(st, i) && st.nodes[i].v.next.Some? && !st.nodes[i].v.next.v;
//                     assert Concrete.Honest(st', i) && st'.nodes[i].v.next.Some? && !st'.nodes[i].v.next.v;
//                     assert ast'.eabort;
//                   }
//                   if ast'.eabort {
//                     assert ast.eabort;
//                   }
//                   assert ast'.eabort == aspec.next(ast, atrans).eabort;
//                 } else {
//                   assert ast'.eabort == aspec.next(ast, atrans).eabort;
//                 }
//                 assert ast'.eabort == aspec.next(ast, atrans).eabort;
//                 assert ast' == aspec.next(ast, atrans);
//               }
//             } else {
//               if trans.failq {
//                 assert !ast.ecommit;
//                 assert !ast.noabort;
//                 assert ast'.nocommit;
//                 assert aspec.next(ast, atrans).nocommit;
//                 assert ast'.nocommit == aspec.next(ast, atrans).nocommit;
//               } else {
//                 assert ast'.nocommit == aspec.next(ast, atrans).nocommit;
//               }
//               assert ast' == aspec.next(ast, atrans);
//             }
//           } else {
//             assert ast' == aspec.next(ast, atrans);
//           }
//         }

//         if trans.Terminate? {
//           assert st.commitmutex.Some?;
//           assert st.commitmutex.v;
//           if Concrete.Honest(st, trans.id) {
//             assert st'.nodes[trans.id].v.commit;
//             assert ast'.ecommit;
//             assert atrans.Commit?;
//             assert !ast.nocommit;

//             assert NoAborted(st);
//             reveal NoAborted();

//             assert !ast.eabort;
//             assert aspec.next(ast, atrans).ecommit;

//             assert ast'.noabort == aspec.next(ast, atrans).noabort;
//             assert ast'.nocommit == aspec.next(ast, atrans).nocommit;
//             assert ast'.nodes == aspec.next(ast, atrans).nodes;
//             assert ast'.ecommit == aspec.next(ast, atrans).ecommit;
//             assert ast'.eabort == aspec.next(ast, atrans).eabort;
//             assert ast' == aspec.next(ast, atrans);
//           } else {
//             assert ast' == aspec.next(ast, atrans);
//           }
//           assert ast'.noabort == aspec.next(ast, atrans).noabort;
//           assert ast'.nocommit == aspec.next(ast, atrans).nocommit;
//           assert ast'.nodes == aspec.next(ast, atrans).nodes;
//           assert ast'.ecommit == aspec.next(ast, atrans).ecommit;
//           assert ast'.eabort == aspec.next(ast, atrans).eabort;
//           assert ast' == aspec.next(ast, atrans);
//         }

//         if trans.Lock? {
//           if st.commitmutex.None? {
//             if trans.commit.Some? {
//               if st.reg.Some? {
//                 if ast.noabort {
//                   assert ast'.noabort == ast.noabort;
//                   assert ast'.noabort == aspec.next(ast, atrans).noabort;
//                 } else {
//                   if ast.nocommit {
//                     assert ast'.noabort == ast.noabort;
//                     assert ast'.noabort == aspec.next(ast, atrans).noabort;
//                   } else {
//                     assert ast'.noabort;
//                     assert atrans.NoAbort?;
//                     reveal AllUncommitted();
//                     reveal NoAborted();
//                     assert AllUncommitted(st);
//                     assert NoAborted(st);

//                     forall i: nat | i < |st.nodes| && st.nodes[i].Some? && st.nodes[i].v.next.Some?
//                       ensures st.nodes[i].v.next.v
//                     {
//                     }
//                     assert !(exists i: nat :: Concrete.Honest(st, i) && st.nodes[i].v.next.Some? && !st.nodes[i].v.next.v);
//                     assert !ast.eabort;
//                     assert aspec.next(ast, atrans).noabort;
//                     assert ast'.noabort == aspec.next(ast, atrans).noabort;
//                   }
//                 }
//                 assert ast'.noabort == aspec.next(ast, atrans).noabort;
//               } else {
//                 assert false;
//                 assert ast'.noabort == aspec.next(ast, atrans).noabort;
//               }
//             } else {
//               reveal AllUncommitted();
//               assert AllUncommitted(st);
//               forall i: nat | i < |st.nodes| && st.nodes[i].Some?
//                 ensures !st.nodes[i].v.commit
//               {
//               }
//               assert !ast.ecommit;
//               assert ast'.noabort == aspec.next(ast, atrans).noabort;
//             }
//           } else {
//             assert ast' == ast;
//             assert ast'.noabort == aspec.next(ast, atrans).noabort;
//           }
//           assert ast'.noabort == aspec.next(ast, atrans).noabort;
//           assert ast'.nodes == aspec.next(ast, atrans).nodes;
//           assert ast'.ecommit == aspec.next(ast, atrans).ecommit;
//           assert ast'.eabort == aspec.next(ast, atrans).eabort;
//           assert ast' == aspec.next(ast, atrans);
//         }

//         if trans.Noop? {
//           assert ast' == aspec.next(ast, atrans);
//         } else if trans.Tick? {
//           assert ast' == aspec.next(ast, atrans);
//         } else if trans.Stabilize? {
//           assert ast' == aspec.next(ast, atrans);
//         } else if trans.Start? {
//           assert ast' == aspec.next(ast, atrans);
//         } else if trans.Advance? {
//           assert ast' == aspec.next(ast, atrans);
//         } else if trans.Set? {
//           assert ast'.val == aspec.next(ast, atrans).val;
//           assert ast'.nocommit == aspec.next(ast, atrans).nocommit;
//           assert ast'.noabort == aspec.next(ast, atrans).noabort;
//           assert ast'.nodes == aspec.next(ast, atrans).nodes;
//           assert ast'.ecommit == aspec.next(ast, atrans).ecommit;
//           assert ast'.eabort == aspec.next(ast, atrans).eabort;
//           assert ast' == aspec.next(ast, atrans);
//         } else if trans.Lock? {
//           assert ast' == aspec.next(ast, atrans);
//         } else if trans.Terminate? {
//           assert ast' == aspec.next(ast, atrans);
//         } else if trans.Restart? {
//           assert ast' == aspec.next(ast, atrans);
//         }
//         assert ast' == aspec.next(ast, atrans);
//       }
//     }

//     forall less, atask, st, st', trans, trans', mu, mu'
//       ensures Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu')
//     {
//     }
//   }
// }

module GradecastTermination {
  import Option

  import Spec = SimpleSpec

  datatype Leader = 
    | HonestLeader(timely: Option.T<bool>)
    | FaultyLeader

  datatype Node = Node(commit: bool, retry: bool)

  datatype State = State(started: bool, leader: Leader, nodes: seq<Option.T<Node>>)

  predicate Init(st: State) {
    && (st.leader.HonestLeader? ==> st.leader.timely.None?)
    && (forall i: nat | i < |st.nodes| && st.nodes[i].Some? :: !st.nodes[i].v.commit && !st.nodes[i].v.retry)
  }

  predicate Honest(st: State, id: nat) {
    id < |st.nodes| && st.nodes[id].Some?
  }

  datatype Transition =
    | Noop
    | Start
    | Send(start: bool, timely: bool)
    | Sync(start: bool)
    | Commit(id: nat)
    | Retry(id: nat)

  function Next(st: State, trans: Transition) : State {
    if trans.Noop? then
      st
    else if trans.Send? then
      if st.leader.HonestLeader? then
        var timely := if st.leader.timely.None? then Option.Some(trans.timely) else Option.Some(st.leader.timely.v || trans.timely);
        st.(leader := HonestLeader(timely), started := st.started || trans.start)
      else
        st.(started := st.started || trans.start)
    else if trans.Start? then
      st.(started := true)
    else if trans.Sync? then
      var started := st.started || trans.start;
      if st.leader.HonestLeader? && st.leader.timely.Some? then
        st.(started := started, leader := HonestLeader(Option.Some(true)))
      else
        st.(started := started)
    else if trans.Commit? then
      if Honest(st, trans.id) then
        var node' := st.nodes[trans.id].v.(commit := true);
        st.(nodes := st.nodes[trans.id := Option.Some(node')])
      else
        st
    else if trans.Retry? then
      if Honest(st, trans.id) then
        var node' := st.nodes[trans.id].v.(retry := true);
        st.(nodes := st.nodes[trans.id := Option.Some(node')])
      else
        st
    else
      assert false;
      st
  }

  datatype Task =
    | CommitF(id: nat)
    | RetryF(id: nat)

  predicate Fair(task: Task, st: State, trans: Transition) {
    if task.CommitF? then
      && Honest(st, task.id)
      && !st.nodes[task.id].v.commit
      && st.started
      && st.leader.HonestLeader?
      && st.leader.timely.Some?
      && st.leader.timely.v
      ==>
      && trans.Commit?
      && trans.id == task.id
      
    else
      assert task.RetryF?;
      && Honest(st, task.id)
      && !st.nodes[task.id].v.retry
      && st.started
      ==> 
      && trans.Retry?
      && trans.id == task.id
  }

  ghost predicate Invar(st: State, trans: Transition) {
    true
  }

  type T = Spec.T<State, Transition, Task>

  ghost function New() : T {
    Spec.T(init := Init, next := Next, invar := Invar, fair := Fair)
  }
}

// module RefineGradecastCheckTermination {
//   import Fn = Function
//   import Option

//   import Concrete = GradecastQuorum
//   import Abstract = GradecastTermination

//   import Order
//   import Orders
//   import Inductive = SimpleInductive
//   import Abstraction = SimpleSpecAbstraction

//   function {:opaque} InterpretNodes(nodes: seq<Option.T<Concrete.Node>>) : seq<Option.T<Abstract.Node>> {
//     seq(|nodes|, (i: nat) requires i < |nodes| => if nodes[i].Some? then Option.Some(Abstract.Node(commit := nodes[i].v.commit, retry := nodes[i].v.next.Some?)) else Option.None)
//   }

//   function InterpretLeader(st: Concrete.State) : Abstract.Leader {
//     if st.leader.HonestLeader? then
//       // var timely := if st.leader.send.Some? then Option.Some(st.timer.Some? && Concrete.Timely(st.stable, st.delay, st.timer.v, st.leader)) else Option.None;
//       var timely := if st.leader.send.Some? then Option.Some(Concrete.Timely(st.stable, st.started.Active?, st.time, st.delay, st.timer, st.leader, st.preparebound, st.commitbound)) else Option.None;
//       Abstract.HonestLeader(timely := timely)
//     else
//       Abstract.FaultyLeader
//   }

//   ghost function InterpretState(st: Concrete.State) : Abstract.State {
//     Abstract.State(
//       // stable := st.stable,
//       started := st.started.Active?,
//       leader := InterpretLeader(st),
//       nodes := InterpretNodes(st.nodes))
//   }

//   ghost function InterpretTransition(trans: Concrete.Transition) : Abstract.Transition {
//     if trans.Noop? then
//       Abstract.Noop
//     else if trans.Tick? then
//       // if trans.timely then
//       //   Abstract.Sync
//       // else
//         Abstract.Noop
//     else if trans.Stabilize? then
//       if trans.timely then
//         Abstract.Sync(false)
//       else
//         Abstract.Noop
//       // Abstract.Stabilize
//     else if trans.Start? then
//       if trans.o.Some? then
//         Abstract.Send(start := trans.startq.Active?, timely := trans.timely)
//       else
//         if trans.startq.Active? then
//           Abstract.Start
//         else
//           Abstract.Noop
//     else if trans.Advance? then
//       if trans.startq.Active? then
//         Abstract.Start
//       else
//         Abstract.Noop
//     else if trans.Extend? then
//       if trans.timely then
//         Abstract.Sync(start := trans.startq.Active?)
//       else if trans.startq.Active? then
//         Abstract.Start
//       else
//         Abstract.Noop
//     else if trans.Set? then
//       // if trans.timely then
//       //   Abstract.Sync(start := trans.startq.Active?)
//       // else if trans.startq.Active? then
//       //   Abstract.Start
//       // else
//         Abstract.Noop
//     else if trans.Lock? then
//       if trans.commit.Some? && trans.timely then
//         Abstract.Sync(start := trans.startq.Active?)
//       // else if trans.commit && trans.startq.Active? then
//       else if trans.startq.Active? then
//         Abstract.Start
//       else
//         Abstract.Noop
//     else if trans.Terminate? then
//       Abstract.Commit(trans.id)
//     else if trans.Restart? then
//       Abstract.Retry(trans.id)
//     else
//       assert false;
//       Abstract.Noop
//   }

//   ghost function Measure<Value, Carrier>(
//     less: Order.T<Carrier>,
//     task: Abstract.Task,
//     st: Concrete.State<Value>,
//     trans: Concrete.Transition<Value>,
//     mu: Concrete.Task -> Carrier)
//     : (nat, Carrier)
//   {
//     if !st.stable then
//       (1, mu(Concrete.StabilizeF))
//     else
//       if task.CommitF? then
//         (0, mu(Concrete.TerminateF(task.id)))
//       else
//         assert task.RetryF?;
//         (0, mu(Concrete.RestartF(task.id)))
//   }

//   type Refinement<!Value(!new), !Carrier(!new)> = Inductive.Refinement<
//     Concrete.State<Value>,
//     Concrete.Transition<Value>,
//     Concrete.Task,
//     Carrier,
//     Abstract.State,
//     Abstract.Transition,
//     Abstract.Task,
//     (nat, Carrier)>

//   ghost function New<Value(!new), Carrier(!new)>(delay: nat, leader0: nat, duration0: nat) : Refinement {
//     Inductive.Refinement(
//       lessf := Orders.NatThen,
//       interp := Abstraction.T(InterpretState, InterpretTransition),
//       measure := Measure,
//       invar := Invar(delay, leader0, duration0))
//   }

//   ghost function Invar(delay: nat, leader0: nat, duration0: nat) : Concrete.State -> bool {
//     (st: Concrete.State) =>
//       var duration := Shared.NewViewDuration(peers := |st.nodes|, duration0 := st.duration0, view := st.view);

//       && (st.delay == delay)
//       && (|st.nodes| == peers)
//       // && (st.view == view)
//       && (st.duration0 == duration0)
//       && (st.leader0 == leader0)

//       // && (st.timer.prepare.Stopped? && st.timer.prepare.sendt.None? ==> st.timer.commit.Stopped?)
//       // && (st.timer.commit.Stopped? && st.timer.commit.sendt.None? ==> st.timer.prepare.Stopped?)

//       // && (st.timer.prepare.Running? ==> st.timer.prepare.deadline <= st.time + duration + 1)
//       // && (st.timer.commit.Running? ==> st.timer.commit.deadline <= st.time + duration + 1)
//       && (st.timer.Running? ==> st.timer.deadline <= st.time + duration + 1)

//       && (st.preparebound.Some? ==> st.preparebound.v <= st.time)
//       && (st.commitbound.Some? ==> st.commitbound.v <= st.time)

//       // && (st.timer.Some? && st.timer.v.prepare.Running? && st.timer.v.commit.Running? ==> (st.timer.v.prepare.deadline == st.timer.v.commit.deadline))

//   }

//   // lemma TimelyStable<Value(!new), Carrier(!new)>(delay: nat, duration: nat, st: Concrete.State, st': Concrete.State, trans: Concrete.Transition)
//   //   requires st' == Concrete.New(delay, leader0, duration0).next(st, trans)
//   //   requires Concrete.Timely(st.stable, st.time, st.delay, st.timer, st.leader)
//   //   requires Invar(delay, duration)(st)
//   //   requires Concrete.New(delay, leader0, duration0).invar(st, trans)
//   //   ensures Concrete.Timely(st'.stable, st'.time, st'.delay, st'.timer, st'.leader)
//   // {
//   //   var goal := Concrete.Timely(st'.stable, st'.time, st'.delay, st'.timer, st'.leader);

//   //   if trans.Noop? {
//   //     assert goal;
//   //   } else if trans.Tick? {
//   //     assert goal;
//   //   } else if trans.Stabilize? {
//   //     assert goal;
//   //   } else if trans.Start? {
//   //     assert goal;
//   //   } else if trans.Extend? {
//   //     assert goal;
//   //   } else if trans.Set? {
//   //     assert goal;
//   //   } else if trans.Lock? {
//   //     assert goal;
//   //   } else if trans.Terminate? {
//   //     assert goal;
//   //   } else if trans.Restart? {
//   //     assert goal;
//   //   }
//   // }

//   lemma SoundnessLocal<Value(!new), Carrier(!new)>(delay: nat, duration: nat, st: Concrete.State, trans: Concrete.Transition)
//     ensures Inductive.RefinesLocal(Inductive.SafeCore(New<Value, Carrier>(delay, duration)), Concrete.New(delay, leader0, duration0), Abstract.New(), st, trans)
//   {
//     var ref := New<Value, Carrier>(delay, duration);
//     var cspec := Concrete.New(delay, leader0, duration0);
//     var aspec := Abstract.New();

//     var st' := cspec.next(st, trans);
//     var ast' := InterpretState(st');
//     var ast := InterpretState(st);
//     var atrans := InterpretTransition(trans);
    
//     reveal InterpretNodes();

//     if cspec.invar(st, trans) && ref.invar(st) {
//       if trans.Set? {
//         if st.leader.HonestLeader? {
//           assert st.leader.send.Some?;

//           if trans.timely {
//             assert ast'.leader.timely.v;
//             assert aspec.next(ast, atrans).leader.timely.v;
//             assert ast'.leader.timely == aspec.next(ast, atrans).leader.timely;
//           } else {
//             assert !Concrete.Timely(st'.stable, st'.started.Active?, st'.time, st'.delay, st'.timer, st'.leader, st'.preparebound, st'.commitbound);
//             assert !ast'.leader.timely.v;
//             if !st.stable {
//               assert !ast.leader.timely.v;
//             } else {
//               assert !ast.leader.timely.v;
//             }
//             assert !aspec.next(ast, atrans).leader.timely.v;
//             assert ast'.leader.timely == aspec.next(ast, atrans).leader.timely;
//           }
//           assert ast'.leader == aspec.next(ast, atrans).leader;
//         } else {
//           assert ast'.leader == aspec.next(ast, atrans).leader;
//         }

//         assert ast'.leader == aspec.next(ast, atrans).leader;
//         assert ast'.nodes == aspec.next(ast, atrans).nodes;

//         assert ast' == aspec.next(ast, atrans);
//       }

//       if trans.Noop? {
//         assert ast' == aspec.next(ast, atrans);
//       } else if trans.Tick? {
//         if st.stable {
//           var timer := st.timer;
//           // if timer.commit.Stopped? {
//           //   assert ast' == aspec.next(ast, atrans);
//           // } else if timer.prepare.Stopped? {
//           //   if st.leader.HonestLeader? {
//           //     if true {
//           //       if st.leader.send.Some? {
//           //         if ast.leader.timely.v {
//           //           assert Concrete.Timely(st.stable, st.time, st.delay, st.timer, st.leader);
//           //           if st.timer.commit.Stopped? {
//           //             assert Concrete.Timely(st'.stable, st'.time, st'.delay, st'.timer, st'.leader);
//           //           } else if st.timer.commit.Running? && st.timer.prepare.Stopped? {
//           //             if st'.timer.commit.Running? {
//           //               assert Concrete.Timely(st'.stable, st'.time, st'.delay, st'.timer, st'.leader);
//           //             } else {
//           //               assert Concrete.Timely(st'.stable, st'.time, st'.delay, st'.timer, st'.leader);
//           //             }
//           //           } else {
//           //             assert st.timer.prepare.Running?;
//           //             assert Concrete.Timely(st'.stable, st'.time, st'.delay, st'.timer, st'.leader);
//           //           }
//           //           assert ast' == aspec.next(ast, atrans);
//           //         } else {
//           //           assert ast' == aspec.next(ast, atrans);
//           //         }
//           //       } else {
//           //         assert ast' == aspec.next(ast, atrans);
//           //       }
//           //     } else {
//           //       assert ast' == aspec.next(ast, atrans);
//           //     }
//           //   } else {
//           //     assert ast' == aspec.next(ast, atrans);
//           //   }
//           // } else {
//           //   assert ast' == aspec.next(ast, atrans);
//           // }
//           assert ast' == aspec.next(ast, atrans);
//         } else {
//           assert ast' == aspec.next(ast, atrans);
//         }
//       } else if trans.Stabilize? {
//         assert ast' == aspec.next(ast, atrans);
//       } else if trans.Start? || trans.Advance? {
//         if trans.Start? && trans.o.Some? {
//           if trans.timely {
//             assert Concrete.Timely(st'.stable, st'.started.Active?, st'.time, st'.delay, st'.timer, st'.leader, st'.preparebound, st'.commitbound);

//             assert st.leader.HonestLeader?;
//             assert st'.leader.send.Some?;

//             assert ast'.leader.timely.Some?;
//             assert aspec.next(ast, atrans).leader.timely.Some?;

//             assert ast'.leader.timely.v;
//             assert aspec.next(ast, atrans).leader.timely.v;

//             assert ast'.leader == aspec.next(ast, atrans).leader;
//           } else {

//             if st.leader.HonestLeader? {
//               if st.leader.send.None? {
//                 assert !Concrete.Timely(st'.stable, st'.started.Active?, st'.time, st'.delay, st'.timer, st'.leader, st'.preparebound, st'.commitbound);
//                 assert st'.leader.send.Some?;
//                 assert !ast'.leader.timely.v;
//                 assert !aspec.next(ast, atrans).leader.timely.v;

//                 assert ast'.leader == aspec.next(ast, atrans).leader;
//               } else {
//                 assert ast'.leader == aspec.next(ast, atrans).leader;
//               }
//             } else {
//               assert ast'.leader == aspec.next(ast, atrans).leader;
//             }
//           }
//           assert ast'.nodes == aspec.next(ast, atrans).nodes;

//           assert ast'.started == aspec.next(ast, atrans).started;
//           assert ast' == aspec.next(ast, atrans);
//         } else {
//           if st.leader.HonestLeader? {
//             if st.leader.send.Some? {
//               if true {
//                 assert Concrete.Timely(st'.stable, st'.started.Active?, st'.time, st'.delay, st'.timer, st'.leader, st'.preparebound, st'.commitbound) == Concrete.Timely(st.stable, st.started.Active?, st.time, st.delay, st.timer, st.leader, st.preparebound, st.commitbound);
//                 assert ast'.leader.timely == ast.leader.timely;
//               } else {
//                 assert ast'.leader.timely == ast.leader.timely;
//               }
//               assert ast'.leader.timely == ast.leader.timely;
//             } else {
//               assert ast'.leader.timely == ast.leader.timely;
//             }
//             assert ast'.leader == ast.leader;
//           } else {
//             assert ast'.leader == ast.leader;
//           }

//           assert ast'.leader == aspec.next(ast, atrans).leader;
//           assert ast'.nodes == aspec.next(ast, atrans).nodes;

//           assert ast' == aspec.next(ast, atrans);
//         }
//       } else if trans.Set? {
//         if st.leader.HonestLeader? {
//           assert st.leader.send.Some?;

//           if trans.timely {
//             assert ast'.leader.timely == aspec.next(ast, atrans).leader.timely;
//           } else {
//             assert !Concrete.Timely(st'.stable, st'.started.Active?, st'.time, st'.delay, st'.timer, st'.leader, st'.preparebound, st'.commitbound);
//             assert !ast'.leader.timely.v;
//             if !st.stable {
//               assert !ast.leader.timely.v;
//             } else {
//               if ast.leader.timely.v {
//                 // if st.timer.prepare.Running? {
//                 //   assert st'.stable;
//                 //   assert st'.timer.commit.Running?;
//                 //   assert st'.timer.prepare.Stopped?;
//                 //   assert st'.timer.prepare.sendt.Some?;
//                 //   assert delay == st'.delay;

//                 //   assert st'.timer.prepare.sendt.v + delay < st'.timer.commit.deadline;

//                 //   var timer := st'.timer;
//                 //   assert (timer.commit.Running? && timer.prepare.Stopped? && timer.prepare.sendt.Some? && timer.prepare.sendt.v + delay < timer.commit.deadline);

//                 //   assert Concrete.Timely(st'.stable, st'.time, st'.delay, st'.timer, st'.leader);

//                 //   assert ast'.leader.timely.v;
//                 //   assert false;
//                 // } else {
//                 //   assert st.timer.prepare.Stopped?;
//                 //   assert false;
//                 // }
//                 assert false;
//               }
//               assert !ast.leader.timely.v;
//             }
//             assert !aspec.next(ast, atrans).leader.timely.v;
//             assert ast'.leader.timely == aspec.next(ast, atrans).leader.timely;
//           }
//           assert ast'.leader == aspec.next(ast, atrans).leader;
//         } else {
//           assert ast'.leader == aspec.next(ast, atrans).leader;
//         }

//         assert ast'.leader == aspec.next(ast, atrans).leader;
//         assert ast'.nodes == aspec.next(ast, atrans).nodes;

//         assert ast' == aspec.next(ast, atrans);
//       } else if trans.Lock? {

//         if st.leader.HonestLeader? {
//           if trans.timely {
//             assert ast'.leader.timely == aspec.next(ast, atrans).leader.timely;
//           } else {
//             if st.stable {
//               if trans.commit.Some? {
//                 assert ast'.leader.timely == aspec.next(ast, atrans).leader.timely;
//               } else {
//                 if ast.leader.timely.Some? {
//                   assert !ast.leader.timely.v;
//                   assert !ast'.leader.timely.v;
//                   assert !aspec.next(ast, atrans).leader.timely.v;
//                   assert ast'.leader.timely == aspec.next(ast, atrans).leader.timely;
//                 } else {
//                   assert ast'.leader.timely == aspec.next(ast, atrans).leader.timely;
//                 }
//               }
//             } else {
//               assert ast'.leader.timely == aspec.next(ast, atrans).leader.timely;
//             }
//           }
//           assert ast'.leader == aspec.next(ast, atrans).leader;
//         } else {
//           assert ast'.leader == aspec.next(ast, atrans).leader;
//         }

//         assert ast'.leader == aspec.next(ast, atrans).leader;
//         assert ast'.nodes == aspec.next(ast, atrans).nodes;

//         assert ast' == aspec.next(ast, atrans);
//       } else if trans.Terminate? {
//         assert ast' == aspec.next(ast, atrans);
//       } else if trans.Restart? {
//         assert ast' == aspec.next(ast, atrans);
//       } else if trans.Extend? {
//         assert ast' == aspec.next(ast, atrans);
//       }
//       assert ast' == aspec.next(ast, atrans);
//     }
//   }

//   lemma Soundness<Value(!new), Carrier(!new)>(delay: nat, duration: nat)
//     ensures Inductive.Refines(New<Value, Carrier>(delay, duration), Concrete.New(delay, leader0, duration0), Abstract.New())
//   {
//     reveal Inductive.Refines();

//     var ref := New<Value, Carrier>(delay, duration);
//     var cspec := Concrete.New(delay, leader0, duration0);
//     var aspec := Abstract.New();

//     assert (forall less :: Order.WellFounded(less) ==> Order.WellFounded(ref.lessf(less)));

//     forall st
//       ensures Inductive.RefinesInit(Inductive.SafeCore(ref), cspec, aspec, st)
//     {
//       var ast := ref.interp.st(st);
//       if cspec.init(st) {
//         reveal InterpretNodes();
//         assert aspec.init(ast);
//       }
//     }

//     forall st, trans
//       ensures Inductive.RefinesLocal(Inductive.SafeCore(ref), cspec, aspec, st, trans)
//     {
//       var st' := cspec.next(st, trans);
//       var ast' := InterpretState(st');
//       var ast := InterpretState(st);
//       var atrans := InterpretTransition(trans);

//       SoundnessLocal<Value, Carrier>(delay, duration, st, trans);
//     }

//     forall less, atask, st, st', trans, trans', mu, mu'
//       ensures Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu')
//     {
//       if Inductive.LivenessAssumptions(ref, cspec, less, st, st', trans, trans', mu, mu') {
//         if atask.CommitF? {
//           reveal InterpretNodes();

//           if !st.stable {
//             var ctask := Concrete.StabilizeF;
//             assert Inductive.MeasuresFor(cspec.fair, less, ctask, st, trans, mu(ctask), mu'(ctask));
//             assert Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu');
//           } else {
//             var ctask := Concrete.TerminateF(atask.id);
//             assert Inductive.MeasuresFor(cspec.fair, less, ctask, st, trans, mu(ctask), mu'(ctask));
//             assert Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu');
//           }

//           assert Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu');
//         } else {
//           assert atask.RetryF?;
//           if !st.stable {
//             var ctask := Concrete.StabilizeF;
//             assert Inductive.MeasuresFor(cspec.fair, less, ctask, st, trans, mu(ctask), mu'(ctask));
//             assert Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu');
//           } else {
//             var ctask := Concrete.RestartF(atask.id);
//             assert Inductive.MeasuresFor(cspec.fair, less, ctask, st, trans, mu(ctask), mu'(ctask));
//             var ast := ref.interp.st(st);
//             reveal InterpretNodes();
//             if Abstract.Honest(ast, atask.id) && !ast.nodes[atask.id].v.retry && ast.started {
//               assert Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu');
//             }
//           }
//           assert Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu');
//         }
//       }
//     }
//   }
// }

module PreGradecast {
  import Copair
  import Option

  import Left = Proposal
  import Right = VoterQuorum

  import BaseSpec = SimpleSpec

  import Pair = SpecPair

  type State<Value> = (Left.State, Right.State<Option.T>)
  type Transition<Value> = (Left.Transition, Right.Transition<Option.T>)
  type Task<Value> = Copair.T<Left.Task, Right.Task<Option.T>>

  predicate {:opaque} HonestMatch(st: State) {
    && (|st.0.nodes| == |st.1.0.0.nodes|)
    && (forall i: nat | i < |st.0.nodes| :: st.0.nodes[i].Some? == st.1.0.0.nodes[i].Some?)
  }

  ghost predicate {:opaque} SomeHonest(st: State) {
    exists i: nat :: i < |st.1.0.0.nodes| && st.1.0.0.nodes[i].Some?
  }

  ghost function Init(init: State -> bool) : State -> bool {
    (st: State) =>
      && init(st)
      && HonestMatch(st)
      && SomeHonest(st)

      && st.0.view == st.1.0.0.view
      && st.0.view == st.1.1.view

      && st.1.0.0.duration0 == st.1.1.duration0
  }

  predicate TimelyCommitted(st: State) {
    st.1.1.decision.Unanimous?
  }

  predicate TimelyPrepared(st: State) {
    && !st.1.1.decision.Unanimous?
    && st.1.1.deadline.Some?
    && st.1.0.0.decision.Unanimous?
    && st.1.0.0.decision.sendt + (st.1.0.0.delay + 1) < st.1.1.deadline.v
    && st.1.0.0.time <= st.1.0.0.decision.sendt + (st.1.0.0.delay + 1)
  }

  predicate TimelyProposed(st: State) {
    && !st.1.1.decision.Unanimous?
    && st.1.1.deadline.Some?
    && !st.1.0.0.decision.Unanimous?
    && st.1.0.0.deadline.Some?
    && st.0.honest
    && st.0.send.Some?
    && st.0.send.v.time + (st.0.delay + 1) + (st.0.delay + 1) < st.1.1.deadline.v
    && st.0.time <= st.0.send.v.time + (st.0.delay + 1)
  }

  predicate Timely(st: State) {
    st.0.stable && (TimelyCommitted(st) || TimelyPrepared(st) || TimelyProposed(st))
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
  }

  ghost predicate TransInvar(trans: Transition) {
    // // var failed0 := trans.0.0.Decide? && (trans.0.0.decision.Failed?);
    // // var failed1 := trans.1.Decide? && (trans.1.decision.Failed?);
    // var decide := trans.0.0.Decide? && (trans.0.0.decision.Provisional? || trans.0.0.decision.Unanimous?);
    // // && (failed0 ==> failed1)
    // && (decide ==> trans.1.Noop?)
    // // && (decide ==> trans.1.Start? && (trans.1.assign == Option.Some(trans.0.0.decision.v)) && !trans.1.fixed)
    // && (trans.1.Done? ==> trans.0.0.Noop?) // && (trans.1.entry ==> (trans.0.0.reg.Some?))) //  && (trans.1.msg.slot.val == trans.0.0.reg.v))))

    // // TODO not true after timeouts: implication goes the other way
    // && (trans.0.0.Done? ==> 
    //   if trans.0.0.allq then
    //     trans.1.Decide? && trans.1.decision.Unanimous? && (trans.1.decision.v == trans.0.0.val)
    //   else if trans.0.0.hasq then
    //     trans.1.Decide? && trans.1.decision.Provisional? && (trans.1.decision.v == trans.0.0.val)
    //   else
    //     trans.1.Noop?)

    && (trans.0.Set? ==> trans.1.0.1.Start? && (trans.0.id == trans.1.0.1.id))

    && (trans.0.Stabilize? == trans.1.0.0.Stabilize?)
    && (trans.0.Tick? == trans.1.0.0.Tick?)

    // && (trans.1.0.1.Done? != trans.1.1.Done?)
    && (trans.1.0.1.Done? ==> trans.0.Noop?)
    // && (trans.1.0.1.Done? ==> trans.1.1.Noop?)
    // && (trans.1.0.1.Done? ==> trans.1.0.0.Noop?)
    && (trans.1.1.Done? ==> trans.0.Noop?)
    // && (trans.1.1.Done? ==> trans.1.0.1.Start?)

    && (trans.1.1.Decide? ==> trans.0.Noop?)
    // && (trans.1.1.Decide? ==> (trans.1.0.0.Noop? || trans.1.0.0.Done?))

    // && (trans.1.1.Decide? && trans.1.1.decision.Failed? ==> trans.1.0.1.Noop?)

    // && (trans.1.0.0.Decide? && (trans.1.0.0.decision.Unanimous? || trans.1.0.0.decision.Provisional?) ==> trans.1.0.1.Start?)
    // && (trans.1.1.Decide? && (trans.1.1.decision.Unanimous? || trans.1.1.decision.Provisional?) ==> trans.1.0.1.Start?)

    // && (trans.1.0.0.Decide? && trans.1.0.0.decision.Unanimous? ==> trans.1.0.1.phase.Active?)
    // && (trans.1.1.Decide? && trans.1.1.decision.Unanimous? ==> trans.1.0.1.phase.Active?)

    // && (trans.1.0.0.Decide? && trans.1.0.0.decision.Failed? ==> trans.1.0.0.deadline.None?)
    // && (trans.1.1.Decide? && trans.1.1.decision.Failed? ==> trans.1.1.deadline.None?)

    && (trans.1.0.0.Decide? ==> !trans.0.Set?)
    && (trans.1.1.Decide? ==> !trans.0.Set?)

    && (trans.1.1.Timeout? ==> trans.0.Noop?) // TODO may want to consider non-leader start?

    // && ((trans.1.0.1.Start? && trans.1.0.1.assign.Some?) == (trans.1.0.0.Decide? && (trans.1.0.0.decision.Provisional? || trans.1.0.0.decision.Unanimous?)))

    // && (trans.0.Receive? && trans.0.allq ==> (trans.1.0.0.Timeout? || (trans.1.0.0.Decide? && (trans.1.0.0.decision.Unanimous? || trans.1.0.0.decision.Failed?))) && trans.1.0.0.deadline.None?)
    // && (trans.1.0.0.Done? && trans.1.0.0.allq ==> (trans.1.1.Decide? && (trans.1.1.decision.Unanimous? || trans.1.1.decision.Failed?)))
    // && (trans.0.Receive? && trans.0.allq ==> (trans.1.0.0.Timeout? || (trans.1.0.0.Decide? && (trans.1.0.0.decision.Provisional? || trans.1.0.0.decision.Unanimous?))) && trans.1.0.0.deadline.None?)

    // MARK1
    // && (trans.0.Receive? && trans.0.allq ==> (trans.1.0.0.Timeout? || (trans.1.0.0.Decide? && (trans.1.0.0.decision.Provisional? || trans.1.0.0.decision.Unanimous?))))
    // && (trans.0.Receive? && trans.0.allq ==> ((trans.1.0.0.Timeout? && trans.1.0.0.deadline.None?) || (trans.1.0.0.Decide? && trans.1.0.0.decision.Unanimous?)))

    // MARK2
    && (trans.0.Receive? && trans.0.allq ==> (trans.1.0.0.Noop? && trans.1.0.0.stopped) || (trans.1.0.0.Decide? && ((trans.1.0.0.decision.Provisional? && trans.1.0.0.stopped) || trans.1.0.0.decision.Unanimous?)))


    && (trans.0.Receive? && trans.0.allq && trans.1.0.0.Decide? && trans.1.0.0.decision.Unanimous? ==> (trans.1.0.0.decision.v == trans.0.v))
    && (trans.0.Receive? && trans.0.hasq && trans.1.0.0.Decide? && (trans.1.0.0.decision.Unanimous? || trans.1.0.0.decision.Provisional?) ==> (trans.1.0.0.decision.v == trans.0.v))

    && (trans.1.0.0.Decide? ==> (trans.0.Receive? || trans.0.Noop?))
    && (trans.1.0.0.Decide? && (trans.1.0.0.decision.Unanimous? || trans.1.0.0.decision.Provisional?) ==> trans.0.Receive? && trans.0.hasq)

    // && (trans.1.0.0.Decide? && (trans.1.0.0.decision.Unanimous? || trans.1.0.0.decision.Provisional?) ==> trans.0.Receive? && (trans.0.v == trans.1.0.0.decision.v))

    && (trans.1.0.0.Timeout? ==> trans.0.Noop? || trans.0.Receive?)
    && (trans.1.0.0.Decide? ==> trans.0.Noop? || trans.0.Receive?)
    // antecedent is weaker than TimelyPrepared(st)
    // && ((trans.1.0.0.Timeout? || (trans.1.0.0.Decide? && !trans.1.0.0.decision.Unanimous?)) && (trans.0.Noop? || trans.0.Receive?) && trans.0.timely ==> trans.1.0.0.deadline.Some?)

    // && (trans.1.1.Timeout? ==> (trans.1.0.0.Timeout? || trans.1.0.0.Decide? || trans.1.0.0.Noop?))
    // && (trans.1.1.Decide? ==> (trans.1.0.0.Done? || trans.1.0.0.Timeout? || trans.1.0.0.Decide? || trans.1.0.0.Noop?))
    // && ((trans.1.1.Timeout? || (trans.1.1.Decide? && !trans.1.1.decision.Unanimous?)) && (trans.1.0.0.Done? || trans.1.0.0.Timeout? || trans.1.0.0.Noop?) && trans.1.0.0.timely ==> trans.1.1.deadline.Some?)
  }

  ghost function New<Value(!new)>(delay: nat, leader0: nat, duration0: nat)
    : BaseSpec.T<State, Transition, Copair.T<Left.Task, Right.Task>>
  {
    var lspec := Left.New(delay, leader0);
    var rspec := Right.New(delay, duration0);
    var pspec := Pair.Spec(lspec, rspec);

    pspec.(init := Init(pspec.init), invar := Invar(pspec.next, pspec.invar))
  }
}

module PreGradecastPackage {
  import Option
  import Seq

  import Inductive = SimpleInductive
  import Order

  import Shared = SharedCode

  import Concrete = ConcreteGradecast
  import Abstract = PreGradecast
  import Impl = ByzantineGradecastImplementation

  import Left = ConcreteProposal
  import Right = ConcreteVoterPoll

  import LeftPkg = ProposalPackage
  import RightPkg = VoterPollPackage

  ghost function Interpret<Value, Sig>(trans: (Concrete.Transition<Value, Sig>, (Left.Transition<Value, Sig>, Right.Transition2<Option.T<Value>, Sig>))) : Abstract.Transition
  {
    (LeftPkg.Interpret(trans.1.0), RightPkg.Interpret(trans.1.1))
  }

  ghost predicate MatchSome(st: Concrete.State, ast: Abstract.State) {
    && Shared.MatchSome(st.nodes, ast.1.0.0.nodes)
    && Shared.MatchSome(st.nodes, ast.1.0.1.nodes)
    && Shared.MatchSome(st.nodes, ast.1.1.nodes)
    && Shared.MatchSome(st.nodes, ast.0.nodes)
  }

  ghost function {:opaque} ComputeView(nodes: seq<Option.T<Impl.Node>>) : nat {
    var honest := Shared.MapSome(nodes);
    var idx := Seq.Find(honest);
    if idx < |honest| then
      nodes[idx].v.0.view
    else
      0
  }

  ghost predicate {:opaque} Init<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, leader0: nat, duration0: nat, interp: Concrete.State -> Abstract.State) {
    forall st, ast | Concrete.New(sign, delay, leader0, duration0).init(st) && ast == interp(st) ::
      && MatchSome(st, ast)
      && ast.0.view == ComputeView(st.nodes)
  }

  ghost predicate Sound<Value(!new), Sig(!new,00), ConcreteCarrier(!new), AbstractCarrier(!new)>(
    sign: Concrete.Signer,
    delay: nat,
    leader0: nat,
    duration0: nat)
  {
    exists ref: Inductive.Refinement :: 
      var lessf: Order.T<ConcreteCarrier> -> Order.T<AbstractCarrier> :| true;
      var cspec := Concrete.Composite(sign, delay, leader0, duration0);
      && (ref.lessf == lessf || true)
      && Inductive.Refines(ref, cspec, Abstract.New(delay, leader0, duration0))
      && Init(sign, delay, leader0, duration0, ref.interp.st)
      && ref.interp.trans == Interpret
  }
}

module GradecastQuorum {
  import Fn = Function
  import Option
  import Partition
  import Quorum

  import Spec = SimpleSpec

  import Shared = SharedCode

  datatype Send<Value> = Send(v: Value, when: nat)

  datatype Leader<Value> =
    | FaultyLeader
    | HonestLeader(send: Option.T<Send>)

  datatype Phase =
    | Blocked
    | Ambivalent
    | Active

  datatype MessageTimer =
    | Running(deadline: nat)
    | Stopped

  datatype AuthSlot<Value> = 
    | AuthNull
    | AuthEntry(val: Value)
    | AuthOld(val: Value, view: nat)

  datatype Node<Value> = Node(commit: bool, prev: Option.T<AuthSlot>, next: Option.T<AuthSlot>)

  datatype State<Value> = State(
    delay: nat,
    stable: bool,
    time: nat,
    view: nat,
    duration0: nat,
    leader0: nat,
    started: Phase,
    anystarted: bool,
    timer: MessageTimer,
    preparebound: Option.T<nat>,
    commitbound: Option.T<nat>,
    leader: Leader<Value>,
    reg: Option.T<Value>,
    commitmutex: Option.T<bool>,
    restartmutex: Option.T<(bool, nat)>,
    nodes: seq<Option.T<Node>>)

  predicate Honest(st: State, i: nat) {
    && i < |st.nodes|
    && st.nodes[i].Some?
  }

  ghost function Init(delay: nat, leader0: nat, duration0: nat) : State -> bool {
    (st: State) => InitState(delay, leader0, duration0, st)
  }

  ghost predicate InitState(delay: nat, leader0: nat, duration0: nat, st: State) {
    var duration := Shared.NewViewDuration(peers := |st.nodes|, duration0 := st.duration0, view := st.view);
    var leader := Shared.NewViewLeader(peers := |st.nodes|, leader0 := st.leader0, view := st.view);
    
    && (st.delay == delay)
    && (st.leader0 == leader0)
    && (st.duration0 == duration0)

    && (st.duration0 > 0) // added
    && (st.leader0 < |st.nodes|) // added

    && !st.stable
    && (st.time == 0)
    && (st.started.Blocked?) // added
    && !st.anystarted
    && (st.timer == Running(duration))
    && st.preparebound.None?
    && st.commitbound.None?
    && (Honest(st, leader) == st.leader.HonestLeader?)
    && (st.leader.FaultyLeader? || (st.leader.HonestLeader? && st.leader.send.None?))
    && st.reg.None?
    && st.commitmutex.None?
    && st.restartmutex.None?
    && (forall i: nat | Honest(st, i) :: !st.nodes[i].v.commit && st.nodes[i].v.next.None?)
  }

  datatype Transition<Value> =
    | Noop
    | Tick
    | Stabilize(timely: bool)

    | Start(id: nat, o: Option.T, startq: Phase, wakeup: bool, prev: Option.T<AuthSlot>, timely: bool)
    | Advance(startq: Phase, restartq: bool, restartn: bool, timely: bool)

    | Extend(id: nat, global: bool, time: Option.T<nat>, restartq: bool, restartn: bool, startq: Phase, wakeup: bool, prev: Option.T<AuthSlot>, timely: bool)
    | Set(id: nat, v: Value, allq: bool, wakeup: bool, prev: Option.T<AuthSlot>, timely: bool)
    | Lock(id: nat, global: bool, commit: Option.T, allq: bool, startq: Phase, restartn: bool, wakeup: bool, prev: Option.T<AuthSlot>, timely: bool)

    | Terminate(id: nat)
    | Restart(id: nat, next: AuthSlot, startq: Phase, restartn: bool, failq: bool, allq: bool)

  function UpdatePhase(phase: Phase, phase': Phase) : Phase {
    if phase'.Active? then
      Active
    else if phase'.Ambivalent? then
      if phase.Active? then
        Active
      else
        Ambivalent
    else
      phase
  }

  function UpdateTimer(timer: MessageTimer, time: Option.T<nat>, duration: nat) : MessageTimer {
    if timer.Running? && time.None? then
      Stopped
    else if timer.Running? && time.Some? && (time.v + duration) > timer.deadline then
      timer.(deadline := time.v + duration)
    else
      timer
  }

  function {:opaque} NodesNotPastView(nodes: seq<Option.T<Node>>, view: nat) : (res: seq<bool>)
    ensures |nodes| == |res|
  {
    seq(|nodes|, (i: nat) requires i < |nodes| => nodes[i].Some? && (nodes[i].v.prev.None? || !nodes[i].v.prev.v.AuthOld? || nodes[i].v.prev.v.view <= view))
  }

  predicate ViewsBoundedBelow(nodes: seq<Option.T<Node>>, view: nat) {
    var honest := Shared.MapSome(nodes);
    var part := NodesNotPastView(nodes, view);
    Quorum.Majority(Partition.Count(honest), Partition.Count(part))
  }  

  function NextNodesPrev(st: State, id: nat, prev: Option.T<AuthSlot>) : seq<Option.T<Node>> {
    if id < |st.nodes| && st.nodes[id].Some? then
      var node := st.nodes[id].v;
      var prev := if node.prev.None? && prev.Some? then prev else node.prev;
      var node' := node.(prev := prev);
      st.nodes[id := Option.Some(node')]
    else
      st.nodes
  }

  function Next(st: State, trans: Transition) : State {
    if trans.Noop? then
      st
    else if trans.Tick? then
      st.(time := st.time + 1)
    else if trans.Stabilize? then
      st.(stable := true)
    else if trans.Start? then
      var started := UpdatePhase(st.started, trans.startq);
      var anystarted := st.anystarted || trans.wakeup;
      if trans.o.Some? && st.leader.HonestLeader? && st.leader.send.None? then
        var leader := st.leader.(send := Option.Some(Send(v := trans.o.v, when := st.time)));
        st.(started := started, anystarted := anystarted, leader := leader, nodes := NextNodesPrev(st, trans.id, trans.prev))
      else
        st.(started := started, anystarted := anystarted, nodes := NextNodesPrev(st, trans.id, trans.prev))
    else if trans.Advance? then
      var started := UpdatePhase(st.started, trans.startq);
      var restarted0 := if st.restartmutex.None? && trans.restartq then Option.Some((false, st.time)) else st.restartmutex;
      var restarted := if restarted0.Some? && !restarted0.v.0 && trans.restartn then Option.Some((true, st.time)) else restarted0;
      st.(started := started, restartmutex := restarted)
    else if trans.Extend? then
      var duration := Shared.NewViewDuration(peers := |st.nodes|, duration0 := st.duration0, view := st.view);
      var started := UpdatePhase(st.started, trans.startq);
      var anystarted := st.anystarted || trans.wakeup;
      var restart0 := if st.restartmutex.None? && trans.restartq then Option.Some((false, st.time)) else st.restartmutex;
      var restart := if restart0.Some? && !restart0.v.0 && trans.restartn then Option.Some((true, st.time)) else restart0;
      var timer := UpdateTimer(st.timer, trans.time, duration);
      st.(started := started, anystarted := anystarted, restartmutex := restart, timer := timer, nodes := NextNodesPrev(st, trans.id, trans.prev))
    else if trans.Set? then
      var timer := st.timer;
      var prepare := if st.preparebound.None? && trans.allq then Option.Some(st.time) else st.preparebound;
      var anystarted := st.anystarted || trans.wakeup;
      if st.reg.None? then
        if st.leader.HonestLeader? then
          if st.leader.send.Some? then
            st.(timer := timer, anystarted := anystarted, preparebound := prepare, reg := Option.Some(st.leader.send.v.v), nodes := NextNodesPrev(st, trans.id, trans.prev))
          else
            st
        else
          st.(timer := timer, anystarted := anystarted, preparebound := prepare, reg := Option.Some(trans.v), nodes := NextNodesPrev(st, trans.id, trans.prev))
      else
        st.(timer := timer, anystarted := anystarted, preparebound := prepare, nodes := NextNodesPrev(st, trans.id, trans.prev))
    else if trans.Lock? then
      var started := if trans.allq then Active else UpdatePhase(st.started, trans.startq);
      var timer := if trans.commit.None? then Stopped else st.timer;
      var commit := if st.commitbound.None? && trans.commit.Some? && trans.allq then Option.Some(st.time) else st.commitbound;
      var anystarted := st.anystarted || trans.wakeup;
      if st.commitmutex.None? then
        if trans.commit.Some? then
          if st.reg.Some? then
            st.(timer := timer, anystarted := anystarted, commitbound := commit, commitmutex := Option.Some(true), nodes := NextNodesPrev(st, trans.id, trans.prev))
          else
            st
        else
          var restart0 := if st.restartmutex.None? then Option.Some((false, st.time)) else st.restartmutex;
          var restart := if restart0.Some? && !restart0.v.0 && trans.restartn then Option.Some((true, st.time)) else restart0;
          st.(started := started, anystarted := anystarted, timer := timer, commitbound := commit, commitmutex := Option.Some(false), restartmutex := restart, nodes := NextNodesPrev(st, trans.id, trans.prev))
      else
        if trans.commit.Some? then
          st.(timer := timer, anystarted := anystarted, commitbound := commit, nodes := NextNodesPrev(st, trans.id, trans.prev))
        else
          var restart0 := if st.restartmutex.None? then Option.Some((false, st.time)) else st.restartmutex;
          var restart := if restart0.Some? && !restart0.v.0 && trans.restartn then Option.Some((true, st.time)) else restart0;
          st.(started := started, anystarted := anystarted, timer := timer, commitbound := commit, restartmutex := restart, nodes := NextNodesPrev(st, trans.id, trans.prev))
    else if trans.Terminate? then
      if st.commitmutex.Some? && Honest(st, trans.id) then
        var node := st.nodes[trans.id].v;
        var node' := node.(commit := true);
        st.(nodes := st.nodes[trans.id := Option.Some(node')])
      else
        st
    else
      assert trans.Restart?;
      var started := UpdatePhase(st.started, trans.startq);
      var commitmutex := if st.commitmutex.None? && trans.failq then Option.Some(false) else st.commitmutex;
      if Honest(st, trans.id) && st.restartmutex.Some? then
        var node := st.nodes[trans.id].v;
        var restartmutex := if !st.restartmutex.v.0 && trans.restartn then Option.Some((true, st.time)) else st.restartmutex;
        if node.next.None? then
          if st.reg.Some? && (st.commitmutex.None? || (st.commitmutex.Some? && st.commitmutex.v)) then
            var node' := node.(next := Option.Some(AuthEntry(st.reg.v)));
            st.(started := started, commitmutex := commitmutex, restartmutex := restartmutex, nodes := st.nodes[trans.id := Option.Some(node')])
          else if st.commitmutex.Some? && !st.commitmutex.v && !trans.next.AuthEntry? then
            if trans.next.AuthOld? && !ViewsBoundedBelow(st.nodes, trans.next.view) then
              st.(started := started, commitmutex := commitmutex, restartmutex := restartmutex)
            else
              var node' := node.(next := Option.Some(trans.next));
              st.(started := started, commitmutex := commitmutex, restartmutex := restartmutex, nodes := st.nodes[trans.id := Option.Some(node')])
          else
            var node' := node.(next := Option.Some(trans.next));
            st.(started := started, commitmutex := commitmutex, restartmutex := restartmutex, nodes := st.nodes[trans.id := Option.Some(node')])
          // if st.reg.None? then
          //   var node' := node.(next := Option.Some(false));
          //   st.(started := started, commitmutex := commitmutex, restartmutex := restartmutex, nodes := st.nodes[trans.id := Option.Some(node')])
          // else if st.commitmutex.None? || (st.commitmutex.Some? && st.commitmutex.v) then
          //   var node' := node.(next := Option.Some(true));
          //   st.(started := started, commitmutex := commitmutex, restartmutex := restartmutex, nodes := st.nodes[trans.id := Option.Some(node')])
          // else
          //   var node' := node.(next := Option.Some(trans.next.Some?));
          //   st.(started := started, commitmutex := commitmutex, restartmutex := restartmutex, nodes := st.nodes[trans.id := Option.Some(node')])
        else
          st.(started := started, commitmutex := commitmutex, restartmutex := restartmutex)
      else
        st
  }

  datatype Task =
    | StabilizeF
    | TickF
    | TerminateF(id: nat)
    | RestartF(id: nat)

  predicate TimelyCommitted(commitbound: Option.T<nat>) {
    && commitbound.Some?
  }

  predicate TimelyPrepared(preparebound: Option.T<nat>, time: nat, delay: nat, timer: MessageTimer) {
    && timer.Running?
    && preparebound.Some?
    && preparebound.v + (delay + 1) < timer.deadline
    && time <= preparebound.v + (delay + 1)
  }

  predicate TimelyProposed(time: nat, delay: nat, timer: MessageTimer, leader: Leader) {
    && timer.Running?
    && leader.HonestLeader?
    && leader.send.Some?
    && leader.send.v.when + (delay + 1) + (delay + 1) < timer.deadline
    && time <= leader.send.v.when + (delay + 1)
  }

  predicate Timely(stable: bool, active: bool, time: nat, delay: nat, timer: MessageTimer, leader: Leader, preparebound: Option.T<nat>, commitbound: Option.T<nat>) {
    stable && (
      || TimelyCommitted(commitbound)
      || (active && TimelyPrepared(preparebound, time, delay, timer))
      || (active && TimelyProposed(time, delay, timer, leader)))
  }

  ghost predicate Fair(task: Task, st: State, trans: Transition) {
    if task.StabilizeF? then
      !st.stable ==> trans.Stabilize?
    else if task.TickF? then
      trans.Tick?
    else if task.TerminateF? then
      && Honest(st, task.id)
      && !st.nodes[task.id].v.commit
      // && st.leader.HonestLeader? // new: remove
      // new: weaken st.started.Active?
      && Timely(st.stable, st.started.Active?, st.time, st.delay, st.timer, st.leader, st.preparebound, st.commitbound)
      ==>
      && trans.Terminate?
      && trans.id == task.id
    else
      assert task.RestartF?;
      && Honest(st, task.id)
      && st.nodes[task.id].v.next.None?
      && st.started.Active?
      ==>
      && trans.Restart?
      && trans.id == task.id
  }

  type T<!Value> = Spec.T<State, Transition, Task>

  ghost predicate {:opaque} AllRestartComplete(st: State) {
    forall dest: nat | Honest(st, dest) :: st.nodes[dest].v.next.Some?
  }

  ghost predicate Invar(st: State, trans: Transition) {
    var st' := Next(st, trans);

    && (((trans.Start? && trans.o.Some?) || trans.Advance? || trans.Extend? || trans.Set? || trans.Lock? || trans.Stabilize?) ==> (trans.timely == (st'.leader.HonestLeader? && Timely(st'.stable, st'.started.Active?, st'.time, st'.delay, st'.timer, st'.leader, st'.preparebound, st'.commitbound))))

    // && ((trans.Set? || trans.Lock?) && trans.allq ==> trans.startq.Active?)
    && (trans.Set? && st.leader.HonestLeader? ==> st.leader.send.Some? && (st.leader.send.v.v == trans.v))

    && (trans.Extend? && st.stable && TimelyProposed(st.time, st.delay, st.timer, st.leader) ==> trans.time.Some?)
    && (trans.Extend? && st.stable && TimelyPrepared(st.preparebound, st.time, st.delay, st.timer) ==> trans.time.Some?)
    && (trans.Extend? && trans.time.Some? ==> trans.time.v <= st.time + 1)

    && (trans.Lock? && st.stable && (TimelyProposed(st.time, st.delay, st.timer, st.leader) || TimelyPrepared(st.preparebound, st.time, st.delay, st.timer)) ==> trans.commit.Some?)
    && (trans.Lock? && trans.commit.Some? && st.leader.HonestLeader? ==> st.leader.send.Some?)
    && (trans.Lock? && trans.commit.Some? ==> st.reg.Some?)
    && (trans.Lock? && trans.commit.None? && st.commitmutex.None? ==> (st.timer.Running? && st.time >= st.timer.deadline) || (st.timer.Stopped? && st.commitbound.None?))

    // new
    && (trans.Lock? && trans.commit.Some? ==> (st.reg == trans.commit))
    // && (trans.Lock? && trans.commit.Some? ==> (st.commitmutex.None?)) // XXX false, can be provisional -> unanimous

    && (trans.Terminate? ==> st.commitmutex.Some? && st.commitmutex.v && st.reg.Some?)

    && (trans.Restart? ==> st.restartmutex.Some?)
    && (trans.Restart? && (st.commitmutex.None? || (st.commitmutex.Some? && st.commitmutex.v)) ==> st.reg.Some? && trans.next.AuthEntry?)
    && (trans.Restart? && st.reg.None? ==> !trans.next.AuthEntry?)
    && (trans.Restart? && trans.failq ==> !(st.commitmutex.Some? && st.commitmutex.v))

    // new
    && (trans.Restart? && trans.next.AuthEntry? ==> (st.reg.Some? && trans.next.val == st.reg.v))
    && (trans.Restart? ==> (trans.allq == (Honest(st, trans.id) && st.nodes[trans.id].v.next.None? && AllRestartComplete(st'))))

    && (trans.Tick? && st.stable && st.leader.HonestLeader? && st.leader.send.Some? && st.leader.send.v.when + st.delay < st.time ==> (st.timer.Stopped? || st.preparebound.Some?))
    && (trans.Tick? && st.stable && st.preparebound.Some? && st.preparebound.v + st.delay < st.time ==> (st.timer.Stopped? || st.commitbound.Some?))
    && (trans.Tick? && st.stable && st.restartmutex.Some? && st.restartmutex.v.1 + st.delay < st.time ==> st.restartmutex.v.0 && AllRestartComplete(st))
  }

  ghost function New(delay: nat, leader0: nat, duration0: nat) : T {
    Spec.T(init := Init(delay, leader0, duration0), next := Next, invar := Invar, fair := Fair)
  }
}

// TODO
module RefineToGradecastQuorum {
  import Fn = Function
  import Option
  import Copair
  import Seq
  import Partition

  import Order
  import Orders
  import Inductive = SimpleInductive
  import Abstraction = SimpleSpecAbstraction

  import Shared = SharedCode

  import Concrete = PreGradecast
  import Abstract = GradecastQuorum

  import Proposal
  import EphemeralQuorum
  import LatentQuorum
  import CompoundQuorum
  import VoterQuorum

  function InterpretLeader(st: Proposal.State) : Abstract.Leader<Option.T> {
    if st.honest then
      var send := if st.send.Some? then Option.Some(Abstract.Send(v := st.send.v.v, when := st.send.v.time)) else Option.None;
      Abstract.HonestLeader(send)
    else
      Abstract.FaultyLeader
  }

  function InterpretRegister(dec: EphemeralQuorum.Decision) : Option.T {
    if dec.Undecided? || dec.Failed? then
      Option.None
    else
      Option.Some(dec.v)
  }

  function InterpretCommitMutex(dec: EphemeralQuorum.Decision) : Option.T<bool> {
    if dec.Undecided? then
      Option.None
    else if dec.Failed? then
      Option.Some(false)
    else
      Option.Some(true)
  }

  function InterpretAuthSlot(slot: Option.T<LatentQuorum.AuthSlot>) : Option.T<Abstract.AuthSlot> {
    if slot.None? then
      Option.None
    else
      if slot.v.AuthNull? then
        Option.Some(Abstract.AuthNull)
      else if slot.v.AuthEntry? then
        Option.Some(Abstract.AuthEntry(slot.v.val))
      else
        assert slot.v.AuthOld?;
        Option.Some(Abstract.AuthOld(slot.v.val, slot.v.view))
  }

  function {:opaque} InterpretNodes(cnodes: seq<Option.T<EphemeralQuorum.Node>>, vnodes: seq<Option.T<LatentQuorum.Node>>) : (anodes: seq<Option.T<Abstract.Node>>)
    ensures (|cnodes| == |vnodes|) ==> (|anodes| == |cnodes|)
  {
    if |cnodes| == |vnodes| then
      seq(|cnodes|, (i: nat) requires i < |cnodes| => if cnodes[i].Some? && vnodes[i].Some? then Option.Some(Abstract.Node(commit := cnodes[i].v.done, prev := InterpretAuthSlot(vnodes[i].v.prev), next := InterpretAuthSlot(vnodes[i].v.entry))) else Option.None)
    else
      []
  }

  function InterpretMessageTimer(st: EphemeralQuorum.State) : Abstract.MessageTimer {
    if st.deadline.Some? then
      Abstract.Running(st.deadline.v)
    else
      Abstract.Stopped
  }

  function InterpretStarted(started: LatentQuorum.Phase) : Abstract.Phase {
    if started.Active? then
      Abstract.Active
    else if started.Blocked? then
      Abstract.Blocked
    else
      assert started.Ambivalent?;
      Abstract.Ambivalent
  }

  function InterpretState(st: Concrete.State) : Abstract.State<Option.T> {
    var pst := st.1.0.0;
    Abstract.State(
      view := st.0.view,
      duration0 := pst.duration0,
      leader0 := st.0.leader0,
      delay := pst.delay,
      stable := st.0.stable,
      time := st.0.time,
      started := InterpretStarted(st.1.0.1.phase),
      anystarted := !st.1.0.1.alldormant,
      timer := InterpretMessageTimer(st.1.0.0),
      preparebound := if st.1.0.0.decision.Unanimous? then Option.Some(st.1.0.0.decision.sendt) else Option.None,
      commitbound := if st.1.1.decision.Unanimous? then Option.Some(st.1.1.decision.sendt) else Option.None,
      leader := InterpretLeader(st.0),
      reg := InterpretRegister(st.1.0.0.decision),
      commitmutex := InterpretCommitMutex(st.1.1.decision),
      restartmutex := st.1.0.1.open,
      nodes := InterpretNodes(st.1.1.nodes, st.1.0.1.nodes))
  }

  function InterpretTransition(trans: Concrete.Transition) : Abstract.Transition<Option.T> {
    var delay := 9000; // TODO
    // var TODO := true; // TODO timely
    var TODO := false; // TODO timely
    var irrelevant := false;
    var irrelevantphase := Abstract.Blocked;

    if trans.1.0.1.Done? then
      Abstract.Restart(
        id := trans.1.0.1.id, 
        next := InterpretAuthSlot(Option.Some(trans.1.0.1.entry)).v,
        startq := InterpretStarted(trans.1.0.1.phase),
        restartn := trans.1.0.1.allx,
        failq := trans.1.0.1.nullok,
        allq := trans.1.0.1.allq)
    else if trans.1.1.Done? then
      if (trans.1.0.1.Start? || trans.1.0.1.MaybeOpen?) then
        Abstract.Terminate(trans.1.1.id)
      else
        // unreachable
        Abstract.Terminate(trans.1.1.id)

    else if trans.0.Tick? then
      Abstract.Tick

    else if trans.0.Stabilize? then
      if trans.1.1.Stabilize? && trans.1.0.0.Stabilize? then
        var clock1 := trans.0.clock;
        var clock2 := trans.1.1.clock;
        var clock3 := trans.1.0.0.clock;
        var p1 := clock3.Waiting? && clock2.Waiting? && clock1.Timely? && clock1.deadline + (delay + 1) < clock3.deadline;
        var p2 := clock3.Waiting? && clock2.Timely? && clock2.deadline < clock3.deadline;
        var p3 := clock3.Timely?;
        // Abstract.Stabilize(p1 || p2 || p3)
        Abstract.Stabilize(false)
      else
        // unreachable
        Abstract.Stabilize(irrelevant)

    else if trans.1.0.0.Decide? && (trans.1.0.0.decision.Unanimous? || trans.1.0.0.decision.Provisional?) then
      if trans.1.0.0.decision.Unanimous? then
        var wakeup := trans.1.0.1.Start? && trans.1.0.1.wakeup;
        var prev := if trans.1.0.1.Start? then InterpretAuthSlot(trans.1.0.1.prev) else Option.None;
        var id := if trans.1.0.1.Start? then trans.1.0.1.id else 0;
        Abstract.Set(id := id, v := trans.1.0.0.decision.v, allq := true, wakeup := wakeup, prev := prev, timely := TODO)
      else if trans.1.0.0.decision.Provisional? then
        var startq := if (trans.1.0.1.Start? || trans.1.0.1.MaybeOpen?) then InterpretStarted(trans.1.0.1.phase) else Abstract.Blocked;
        var wakeup := trans.1.0.1.Start? && trans.1.0.1.wakeup;
        var prev := if trans.1.0.1.Start? then InterpretAuthSlot(trans.1.0.1.prev) else Option.None;
        var id := if trans.1.0.1.Start? then trans.1.0.1.id else 0;
        Abstract.Set(id := id, v := trans.1.0.0.decision.v, allq := false, wakeup := wakeup, prev := prev, timely := TODO)
      else
        assert false;
        Abstract.Noop

    else if trans.1.1.Decide? && !trans.1.1.decision.Undecided? then
      var deadp := if trans.1.0.0.Timeout? then Option.Some(trans.1.0.0.deadline) else Option.None;
      var startq := if (trans.1.0.1.Start? || trans.1.0.1.MaybeOpen?) then InterpretStarted(trans.1.0.1.phase) else Abstract.Blocked;
      var wakeup := trans.1.0.1.Start? && trans.1.0.1.wakeup;
      var prev := if trans.1.0.1.Start? then InterpretAuthSlot(trans.1.0.1.prev) else Option.None;
      var id := if trans.1.0.1.Start? then trans.1.0.1.id else 0;
      if trans.1.1.decision.Unanimous? then
        Abstract.Lock(id := id, global := false, commit := Option.Some(trans.1.1.decision.v), allq := true, startq := irrelevantphase, restartn := irrelevant, wakeup := wakeup, prev := prev, timely := TODO)
      else if trans.1.1.decision.Provisional? then
        Abstract.Lock(id := id, global := false, commit := Option.Some(trans.1.1.decision.v), allq := false, startq := irrelevantphase, restartn := irrelevant, wakeup := wakeup, prev := prev, timely := TODO)
      else if trans.1.1.decision.Failed? then
        if trans.1.0.1.Set? || trans.1.0.1.Done? || (trans.1.0.1.MaybeOpen? && trans.1.0.1.open) then
          Abstract.Lock(id := id, global := trans.1.1.global, commit := Option.None, allq := false, startq := startq, restartn := trans.1.0.1.allx, wakeup := wakeup, prev := prev, timely := false)
        else
          // unreachable
          if trans.1.0.1.Noop? then // added to simplify bref refinement
            Abstract.Lock(id := id, global := trans.1.1.global, commit := Option.None, allq := false, startq := startq, restartn := irrelevant, wakeup := wakeup, prev := prev, timely := false)
          else
            Abstract.Noop
      else
        assert false;
        Abstract.Noop

    else if trans.1.0.0.Timeout? || trans.1.1.Timeout? then // || trans.1.0.0.Decide? || trans.1.1.Decide? then
      var global := if trans.1.0.0.Timeout? then trans.1.0.0.global else trans.1.1.global;
      var startq := if (trans.1.0.1.Start? || trans.1.0.1.MaybeOpen?) then InterpretStarted(trans.1.0.1.phase) else Abstract.Blocked;
      var wakeup := trans.1.0.1.Start? && trans.1.0.1.wakeup;
      var prev := if trans.1.0.1.Start? then InterpretAuthSlot(trans.1.0.1.prev) else Option.None;
      var id := if trans.1.0.1.Start? then trans.1.0.1.id else 0;
      var open := trans.1.0.1.Set? || (trans.1.0.1.MaybeOpen? && trans.1.0.1.open);
      var deadline := if trans.1.0.0.Timeout? then trans.1.0.0.deadline else trans.1.1.deadline;
      // if (trans.1.0.0.Timeout? != trans.1.1.Timeout?) || (trans.1.0.0.hasq != trans.1.1.hasq) then
      //   // TODO should be unreachable
      //   Abstract.Noop
      if trans.1.0.1.MaybeOpen? || trans.1.0.1.Done? || trans.1.0.1.Set? then
        Abstract.Extend(
          id := id,
          global := global,
          time := deadline,
          restartq := open,
          restartn := trans.1.0.1.allx,
          startq := startq,
          wakeup := wakeup,
          prev := prev,
          timely := TODO)
      else
        Abstract.Extend(
          id := id,
          global := global,
          time := deadline,
          restartq := open,
          restartn := false,
          startq := startq,
          wakeup := wakeup,
          prev := prev,
          timely := TODO)

    else if trans.0.Set? then
      var startq := if (trans.1.0.1.Start? || trans.1.0.1.MaybeOpen?) then InterpretStarted(trans.1.0.1.phase) else Abstract.Blocked;
      var wakeup := trans.1.0.1.Start? && trans.1.0.1.wakeup;
      var prev := if trans.1.0.1.Start? then InterpretAuthSlot(trans.1.0.1.prev) else Option.None;
      Abstract.Start(id := trans.0.id, o := Option.Some(trans.0.v), startq := startq, wakeup := wakeup, prev := prev, timely := TODO)
    else if trans.1.0.1.Start? then
      var startq := InterpretStarted(trans.1.0.1.phase);
      var wakeup := trans.1.0.1.Start? && trans.1.0.1.wakeup;
      var prev := if trans.1.0.1.Start? then InterpretAuthSlot(trans.1.0.1.prev) else Option.None;
      Abstract.Start(id := trans.1.0.1.id, o := Option.None, startq := startq, wakeup := wakeup, prev := prev, timely := irrelevant) // arg ignored
    else if trans.1.0.1.MaybeOpen? then
      var startq := InterpretStarted(trans.1.0.1.phase);
      Abstract.Advance(startq, !trans.1.0.1.openm, trans.1.0.1.allx, irrelevant) // arg ignored

    else
      Abstract.Noop
  }

  ghost function {:opaque} WaitingForPrepares(st: Concrete.State) : (res: seq<bool>)
    ensures |st.1.0.0.nodes| == |res|
  {
    seq(|st.1.0.0.nodes|, (id: nat) requires id < |st.1.0.0.nodes| => st.1.0.0.nodes[id].Some? && !st.1.0.0.nodes[id].v.done)
  }

  ghost function WaitingForPropose(st: Concrete.State) : (res: seq<bool>)
    ensures |st.0.nodes| == |res|
  {
    Proposal.ReceivedNoProposal(st.0.nodes)
  }

  ghost function Measure<Value, Carrier>(
    less: Order.T<Carrier>,
    task: Abstract.Task,
    st: Concrete.State<Value>,
    trans: Concrete.Transition<Value>,
    mu: Concrete.Task -> Carrier)
    : (nat, nat, Carrier)
  {
    if task.StabilizeF? then
      (0, 0, mu(Copair.I0(Proposal.StabilizeF)))
    else if task.TickF? then
      (0, 0, mu(Copair.I0(Proposal.TickF)))
    else if task.TerminateF? then
      if st.1.1.decision.Unanimous? then
        (0, 0, mu(Copair.I1(Copair.I1(EphemeralQuorum.DoneF(task.id)))))
      else if st.1.0.0.decision.Unanimous? then
        var running := WaitingForPrepares(st);
        var left := Partition.Count(running);
        var id := Seq.Find(running);
        (1, left, mu(Copair.I1(Copair.I0(Copair.I0(EphemeralQuorum.DoneF(id))))))
      else
        var running := WaitingForPropose(st);
        var left := Partition.Count(running);
        var id := Seq.Find(running);
        (2, left, mu(Copair.I0(Proposal.DoneF(id))))
    else
      assert task.RestartF?;
      (0, 0, mu(Copair.I1(Copair.I0(Copair.I1(LatentQuorum.DoneF(task.id))))))
  }

  ghost predicate {:opaque} HonestMatch(st: Concrete.State) {
    && (|st.0.nodes| == |st.1.0.0.nodes|)
    && (|st.0.nodes| == |st.1.0.1.nodes|)
    && (|st.0.nodes| == |st.1.1.nodes|)
    && (forall i: nat | i < |st.0.nodes| ::
      && (st.0.nodes[i].Some? == st.1.0.0.nodes[i].Some?)
      && (st.0.nodes[i].Some? == st.1.0.1.nodes[i].Some?)
      && (st.0.nodes[i].Some? == st.1.1.nodes[i].Some?))
  }

  ghost predicate {:opaque} HonestProposalMatch<Value>(st: Proposal.State) {
    forall i: nat | Proposal.Honest(st, i) && st.nodes[i].v.recv.Some? :: st.send.Some? && st.nodes[i].v.recv.v == st.send.v.v
  }

  ghost predicate Invar(st: Concrete.State) {
    // follows from init
    && Concrete.SomeHonest(st)
    && HonestMatch(st)

    // needed for liveness
    && ((WaitingForPrepares(st) == Partition.NoneN(|st.1.0.0.nodes|)) ==> (st.1.1.decision.Unanimous? || st.1.1.deadline.None?))
    // && ((WaitingForPrepares(st) == Partition.NoneN(|st.1.0.0.nodes|)) ==> (st.1.1.deadline.None?))

    // ~needed for liveness~ needed for safety (invar)
    && (st.0.honest && (WaitingForPropose(st) == Partition.NoneN(|st.0.nodes|)) ==> (st.1.0.0.decision.Unanimous? || st.1.0.0.deadline.None?))

    // needed for safety (eq)
    && (if st.1.0.0.decision.Undecided? || st.1.0.0.decision.Failed? then st.1.0.1.reg.None? else st.1.0.1.reg == Option.Some(st.1.0.0.decision.v))
    && ((st.1.1.decision.Provisional? || st.1.1.decision.Unanimous?) ==> (st.1.0.0.decision.Provisional? || st.1.0.0.decision.Unanimous?))
    && (st.1.0.1.status.Fixed? ==> (st.1.1.decision.Provisional? || st.1.1.decision.Unanimous?))

    && (EphemeralQuorum.AllHonestComplete(st.1.0.0) && st.1.1.deadline.Some? ==> st.1.1.decision.Unanimous?)

    && (st.1.1.decision.Undecided? == st.1.0.1.status.Default?)
    && (st.1.1.decision.Failed? == st.1.0.1.status.NullOk?)

    && (st.1.1.decision.Failed? ==> st.1.0.1.open.Some?)

    && (st.1.0.0.decision.Failed? ==> st.1.0.0.deadline.None?)
    && (st.1.1.decision.Failed? ==> st.1.1.deadline.None?)

    && (st.1.0.1.reg.Some? == (st.1.0.0.decision.Provisional? || st.1.0.0.decision.Unanimous?))
    // && (st.1.0.1.reg.Some? ==> st.1.0.1.reg.v == st.1.0.0.decision.v)

    && (st.0.time == st.1.0.0.time)
    && (st.0.time == st.1.0.1.time)
    && (st.0.time == st.1.1.time)

    && (st.0.stable == st.1.0.0.stable)
    && (st.0.stable == st.1.0.1.stable)
    && (st.0.stable == st.1.1.stable)

    && (st.0.delay == st.1.0.0.delay)
    && (st.0.delay == st.1.0.1.delay)
    && (st.0.delay == st.1.1.delay)

    && (|st.0.nodes| == |st.1.0.0.nodes|)
    && (|st.0.nodes| == |st.1.0.1.nodes|)
    && (|st.0.nodes| == |st.1.1.nodes|)

    && (st.0.view == st.1.0.0.view)
    && (st.0.view == st.1.1.view)
    
    && (st.1.0.0.duration0 == st.1.1.duration0)

    && (st.0.honest ==> HonestProposalMatch(st.0))

    && (st.1.0.0.deadline == st.1.1.deadline)

    // && (st.1.0.0.deadline.Some? ==> st.1.0.1.phase.Blocked?) // XXX false
    && (st.1.0.0.deadline.Some? ==> st.1.0.1.open.None?)

    && ((st.1.0.0.decision.Provisional? || st.1.0.0.decision.Unanimous?) && st.0.honest ==> st.0.send.Some?)

    && ((st.1.1.decision.Provisional? || st.1.1.decision.Unanimous?) ==> (st.1.0.0.decision.Provisional? || st.1.0.0.decision.Unanimous?) && (st.1.1.decision.v == st.1.0.0.decision.v))

    // && (st.1.0.0.decision.Unanimous? ==> st.preparebound.Some
  }

  type Refinement<!Value(!new), !Carrier(!new)> = Inductive.Refinement<
    Concrete.State<Value>,
    Concrete.Transition<Value>,
    Concrete.Task,
    Carrier,
    Abstract.State<Option.T<Value>>,
    Abstract.Transition<Option.T<Value>>,
    Abstract.Task,
    (nat, nat, Carrier)>

  ghost function New<Value(!new), Carrier(!new)>(delay: nat) : Refinement {
    Inductive.Refinement(
      lessf := Orders.NatNatThen,
      interp := Abstraction.T(InterpretState, InterpretTransition),
      measure := Measure,
      invar := Invar)
  }

  lemma SoundnessInvar<Value(!new), Carrier(!new)>(delay: nat, leader0: nat, duration0: nat, st: Concrete.State, trans: Concrete.Transition)
    requires New<Value, Carrier>(delay).invar(st)
    requires Concrete.New(delay, leader0, duration0).invar(st, trans)
    requires InterpretTransition(trans).Restart? ==> Abstract.Next(InterpretState(st), InterpretTransition(trans)) == InterpretState(Concrete.New(delay, leader0, duration0).next(st, trans))
    ensures Abstract.New(delay, leader0, duration0).invar(InterpretState(st), InterpretTransition(trans))
  {
    var ast := InterpretState(st);
    var atrans := InterpretTransition(trans);
    var ast' := Abstract.Next(ast, atrans);

    assume {:axiom} (((atrans.Start? && atrans.o.Some?) || atrans.Advance? || atrans.Extend? || atrans.Set? || atrans.Lock? || atrans.Stabilize?) ==> (atrans.timely == (ast'.leader.HonestLeader? && Abstract.Timely(ast'.stable, ast'.started.Active?, ast'.time, ast'.delay, ast'.timer, ast'.leader, ast'.preparebound, ast'.commitbound))));

    assert (trans.1.0.1.Done? && (st.1.1.decision.Provisional? || st.1.1.decision.Unanimous?) ==> trans.1.0.1.entry.AuthEntry?);

    assert Proposal.Invar(st.0, trans.0);
    if trans.0.Tick? && st.0.stable && st.0.honest && st.0.send.Some? && st.0.send.v.time + st.0.delay < st.0.time {
      assert (Proposal.ReceivedNoProposal(st.0.nodes) == Partition.NoneN(|st.0.nodes|));
      assert (WaitingForPropose(st) == Partition.NoneN(|st.0.nodes|));
    }

    if atrans.Tick? && ast.stable && ast.restartmutex.Some? && ast.restartmutex.v.1 + ast.delay < ast.time {
      assert Abstract.AllRestartComplete(ast) by {
        reveal Abstract.AllRestartComplete();
        reveal InterpretNodes();
        reveal LatentQuorum.AllHonestComplete();
      }
    }

    if atrans.Restart? {
      var st' := Concrete.New(delay, leader0, duration0).next(st, trans);
      assert trans.1.0.1.allq == (st.1.0.1.nodes[trans.1.0.1.id].v.entry.None? && LatentQuorum.AllHonestComplete(st'.1.0.1));
      assert Abstract.Honest(ast, atrans.id) by {
        reveal InterpretNodes();
        reveal HonestMatch();
        assert LatentQuorum.Honest(st.1.0.1, trans.1.0.1.id);
        assert EphemeralQuorum.Honest(st.1.1, trans.1.0.1.id);
      }
      assert st.1.0.1.nodes[trans.1.0.1.id].v.entry.None? == ast.nodes[atrans.id].v.next.None? by {
        reveal InterpretNodes();
      }

      assert Abstract.AllRestartComplete(ast') == LatentQuorum.AllHonestComplete(st'.1.0.1) by {
        assert ast' == InterpretState(st');
        reveal Abstract.AllRestartComplete();
        reveal InterpretNodes();
        reveal LatentQuorum.AllHonestComplete();

        if Abstract.AllRestartComplete(ast') {
          forall dest: nat | LatentQuorum.Honest(st'.1.0.1, dest)
            ensures st'.1.0.1.nodes[dest].v.entry.Some?
          {
            reveal HonestMatch();
            assert LatentQuorum.Honest(st.1.0.1, trans.1.0.1.id);
            assert EphemeralQuorum.Honest(st.1.1, trans.1.0.1.id);
            assert Abstract.Honest(ast', dest);
            assert ast'.nodes[dest].v.next.Some?;
          }
        }

        assert Abstract.AllRestartComplete(ast') ==> LatentQuorum.AllHonestComplete(st'.1.0.1);
        assert Abstract.AllRestartComplete(ast') <== LatentQuorum.AllHonestComplete(st'.1.0.1);
      }

      assert atrans.allq == (Abstract.Honest(ast, atrans.id) && ast.nodes[atrans.id].v.next.None? && Abstract.AllRestartComplete(ast')) by {
        reveal Abstract.AllRestartComplete();
        reveal InterpretNodes();
        reveal LatentQuorum.AllHonestComplete();
      }
    }

    if atrans.Lock? && atrans.commit.Some? {
      var st' := Concrete.New(delay, leader0, duration0).next(st, trans);
      SoundnessNext<Value, Carrier>(delay, leader0, duration0, st, trans);
    }

    assert Abstract.Invar(ast, atrans);
  }

  lemma SoundnessNextHonestMatch<Value(!new), Carrier(!new)>(delay: nat, leader0: nat, duration0: nat, st: Concrete.State, trans: Concrete.Transition, st': Concrete.State)
    requires HonestMatch(st)
    requires Concrete.New(delay, leader0, duration0).invar(st, trans)
    requires st' == Concrete.New(delay, leader0, duration0).next(st, trans)
    ensures HonestMatch(st')
  {
    reveal HonestMatch();
  }

  lemma SoundnessNextSomeHonest<Value(!new), Carrier(!new)>(delay: nat, leader0: nat, duration0: nat, st: Concrete.State, trans: Concrete.Transition, st': Concrete.State)
    requires New<Value, Carrier>(delay).invar(st)
    requires Concrete.New(delay, leader0, duration0).invar(st, trans)
    requires st' == Concrete.New(delay, leader0, duration0).next(st, trans)
    ensures Concrete.SomeHonest(st')
  {
    reveal Concrete.SomeHonest();
    var i: nat :| i < |st.1.0.0.nodes| && st.1.0.0.nodes[i].Some?;
    assert i < |st'.1.0.0.nodes| && st'.1.0.0.nodes[i].Some?;
  }

  lemma SoundnessNextHonest<Value(!new), Carrier(!new)>(delay: nat, leader0: nat, duration0: nat, st: Concrete.State, trans: Concrete.Transition, st': Concrete.State)
    requires New<Value, Carrier>(delay).invar(st)
    requires Concrete.New(delay, leader0, duration0).invar(st, trans)
    requires st' == Concrete.New(delay, leader0, duration0).next(st, trans)
    ensures HonestMatch(st')
    ensures Concrete.SomeHonest(st')
  {
    SoundnessNextHonestMatch<Value, Carrier>(delay, leader0, duration0, st, trans, st');
    SoundnessNextSomeHonest<Value, Carrier>(delay, leader0, duration0, st, trans, st');
  }

  lemma SoundnessNextHonestProposal<Value(!new), Carrier(!new)>(delay: nat, leader0: nat, duration0: nat, st: Concrete.State, trans: Concrete.Transition, st': Concrete.State)
    requires New<Value, Carrier>(delay).invar(st)
    requires Concrete.New(delay, leader0, duration0).invar(st, trans)
    requires st' == Concrete.New(delay, leader0, duration0).next(st, trans)
    ensures st'.0.honest ==> HonestProposalMatch(st'.0)
  {
    assert st'.0.honest ==> HonestProposalMatch(st'.0) by {
      reveal HonestProposalMatch();
    }
  }

  lemma SoundnessNextPrepareCompleteDecision<Value(!new), Carrier(!new)>(delay: nat, leader0: nat, duration0: nat, st: Concrete.State, trans: Concrete.Transition, st': Concrete.State)
    requires New<Value, Carrier>(delay).invar(st)
    requires Concrete.New(delay, leader0, duration0).invar(st, trans)
    requires st' == Concrete.New(delay, leader0, duration0).next(st, trans)
    ensures EphemeralQuorum.AllHonestComplete(st'.1.0.0) && st'.1.1.deadline.Some? ==> st'.1.1.decision.Unanimous?
  {
    if EphemeralQuorum.AllHonestComplete(st'.1.0.0) && st'.1.1.deadline.Some? {
      if EphemeralQuorum.AllHonestComplete(st.1.0.0) && st.1.1.deadline.Some? {
        assert st.1.1.decision.Unanimous?;
        assert st'.1.1.decision.Unanimous?;
      } else {
        if !st.1.1.deadline.Some? {
          assert !st'.1.1.deadline.Some?;
        }
        assert !EphemeralQuorum.AllHonestComplete(st.1.0.0);

        reveal EphemeralQuorum.AllHonestComplete();

        var honest' := Shared.MapSome(st'.1.0.0.nodes);
        var done' := EphemeralQuorum.MapDone(st'.1.0.0.nodes);
        assert honest' == done' by {
          reveal EphemeralQuorum.MapDone();
        }

        assert trans.1.0.0.Done? && trans.1.0.0.allq;
        assert st'.1.1.decision.Unanimous?;
      }
    }
  }

  lemma SoundnessNext<Value(!new), Carrier(!new)>(delay: nat, leader0: nat, duration0: nat, st: Concrete.State, trans: Concrete.Transition)
    requires New<Value, Carrier>(delay).invar(st)
    requires Concrete.New(delay, leader0, duration0).invar(st, trans)
    ensures New<Value, Carrier>(delay).invar(Concrete.New(delay, leader0, duration0).next(st, trans))
  {
    var st' := Concrete.New(delay, leader0, duration0).next(st, trans);

    SoundnessNextHonest<Value, Carrier>(delay, leader0, duration0, st, trans, st');
    assert HonestMatch(st');
    assert Concrete.SomeHonest(st');

    assert (st.1.0.1.status.Fixed? ==> (st.1.1.decision.Provisional? || st.1.1.decision.Unanimous?));

    SoundnessNextPrepareCompleteDecision<Value, Carrier>(delay, leader0, duration0, st, trans, st');

    if trans.1.0.1.Fix? && trans.1.0.1.fixed {
      assert st'.1.0.1.status.Fixed?;
      assert (st'.1.1.decision.Provisional? || st'.1.1.decision.Unanimous?);
      assert (st'.1.0.1.status.Fixed? == (st'.1.1.decision.Provisional? || st'.1.1.decision.Unanimous?));
    } else {
      if (st.1.1.decision.Provisional? || st.1.1.decision.Unanimous?) {
        assert (st'.1.1.decision.Provisional? || st'.1.1.decision.Unanimous?) == (st.1.1.decision.Provisional? || st.1.1.decision.Unanimous?);
        assert (st'.1.0.1.status.Fixed? ==> (st'.1.1.decision.Provisional? || st'.1.1.decision.Unanimous?));
      } else {
        assert (st'.1.0.1.status.Fixed? ==> (st'.1.1.decision.Provisional? || st'.1.1.decision.Unanimous?));
      }
    }

    if st'.1.0.0.decision.Undecided? || st'.1.0.0.decision.Failed? {
      assert st.1.0.0.decision.Undecided? || st.1.0.0.decision.Failed?;
      assert st.1.0.1.reg.None?;
      assert ((trans.1.0.1.Assign?) && trans.1.0.1.v.Some?) == (trans.1.0.0.Decide? && (trans.1.0.0.decision.Provisional? || trans.1.0.0.decision.Unanimous?));
      assert st'.1.0.1.reg.None?;
    } else {
      assert st'.1.0.1.reg == Option.Some(st'.1.0.0.decision.v);
    }

    SoundnessNextHonestProposal<Value, Carrier>(delay, leader0, duration0, st, trans, st');

    assert (st.0.honest && (WaitingForPropose(st) == Partition.NoneN(|st.0.nodes|)) ==> (st.1.0.0.decision.Unanimous? || st.1.0.0.deadline.None?));

    if st'.0.honest && (WaitingForPropose(st') == Partition.NoneN(|st'.0.nodes|)) {
      if (WaitingForPropose(st) == Partition.NoneN(|st.0.nodes|)) {
        assert (st'.1.0.0.decision.Unanimous? || st'.1.0.0.deadline.None?);
      } else {
        reveal Proposal.ReceivedNoProposal();
        reveal Partition.NoneN();
        assert trans.0.Receive?;
        reveal Proposal.MapReceived();
        forall i: nat | i < |st'.0.nodes|
          ensures Shared.MapSome(st'.0.nodes)[i] == Proposal.MapReceived(st'.0.nodes, trans.0.v)[i]
        {
          if Shared.MapSome(st'.0.nodes)[i] {
            assert !WaitingForPropose(st')[i];
            assert !Proposal.ReceivedNoProposal(st'.0.nodes)[i];
            reveal HonestProposalMatch();
            assert Proposal.MapReceived(st'.0.nodes, trans.0.v)[i];
          }
        }
        assert (Shared.MapSome(st'.0.nodes) == Proposal.MapReceived(st'.0.nodes, trans.0.v));
        assert trans.0.allq;
        assert (st'.1.0.0.decision.Unanimous? || st'.1.0.0.deadline.None?);
      }
    }

    if (WaitingForPrepares(st') == Partition.NoneN(|st'.1.0.0.nodes|)) {
      if (WaitingForPrepares(st) == Partition.NoneN(|st.1.0.0.nodes|)) {
        assert ((st'.1.1.decision.Unanimous? || st'.1.1.deadline.None?));
      } else {
        reveal WaitingForPrepares();
        var id: nat :| id < |st.1.0.0.nodes| && st.1.0.0.nodes[id] != st'.1.0.0.nodes[id];
        assert trans.1.0.0.Done? && (trans.1.0.0.id == id);
        assert trans.1.0.0.allq by {
          var honest := Shared.MapSome(st'.1.0.0.nodes);
          var done' := EphemeralQuorum.MapDone(st'.1.0.0.nodes);
          reveal EphemeralQuorum.MapDone();
          forall i: nat | i < |st'.1.0.0.nodes| && st'.1.0.0.nodes[i].Some?
            ensures done'[i]
          {
            reveal Partition.NoneN();
            assert !WaitingForPrepares(st')[i];
            assert st'.1.0.0.nodes[i].v.done;
          }
          assert honest == done';
        }
        assert ((st'.1.1.decision.Unanimous? || st'.1.1.deadline.None?));
      }
    }

    assert Invar(st');
  }

  lemma SoundnessLocalRestart<Value(!new), Carrier(!new)>(delay: nat, leader0: nat, duration0: nat, st: Concrete.State, trans: Concrete.Transition)
    requires InterpretTransition(trans).Restart?
    ensures Inductive.RefinesLocal(Inductive.SafeCore(New<Value, Carrier>(delay)), Concrete.New(delay, leader0, duration0), Abstract.New(delay, leader0, duration0), st, trans)
  {
    var cspec := Concrete.New(delay, leader0, duration0);
    var aspec := Abstract.New(delay, leader0, duration0);

    var ref := Inductive.SafeCore(New<Value, Carrier>(delay));
    var ast := ref.interp.st(st);
    var atrans := ref.interp.trans(trans);

    var st' := cspec.next(st, trans);
    var ast' := ref.interp.st(st');

    if ref.invar(st) && cspec.invar(st, trans) {
      // TODO make invar

      SoundnessNext<Value, Carrier>(delay, leader0, duration0, st, trans);
      assert st'.1.0.0.deadline.Some? == st'.1.1.deadline.Some?;
      assert st'.1.0.0.deadline == st'.1.1.deadline;

      assert trans.1.0.1.Done?;
      reveal InterpretNodes();

      if !Abstract.Honest(ast, atrans.id) {
        assert !LatentQuorum.Honest(st.1.0.1, trans.1.0.1.id) by {
          reveal HonestMatch();
        }
      }

      assert st'.0 == st.0;
      if trans.1.0.1.phase.Active? {
        // TODO need to add a started_allq to trans.1.0.1.Done?
        // TODO atrans.Restart? must update started with a corresp. allq
        assert atrans.startq.Active?;

        if Abstract.Honest(ast, atrans.id) {
          assert st'.1.0.1.phase.Active?;
          assert ast'.started.Active?;
          assert aspec.next(ast, atrans).started.Active?;
          assert (ast'.started == aspec.next(ast, atrans).started);
        } else {
          assert !Abstract.Honest(ast, atrans.id);
          assert atrans.id == trans.1.0.1.id;
          assert !LatentQuorum.Honest(st.1.0.1, trans.1.0.1.id) by {
            reveal HonestMatch();
            assert Abstract.Honest(ast, atrans.id) == (atrans.id < |ast.nodes| && ast.nodes[atrans.id].Some?);
            assert |st.1.1.nodes| == |st.1.0.1.nodes|;
            assert |ast.nodes| == |st.1.1.nodes|;

            assert atrans.id >= |st.1.1.nodes| || st.1.1.nodes[atrans.id].None?;
          }
          assert ast'.started == ast.started;
          assert aspec.next(ast, atrans).started == ast.started;
          assert (ast'.started == aspec.next(ast, atrans).started);
        }
        assert (ast'.started == aspec.next(ast, atrans).started);
      } else {
        assert (ast'.started == aspec.next(ast, atrans).started);
      }
      assert (ast'.timer == aspec.next(ast, atrans).timer);
      if Abstract.Honest(ast, atrans.id) {
        assert (ast'.nodes[atrans.id].v.commit == aspec.next(ast, atrans).nodes[atrans.id].v.commit);
        
        // assert ast'.nodes[atrans.id].v.next.Some?;
        // assert aspec.next(ast, atrans).nodes[atrans.id].v.next.Some?;

        if atrans.next.AuthEntry? {
          // if ast.nodes[atrans.id].v.next.None? {
          //   assert ast.reg.Some?;
          //   if ast.commitmutex.Some? {
          //     assert ast.commitmutex.v;
          //   }
          //   assert (ast.commitmutex.None? || (ast.commitmutex.Some? && ast.commitmutex.v));
          //   assert (ast'.nodes[atrans.id].v.next.Some? == aspec.next(ast, atrans).nodes[atrans.id].v.next.Some?);
          // } else {
          //   assert (ast'.nodes[atrans.id].v.next.Some? == aspec.next(ast, atrans).nodes[atrans.id].v.next.Some?);
          // }
        } else if atrans.next.AuthOld? {
          var honest := Shared.MapSome(st.1.0.1.nodes);
          var ahonest := Shared.MapSome(ast.nodes);
          var part := LatentQuorum.NodesNotPastView(st.1.0.1.nodes, trans.1.0.1.entry.view);
          var apart := Abstract.NodesNotPastView(ast.nodes, atrans.next.view);

          assert |st.1.1.nodes| == |st.1.0.1.nodes|;

          assert honest == ahonest by {
            // reveal Shared.MapSome();
            reveal InterpretNodes();
            reveal HonestMatch();
          }

          assert part == apart by {
            reveal InterpretNodes();
            reveal LatentQuorum.NodesNotPastView();
            reveal Abstract.NodesNotPastView();
            forall i: nat | i < |part|
              ensures part[i] == apart[i]
            {
              assert honest[i] == ahonest[i];
              // reveal Shared.MapSome();
            }
          }

          // assert Abstract.ViewsBoundedBelow(ast.nodes, atrans.next.view) == LatentQuorum.ViewsBoundedBelow(st.1.0.1.nodes, trans.1.0.1.entry.view);
          assert (ast'.nodes[atrans.id].v.next.Some? == aspec.next(ast, atrans).nodes[atrans.id].v.next.Some?);
        // } else {
        //   assert (ast'.nodes[atrans.id].v.next.Some? == aspec.next(ast, atrans).nodes[atrans.id].v.next.Some?);
        }

        assert (ast'.nodes[atrans.id].v.next.Some? == aspec.next(ast, atrans).nodes[atrans.id].v.next.Some?);
        // assume false;

        if ast.nodes[atrans.id].v.next.None? {
          assert if st.1.0.0.decision.Undecided? || st.1.0.0.decision.Failed? then st.1.0.1.reg.None? else st.1.0.1.reg == Option.Some(st.1.0.0.decision.v);
          assert st.1.0.1.reg == InterpretState(st).reg;
          assert st.1.0.1.reg == ast.reg;
          assert (st.1.1.decision.Provisional? || st.1.1.decision.Unanimous?) ==> (st.1.0.0.decision.Provisional? || st.1.0.0.decision.Unanimous?);
          assert (st.1.1.decision.Provisional? || st.1.1.decision.Unanimous?) ==> InterpretState(st).reg.Some?;
          assert (ast.commitmutex.Some? && ast.commitmutex.v) ==> ast.reg.Some?;

          assert st.1.0.1.status.Fixed? ==> (st.1.1.decision.Provisional? || st.1.1.decision.Unanimous?);
          assert st.1.0.1.status.Fixed? ==> (ast.commitmutex.Some? && ast.commitmutex.v);

          if trans.1.0.1.entry.AuthEntry? {
            if (ast.commitmutex.Some? && ast.commitmutex.v) {
              assert (ast'.nodes[atrans.id].v.next == aspec.next(ast, atrans).nodes[atrans.id].v.next);
            } else {
              assert (ast'.nodes[atrans.id].v.next == aspec.next(ast, atrans).nodes[atrans.id].v.next);
            }

            assert (ast'.nodes[atrans.id].v.next == aspec.next(ast, atrans).nodes[atrans.id].v.next);
          } else {
            if ast.reg.Some? {
              assert (ast'.nodes[atrans.id].v.next == aspec.next(ast, atrans).nodes[atrans.id].v.next);
            } else {
              assert (ast'.nodes[atrans.id].v.next == aspec.next(ast, atrans).nodes[atrans.id].v.next);
            }
          }
        } else {
          assert (ast'.nodes[atrans.id].v.next == aspec.next(ast, atrans).nodes[atrans.id].v.next);
        }
        assert (ast'.nodes[atrans.id] == aspec.next(ast, atrans).nodes[atrans.id]);
      }
      assert (ast'.nodes == aspec.next(ast, atrans).nodes);
      assert (ast' == aspec.next(ast, atrans));

      SoundnessInvar<Value, Carrier>(delay, leader0, duration0, st, trans);
    }
  }

  lemma SoundnessLocalTerminate<Value(!new), Carrier(!new)>(delay: nat, leader0: nat, duration0: nat, st: Concrete.State, trans: Concrete.Transition)
    requires InterpretTransition(trans).Terminate?
    ensures Inductive.RefinesLocal(Inductive.SafeCore(New<Value, Carrier>(delay)), Concrete.New(delay, leader0, duration0), Abstract.New(delay, leader0, duration0), st, trans)
  {
    var cspec := Concrete.New(delay, leader0, duration0);
    var aspec := Abstract.New(delay, leader0, duration0);

    var ref := Inductive.SafeCore(New<Value, Carrier>(delay));
    var ast := ref.interp.st(st);
    var atrans := ref.interp.trans(trans);

    var st' := cspec.next(st, trans);
    var ast' := ref.interp.st(st');

    if ref.invar(st) && cspec.invar(st, trans) {
      // TODO make invar

      SoundnessNext<Value, Carrier>(delay, leader0, duration0, st, trans);
      assert st'.1.0.0.deadline.Some? == st'.1.1.deadline.Some?;
      assert st'.1.0.0.deadline == st'.1.1.deadline;

      reveal InterpretNodes();

      assert st'.0 == st.0;
      assert st'.1.0.0 == st.1.0.0;

      assert !trans.1.0.1.Done?;
      assert trans.1.1.Done?;
      assert (ast'.timer == aspec.next(ast, atrans).timer);
      if Abstract.Honest(ast, atrans.id) {
        assert (ast'.nodes[atrans.id].v.commit == aspec.next(ast, atrans).nodes[atrans.id].v.commit);
        assert (ast'.nodes[atrans.id].v.next == aspec.next(ast, atrans).nodes[atrans.id].v.next);
        assert (ast'.nodes[atrans.id] == aspec.next(ast, atrans).nodes[atrans.id]);
      }
      assert (ast'.nodes == aspec.next(ast, atrans).nodes);
      assert (ast'.commitmutex == aspec.next(ast, atrans).commitmutex);
      assert (ast'.started == aspec.next(ast, atrans).started) by {
        reveal HonestMatch();
        if trans.1.0.1.Start? || trans.1.0.1.MaybeOpen? || trans.1.0.1.Done? {
          assert st.1.0.1.phase.Active? ==> trans.1.0.1.phase.Active?;
        }
        assert trans.1.1.Done? ==> Abstract.Honest(ast, trans.1.1.id);
        assert Abstract.Honest(ast, atrans.id);
        if (trans.1.0.1.Start? || trans.1.0.1.MaybeOpen? || trans.1.0.1.Done?) && trans.1.0.1.phase.Active? {
          assert (ast'.started == aspec.next(ast, atrans).started);
        } else {
          assert ast'.started.Active? == st'.1.0.1.phase.Active?;
          assert (ast'.started == aspec.next(ast, atrans).started);
        }
      }          
      assert (ast' == aspec.next(ast, atrans));
    }
  }

  lemma SoundnessLocal<Value(!new), Carrier(!new)>(delay: nat, leader0: nat, duration0: nat, st: Concrete.State, trans: Concrete.Transition)
    ensures Inductive.RefinesLocal(Inductive.SafeCore(New<Value, Carrier>(delay)), Concrete.New(delay, leader0, duration0), Abstract.New(delay, leader0, duration0), st, trans)
  {
    var cspec := Concrete.New(delay, leader0, duration0);
    var aspec := Abstract.New(delay, leader0, duration0);

    var ref := Inductive.SafeCore(New<Value, Carrier>(delay));
    var ast := ref.interp.st(st);
    var atrans := ref.interp.trans(trans);

    var st' := cspec.next(st, trans);
    var ast' := ref.interp.st(st');

    if ref.invar(st) && cspec.invar(st, trans) {
      // TODO make invar

      SoundnessNext<Value, Carrier>(delay, leader0, duration0, st, trans);
      assert st'.1.0.0.deadline.Some? == st'.1.1.deadline.Some?;
      assert st'.1.0.0.deadline == st'.1.1.deadline;

      if atrans.Extend? {
        reveal InterpretNodes();
        if atrans.id < |ast'.nodes| {
          assert (st.0.nodes[atrans.id].Some? == st.1.0.1.nodes[atrans.id].Some?) by {
            reveal HonestMatch();
          }
        }
        assert (ast' == aspec.next(ast, atrans));
      }

      if atrans.Start? {
        reveal InterpretNodes();
        if atrans.id < |ast'.nodes| {
          assert (st.0.nodes[atrans.id].Some? == st.1.0.1.nodes[atrans.id].Some?) by {
            reveal HonestMatch();
          }
        }
        assert (ast' == aspec.next(ast, atrans));
      }

      if atrans.Lock? {
        if atrans.commit.None? {
          assert trans.1.1.Decide? && trans.1.1.decision.Failed?;
          if (trans.1.0.1.Start? || trans.1.0.1.MaybeOpen?) {
            assert (ast'.started == aspec.next(ast, atrans).started);
          } else {
            assert (ast'.started == aspec.next(ast, atrans).started);
          }
        }

        if atrans.startq.Active? {
          if atrans.allq {
            assert (ast'.started == aspec.next(ast, atrans).started);
          } else {
            if ast.commitmutex.None? {
              if atrans.commit.Some? {
                if ast.reg.Some? {
                  assert (ast'.started == aspec.next(ast, atrans).started);
                } else {
                  assert (ast'.started == aspec.next(ast, atrans).started);
                }
              } else {
                assert (ast'.started == aspec.next(ast, atrans).started);
              }
            } else {
              if atrans.commit.Some? {
                assert (ast'.started == aspec.next(ast, atrans).started);
              } else {
                assert (ast'.started == aspec.next(ast, atrans).started);
              }
            }
          }
        } else {
          assert (ast'.started == aspec.next(ast, atrans).started);
        }
        assert (ast'.timer == aspec.next(ast, atrans).timer);
        assert (ast'.preparebound == aspec.next(ast, atrans).preparebound);
        assert (ast'.commitbound == aspec.next(ast, atrans).commitbound);
        assert (ast'.commitmutex == aspec.next(ast, atrans).commitmutex);
        assert (ast'.restartmutex == aspec.next(ast, atrans).restartmutex);
        assert (ast' == aspec.next(ast, atrans));
      }

      if atrans.Restart? {
        SoundnessLocalRestart<Value, Carrier>(delay, leader0, duration0, st, trans);
        assert (ast' == aspec.next(ast, atrans));
      } else if atrans.Terminate? {
        SoundnessLocalTerminate<Value, Carrier>(delay, leader0, duration0, st, trans);
        assert (ast' == aspec.next(ast, atrans));
      } else if atrans.Tick? {
        assert (ast' == aspec.next(ast, atrans));
      } else if atrans.Stabilize? {
        assert (ast' == aspec.next(ast, atrans));
      } else if atrans.Start? {
        assert (ast' == aspec.next(ast, atrans));
      } else if atrans.Advance? {
        assert (ast' == aspec.next(ast, atrans));
      } else if atrans.Set? {
        assert (ast' == aspec.next(ast, atrans));
      } else if atrans.Lock? {
        assert (ast' == aspec.next(ast, atrans));
      } else if atrans.Extend? {
        assert (ast' == aspec.next(ast, atrans));
      } else {
        assert atrans.Noop?;
        assert (ast' == aspec.next(ast, atrans));
      }

      SoundnessNext<Value, Carrier>(delay, leader0, duration0, st, trans);
      SoundnessInvar<Value, Carrier>(delay, leader0, duration0, st, trans);

      assert aspec.invar(ast, atrans);
      assert ref.invar(st');
    }
  }

  lemma SoundnessTask<Value(!new), Carrier(!new)>(delay: nat, leader0: nat, duration0: nat, less: Order.T<Carrier>, atask: Abstract.Task, st: Concrete.State, st': Concrete.State, trans: Concrete.Transition, trans': Concrete.Transition, mu: Concrete.Task -> Carrier, mu': Concrete.Task -> Carrier)
    ensures Inductive.RefinesTask(New<Value, Carrier>(delay), Concrete.New(delay, leader0, duration0), Abstract.New(delay, leader0, duration0), less, atask, st, st', trans, trans', mu, mu')
  {
    var ref := New<Value, Carrier>(delay);
    var cspec := Concrete.New(delay, leader0, duration0);
    var aspec := Abstract.New(delay, leader0, duration0);

    var goal := Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu');
    if atask.StabilizeF? {
      assert goal;
    } else if atask.TickF? {
      assert goal;
    } else if atask.TerminateF? {
      if Inductive.LivenessAssumptions(ref, cspec, less, st, st', trans, trans', mu, mu') {
        var ast := ref.interp.st(st);
        var atrans := ref.interp.trans(trans);
        var amu := ref.measure(less, atask, st, trans, mu);
        var amu' := ref.measure(less, atask, st', trans', mu');

        if Abstract.Honest(ast, atask.id) && !ast.nodes[atask.id].v.commit && Abstract.Timely(ast.stable, ast.started.Active?, ast.time, ast.delay, ast.timer, ast.leader, ast.preparebound, ast.commitbound) {

          var goal := (atrans.Terminate? && atrans.id == atask.id) || (ref.lessf(less)(amu', amu));

          if st.1.1.decision.Unanimous? {
            var ctask := Copair.I1(Copair.I1(EphemeralQuorum.DoneF(atask.id)));
            assert Inductive.MeasuresFor(cspec.fair, less, ctask, st, trans, mu(ctask), mu'(ctask));

            reveal InterpretNodes();
            assert EphemeralQuorum.Honest(st.1.1, atask.id);
            assert st.1.1.decision.Unanimous?;
            assert !st.1.1.nodes[atask.id].v.done;

            if EphemeralQuorum.Fair(EphemeralQuorum.DoneF(atask.id), st.1.1, trans.1.1) {
              assert trans.1.1.Done?;
              assert trans.1.1.id == atask.id;
              assert atrans.Terminate?;
              assert atrans.id == atask.id;
              assert goal;
            } else {
              assert goal;
            }
          } else if st.1.0.0.decision.Unanimous? {
            var running := WaitingForPrepares(st);
            var left := Partition.Count(running);
            var id := Seq.Find(running);
            var ctask := Copair.I1(Copair.I0(Copair.I0(EphemeralQuorum.DoneF(id))));
            assert Inductive.MeasuresFor(cspec.fair, less, ctask, st, trans, mu(ctask), mu'(ctask));

            reveal InterpretNodes();
            if left == 0 {
              Partition.CountNone(running);
              assert (running == Partition.NoneN(|running|)) ==> (st.1.1.decision.Unanimous? || st.1.1.deadline.None?);
              assert running == Partition.NoneN(|running|);
              assert (st.1.1.decision.Unanimous? || st.1.1.deadline.None?);
              assert st.1.1.deadline.None?;
              assert st.1.0.0.deadline.None?;
              assert false;
            }
            assert left > 0;
            Partition.Count1(running);
            var idx: nat :| idx < |running| && running[idx];
            Seq.FindFirstTrueAt(running, idx);
            assert id < |running|;
            assert running[id];

            reveal WaitingForPrepares();
            assert EphemeralQuorum.Honest(st.1.0.0, id);
            assert st.1.0.0.decision.Unanimous?;
            assert !st.1.0.0.nodes[id].v.done;

            var running' := WaitingForPrepares(st');
            var left' := Partition.Count(running');
            if EphemeralQuorum.Fair(EphemeralQuorum.DoneF(id), st.1.0.0, trans.1.0.0) {
              assert !running'[id];
              assert running != running';
            }

            if running != running' {
              reveal Partition.SubOver();
              Partition.Less(running', running);
              assert left' < left;
              assert goal;
            } else {
              assert !EphemeralQuorum.Fair(EphemeralQuorum.DoneF(id), st.1.0.0, trans.1.0.0);
              assert goal;
            }
          } else {
            var running := WaitingForPropose(st);
            var left := Partition.Count(running);
            var id := Seq.Find(running);
            var ctask := Copair.I0(Proposal.DoneF(id));
            assert Inductive.MeasuresFor(cspec.fair, less, ctask, st, trans, mu(ctask), mu'(ctask));

            reveal InterpretNodes();
            if left == 0 {
              Partition.CountNone(running);
              assert (running == Partition.NoneN(|running|)) ==> (st.1.0.0.decision.Unanimous? || st.1.0.0.deadline.None?);
              if st.1.0.0.decision.Unanimous? {
                assert ast.preparebound.Some?;
                assert ast.preparebound.v + (delay + 1) < ast.timer.deadline;
                assert ast.time <= ast.preparebound.v + (delay + 1);

                assert false;
              } else {
                assert false;
              }
              assert false;
            }
            assert left > 0;
            Partition.Count1(running);
            var idx: nat :| idx < |running| && running[idx];
            Seq.FindFirstTrueAt(running, idx);
            assert id < |running|;
            assert running[id];

            reveal Proposal.ReceivedNoProposal();
            assert Proposal.Honest(st.0, id);
            assert st.0.honest;
            assert st.0.send.Some?;
            assert st.0.nodes[id].v.recv.None?;

            var running' := WaitingForPropose(st');
            var left' := Partition.Count(running');
            if Proposal.Fair(Proposal.DoneF(id), st.0, trans.0) {
              assert !running'[id];
              assert running != running';
            }

            if running != running' {
              reveal Partition.SubOver();
              Partition.Less(running', running);
              assert left' < left;
              assert goal;
            } else {
              assert !Proposal.Fair(Proposal.DoneF(id), st.0, trans.0);
              assert goal;
            }
          }

          assert goal;
        }

        assert Abstract.Fair(atask, ast, atrans) || ref.lessf(less)(amu', amu);
        assert aspec.fair(atask, ast, atrans) || ref.lessf(less)(amu', amu);
        assert Inductive.MeasuresFor(aspec.fair, ref.lessf(less), atask, ast, atrans, amu, amu');
        assert goal;
      }
    } else if atask.RestartF? {
      var ctask := Copair.I1(Copair.I0(Copair.I1(LatentQuorum.DoneF(atask.id))));
      if Inductive.LivenessAssumptions(ref, cspec, less, st, st', trans, trans', mu, mu') {
        assert Inductive.MeasuresFor(cspec.fair, less, ctask, st, trans, mu(ctask), mu'(ctask));

        var ast := ref.interp.st(st);
        var atrans := ref.interp.trans(trans);
        var amu := ref.measure(less, atask, st, trans, mu);
        var amu' := ref.measure(less, atask, st', trans', mu');

        if LatentQuorum.Fair(LatentQuorum.DoneF(atask.id), st.1.0.1, trans.1.0.1) {
          if Abstract.Honest(ast, atask.id) && ast.nodes[atask.id].v.next.None? && ast.started.Active? {
            reveal InterpretNodes();
            assert LatentQuorum.Honest(st.1.0.1, atask.id);
            assert st.1.0.1.phase.Active?;
            assert st.1.0.1.nodes[atask.id].v.entry.None?;
            assert LatentQuorum.Fair(LatentQuorum.DoneF(atask.id), st.1.0.1, trans.1.0.1);
            assert trans.1.0.1.Done?;
            assert trans.1.0.1.id == atask.id;
            assert atrans.Restart?;
            assert atrans.id == atask.id;
            assert goal;
          } else {
            assert goal;
          }
        }

        assert Inductive.MeasuresFor(aspec.fair, ref.lessf(less), atask, ast, atrans, amu, amu');
        assert goal;
      }
    }
  }



  lemma Soundness<Value(!new), Carrier(!new)>(delay: nat, leader0: nat, duration0: nat)
    ensures Inductive.Refines(New<Value, Carrier>(delay), Concrete.New(delay, leader0, duration0), Abstract.New(delay, leader0, duration0))
  {
    reveal Inductive.Refines();

    var ref := New<Value, Carrier>(delay);
    var cspec := Concrete.New(delay, leader0, duration0);
    var aspec := Abstract.New(delay, leader0, duration0);

    assert (forall less :: Order.WellFounded(less) ==> Order.WellFounded(ref.lessf(less)));

    forall st
      ensures Inductive.RefinesInit(Inductive.SafeCore(ref), cspec, aspec, st)
    {
      var ast := ref.interp.st(st);
      if cspec.init(st) {
        forall i: nat | Abstract.Honest(ast, i)
          ensures !ast.nodes[i].v.commit && ast.nodes[i].v.next.None?
        {
          reveal InterpretNodes();
          assert LatentQuorum.NodeInit(st.1.0.1, i);
        }

        assert |st.0.nodes| == |ast.nodes| by {
          reveal Concrete.HonestMatch();
          reveal VoterQuorum.HonestMatch();
          reveal CompoundQuorum.HonestMatch();
        }

        var leader := Shared.NewViewLeader(peers := |st.0.nodes|, leader0 := st.0.leader0, view := st.0.view);

        assert Abstract.Honest(ast, leader) == st.0.honest by {
          assert st.0.honest == Proposal.Honest(st.0, leader);
          reveal Concrete.HonestMatch();
          reveal VoterQuorum.HonestMatch();
          reveal CompoundQuorum.HonestMatch();
          reveal InterpretNodes();
        }

        assert |st.0.nodes| == |st.1.0.0.nodes| by {
          reveal Concrete.HonestMatch();
          reveal VoterQuorum.HonestMatch();
          reveal CompoundQuorum.HonestMatch();
        }

        assert Abstract.InitState(delay, leader0, duration0, ast);
        assert aspec.init(ast);

        reveal Proposal.ReceivedNoProposal();
        reveal WaitingForPrepares();
        assert Concrete.SomeHonest(st);
        reveal Concrete.SomeHonest();
        reveal Partition.NoneN();
        var id: nat :| id < |st.1.0.0.nodes| && st.1.0.0.nodes[id].Some?;
        assert id < |st.1.0.0.nodes|;
        assert st.1.0.0.nodes[id].Some?;
        assert !st.1.0.0.nodes[id].v.done;

        assert Concrete.HonestMatch(st);
        reveal Concrete.HonestMatch();

        assert |st.0.nodes| == |st.1.0.0.nodes|;
        assert st.0.nodes[id].Some?;

        assert Proposal.Init(delay, leader0)(st.0);
        assert st.0.nodes[id].v.recv.None?;

        assert WaitingForPropose(st)[id];
        assert WaitingForPrepares(st)[id];

        assert (WaitingForPropose(st) != Partition.NoneN(|st.0.nodes|));
        assert (WaitingForPrepares(st) != Partition.NoneN(|st.1.0.0.nodes|));

        reveal VoterQuorum.HonestMatch();
        reveal CompoundQuorum.HonestMatch();
        reveal Concrete.HonestMatch();
        reveal HonestMatch();

        assert HonestMatch(st);

        assert !EphemeralQuorum.AllHonestComplete(st.1.0.0) by {
          reveal EphemeralQuorum.AllHonestComplete();
          assert !st.1.0.0.nodes[id].v.done;
        }

        reveal HonestProposalMatch();

        assert Invar(st);
      }
    }

    forall st, trans
      ensures Inductive.RefinesLocal(Inductive.SafeCore(ref), cspec, aspec, st, trans)
    {
      SoundnessLocal<Value, Carrier>(delay, leader0, duration0, st, trans);
    }

    forall less, atask, st, st', trans, trans', mu, mu'
      ensures Inductive.RefinesTask(ref, cspec, aspec, less, atask, st, st', trans, trans', mu, mu')
    {
      SoundnessTask(delay, leader0, duration0, less, atask, st, st', trans, trans', mu, mu');
    }
  }
}

module GradecastPackage {
  import Option
  import Seq

  import Inductive = SimpleInductive
  import Order

  import Shared = SharedCode

  import Concrete = ConcreteGradecast
  import Abstract = GradecastQuorum
  import Impl = ByzantineGradecastImplementation

  import Left = ConcreteProposal
  import Right = ConcreteVoterPoll

  import PrivatePkg = PreGradecastPackage
  import RefineToGradecastQuorum

  ghost function Interpret<Value, Sig>(trans: (Concrete.Transition<Value, Sig>, (Left.Transition<Value, Sig>, Right.Transition2<Option.T<Value>, Sig>))) : Abstract.Transition<Option.T<Value>>
  {
    RefineToGradecastQuorum.InterpretTransition(PrivatePkg.Interpret(trans))
  }

  ghost predicate MatchSome(st: Concrete.State, ast: Abstract.State<Option.T>) {
    && Shared.MatchSome(st.nodes, ast.nodes)
  }

  ghost function {:opaque} ComputeView(nodes: seq<Option.T<Impl.Node>>) : nat {
    var honest := Shared.MapSome(nodes);
    var idx := Seq.Find(honest);
    if idx < |honest| then
      nodes[idx].v.0.view
    else
      0
  }

  ghost predicate InitCorrespondence(st: Concrete.State, ast: Abstract.State<Option.T>) {
    && MatchSome(st, ast)
    && ast.view == ComputeView(st.nodes)
  }

  ghost predicate InitFor<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, leader0: nat, duration0: nat, interp: Concrete.State<Value, Sig> -> Abstract.State<Option.T<Value>>, st: Concrete.State<Value, Sig>, ast: Abstract.State<Option.T<Value>>) {
    && Concrete.New(sign, delay, leader0, duration0).init(st)
    && ast == interp(st)
    ==>
    InitCorrespondence(st, ast)
    // && MatchSome(st, ast)
    // && ast.view == ComputeView(st.nodes)
  }

  ghost predicate {:opaque} Init<Value(!new), Sig(!new,00)>(sign: Concrete.Signer, delay: nat, leader0: nat, duration0: nat, interp: Concrete.State<Value, Sig> -> Abstract.State<Option.T<Value>>) {
    forall st, ast :: InitFor(sign, delay, leader0, duration0, interp, st, ast)
  }

  type Refinement<!Value, !Sig, !ConcreteCarrier, !AbstractCarrier> = Inductive.Refinement<
    Concrete.State,
    Concrete.Transition2,
    Concrete.Task,
    ConcreteCarrier,
    Abstract.State<Option.T<Value>>,
    Abstract.Transition<Option.T<Value>>,
    Abstract.Task,
    AbstractCarrier>

  ghost predicate SoundRefinement<Value(!new), Sig(!new,00), ConcreteCarrier(!new), AbstractCarrier(!new)>(sign: Concrete.Signer, delay: nat, leader0: nat, duration0: nat, ref: Refinement) {
    var lessf: Order.T<ConcreteCarrier> -> Order.T<AbstractCarrier> :| true;
    var cspec := Concrete.Composite(sign, delay, leader0, duration0);
    && (ref.lessf == lessf || true)
    && Inductive.Refines(ref, cspec, Abstract.New<Option.T<Value>>(delay, leader0, duration0))
    && Init(sign, delay, leader0, duration0, ref.interp.st)
    && ref.interp.trans == Interpret
  }

  ghost predicate Sound<Value(!new), Sig(!new,00), ConcreteCarrier(!new), AbstractCarrier(!new)>(
    sign: Concrete.Signer,
    delay: nat,
    leader0: nat,
    duration0: nat)
  {
    exists ref: Refinement<Value, Sig, ConcreteCarrier, AbstractCarrier> ::
      SoundRefinement(sign, delay, leader0, duration0, ref)
  }

  ghost function Get<Value(!new), Sig(!new,00), ConcreteCarrier(!new), AbstractCarrier(!new)>(sign: Concrete.Signer, delay: nat, leader0: nat, duration0: nat) : Option.T<Refinement> {
    if Sound<Value, Sig, ConcreteCarrier, AbstractCarrier>(sign, delay, leader0, duration0) then
      var ref :| SoundRefinement(sign, delay, leader0, duration0, ref);
      Option.Some(ref)
    else
      Option.None
  }

  // ghost predicate Sound<Value(!new), Sig(!new,00), ConcreteCarrier(!new), AbstractCarrier(!new)>(
  //   sign: Concrete.Signer,
  //   delay: nat,
  //   leader0: nat,
  //   duration0: nat)
  // {
  //   exists ref: Inductive.Refinement :: 
  //     var lessf: Order.T<ConcreteCarrier> -> Order.T<AbstractCarrier> :| true;
  //     var cspec := Concrete.Composite(sign, delay, leader0, duration0);
  //     && (ref.lessf == lessf || true)
  //     && Inductive.Refines(ref, cspec, Abstract.New<Option.T<Value>>(delay, duration0))
  //     && Init(sign, delay, leader0, duration0, ref.interp.st)
  //     && ref.interp.trans == Interpret
  // }
}
