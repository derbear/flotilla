include "api.dfy"
include "api2.dfy"
include "apimap.dfy"
include "codec.dfy"
include "std.dfy"
include "quorum.dfy"

module SharedCode {
  import Fn = Function
  import API
  import Codec
  import Codecs
  import Copair
  import Option
  import Seq
  import Quorum
  import Partition

  datatype AuxEncoder<!Value, !Sig> = AuxEncoder(
    val: Codec.Encoder<Value>,
    sig: Codec.Encoder<Sig>)

  datatype AuxDecoder<Value, Sig> = AuxDecoder(
    val: Codec.Decoder<Value>,
    sig: Codec.Decoder<Sig>)

  datatype AuxCodec<!Value, !Sig> = AuxCodec(
    val: Codec.Codec<Value>,
    sig: Codec.Codec<Sig>)

  ghost predicate Lossless<Value(!new), Sig(!new)>(auxcodec: AuxCodec) {
    && Codec.Lossless(auxcodec.val)
    && Codec.Lossless(auxcodec.sig)
  }

  function {:opaque} NewViewLeader(peers: nat, leader0: nat, view: nat) : nat {
    if view == 0 then
      if leader0 >= peers then
        0
      else
        leader0
    else
      var id := NewViewLeader(peers, leader0, view-1);
      if id+1 >= peers then
        0
      else
        id+1
  }

  function {:opaque} NewViewDuration(peers: nat, duration0: nat, view: nat) : nat {
    if view == 0 then
      duration0
    else
      var duration := NewViewDuration(peers, duration0, view-1);
      duration + duration
  }
    
  function TransmitAll<Message>(peers: nat, msg: Message) : seq<API.Transmit<Message>> {
    seq(peers, (id: nat) => API.Transmit(id, msg))
  }

  datatype Phase =
  | Dormant(clock: nat)
  | Early(clock: nat)
  | Late

  predicate InitPhase(phase: Phase) {
    && phase.Dormant?
    && phase.clock == 0
  }

  function UpdatePhase(duration: nat, phase: Phase, otime: Option.T<nat>, eto: bool) : Phase {
    if eto then
      Late
    else if otime.Some? then
      ForwardPhase(duration, phase, otime.v)
    else
      TouchPhase(phase)
  }

  function TouchPhase(phase: Phase) : Phase {
    if phase.Dormant? then Early(phase.clock) else phase
  }

  function ForwardPhase(duration: nat, phase: Phase, time: nat) : Phase {
    if phase.Dormant? && time >= phase.clock then
      Dormant(time) // bug: found by running code: used to be Early(time)
    else if phase.Early? && time > phase.clock + duration then
      Late
    else
      phase
  }

  type Proof<Sig> = seq<Option.T<Sig>>

  datatype AuthSlot<Value, Sig> =
  | AuthNull
  | AuthOld(val: Value, view: nat, proof: Proof<Sig>)
  | AuthEntry(val: Value, proof: Proof<Sig>)

  ghost function AuthSlotVal(slot: AuthSlot) : Option.T {
    if slot.AuthNull? then
      Option.None
    else
      Option.Some(slot.val)
  }

  type PhysicalAuthSlot<Value, Sig> = Option.T<seq<Copair.T<nat, Copair.T<Value, Proof<Sig>>>>>

  function PhysicalAuthSlotCodec<Value, Sig>(auxcodec: AuxCodec) : Codec.Codec<PhysicalAuthSlot> {
    var proof := Codecs.Seq(Codecs.Option(auxcodec.sig));
    Codecs.Option(Codecs.Seq(Codecs.Copair(Codecs.Nat, Codecs.Copair(auxcodec.val, proof))))
  }

  function EncodeAuthSlot<Value, Sig>(msg: AuthSlot) : PhysicalAuthSlot {
    if msg.AuthNull? then
      Option.None
    else
      var x0 := if msg.AuthOld? then msg.view+1 else 0;
      var x1 := msg.val;
      var x2 := msg.proof;
      Option.Some([Copair.I0(x0), Copair.I1(Copair.I0(x1)), Copair.I1(Copair.I1(x2))])
  }

  function DecodeAuthSlot<Value, Sig>(val: PhysicalAuthSlot) : AuthSlot {
    if val.None? then
      AuthNull
    else if |val.v| != 3 then
      AuthNull
    else
      var x0 := val.v[0];
      var x1 := val.v[1];
      var x2 := val.v[2];
      if x0.I0? && x1.I1? && x1.1.I0? && x2.I1? && x2.1.I1? then
        if x0.0 == 0 then
          AuthEntry(x1.1.0, x2.1.1)
        else
          AuthOld(x1.1.0, x0.0-1, x2.1.1)
      else
        AuthNull
  }
  
  function AuthSlotCodec<Value, Sig>(auxcodec: AuxCodec) : Codec.Codec<AuthSlot> {
    Codec.Compose(PhysicalAuthSlotCodec(auxcodec), EncodeAuthSlot, DecodeAuthSlot)
  }

  lemma PhysicalAuthSlotCodecLossless<Value(!new), Sig(!new)>(auxcodec: AuxCodec)
    requires Lossless(auxcodec)
    ensures Codec.Lossless(PhysicalAuthSlotCodec(auxcodec))
  {
    Codecs.NatLossless();
    Codecs.OptionLossless(auxcodec.sig);
    Codecs.SeqLossless(Codecs.Option(auxcodec.sig));
    var proof := Codecs.Seq(Codecs.Option(auxcodec.sig));
    Codecs.CopairLossless(auxcodec.val, proof);
    Codecs.CopairLossless(Codecs.Nat, Codecs.Copair(auxcodec.val, proof));
    Codecs.SeqLossless(Codecs.Copair(Codecs.Nat, Codecs.Copair(auxcodec.val, proof)));
    Codecs.OptionLossless(Codecs.Seq(Codecs.Copair(Codecs.Nat, Codecs.Copair(auxcodec.val, proof))));
  }

  lemma AuthSlotCodecLossless<Value(!new), Sig(!new)>(auxcodec: AuxCodec)
    requires Lossless(auxcodec)
    ensures Codec.Lossless(AuthSlotCodec(auxcodec))
  {
    PhysicalAuthSlotCodecLossless(auxcodec);
    reveal Codec.LogicalEncoding();
    Codec.CompositionLossless(PhysicalAuthSlotCodec(auxcodec), EncodeAuthSlot, DecodeAuthSlot);
  }

  datatype Vote<Value, Sig> = Vote(cand: Value, sig: Sig)

  function VoteSig<Value(==), Sig>(cand: Value, vote: Option.T<Vote>) : Option.T<Sig> {
    if vote.Some? && vote.v.cand == cand then Option.Some(vote.v.sig) else Option.None
  }

  function {:opaque} MakeProof<Value(==), Sig>(votes: seq<Option.T<Vote>>, val: Value) : (proof: Proof<Sig>)
    ensures |votes| == |proof|
  {
    seq(|votes|, (i: nat) requires i < |votes| => VoteSig(val, votes[i]))
  }

  function {:opaque} ProofPartition(proof: Proof) : (part: Partition.T)
    ensures |proof| == |part|
  {
    seq(|proof|, (i: nat) requires i < |proof| => proof[i].Some?)
  }

  predicate CheckProof(proof: Proof) {
    var part := ProofPartition(proof);
    Quorum.Supermajority(|part|, Partition.Count(part))
  }

  predicate CheckMinorProof(proof: Proof) {
    var part := ProofPartition(proof);
    Quorum.Superminority(|part|, Partition.Count(part))
  }

  datatype ViewReport<Value, Sig> =
  | ReportNull(sig: Sig)
  | ReportOld(val: Value, view: nat, proof: Proof<Sig>, sig: Sig)
  | ReportEntry(proof: Proof<Sig>, sig: Sig)

  type PhysicalViewReport<Value, Sig> = seq<Copair.T<Sig, Option.T<seq<Copair.T<Proof<Sig>, Copair.T<Value, nat>>>>>>

  function PhysicalViewReportCodec<Value, Sig>(auxcodec: AuxCodec) : Codec.Codec<PhysicalViewReport> {
    var proof := Codecs.Seq(Codecs.Option(auxcodec.sig));
    Codecs.Seq(Codecs.Copair(auxcodec.sig, Codecs.Option(Codecs.Seq(Codecs.Copair(proof, Codecs.Copair(auxcodec.val, Codecs.Nat))))))
  }

  function EncodeViewReport<Value, Sig>(msg: ViewReport) : PhysicalViewReport {
    if msg.ReportNull? then
      [Copair.I0(msg.sig), Copair.I1(Option.None)]
    else if msg.ReportEntry? then
      [Copair.I0(msg.sig), Copair.I1(Option.Some([Copair.I0(msg.proof)]))]
    else
      var x0 := Copair.I0(msg.proof);
      var x1 := Copair.I1(Copair.I0(msg.val));
      var x2 := Copair.I1(Copair.I1(msg.view));
      [Copair.I0(msg.sig), Copair.I1(Option.Some([x0, x1, x2]))]
  }

  function MaybeDecodeViewReport<Value, Sig>(val: PhysicalViewReport) : Option.T<ViewReport> {
    if |val| != 2 then
      Option.None
    else
      if val[0].I0? && val[1].I1? then
        if val[1].1.None? then
          Option.Some(ReportNull(sig := val[0].0))
        else
          if |val[1].1.v| == 1 && val[1].1.v[0].I0? then
            Option.Some(ReportEntry(proof := val[1].1.v[0].0, sig := val[0].0))
          else if |val[1].1.v| == 3 && val[1].1.v[0].I0? && val[1].1.v[1].I1? && val[1].1.v[1].1.I0? && val[1].1.v[2].I1? && val[1].1.v[2].1.I1? then
            Option.Some(ReportOld(val := val[1].1.v[1].1.0, view := val[1].1.v[2].1.1, proof := val[1].1.v[0].0, sig := val[0].0))
          else
            Option.None
      else
        Option.None
  }

  datatype ViewCert<Value, Sig> = ViewCert(val: Option.T<Value>, view: nat, reports: seq<Option.T<ViewReport<Value, Sig>>>)

  type PhysicalViewCert<Value, Sig> = seq<Copair.T<nat, Copair.T<Option.T<Value>, Option.T<PhysicalViewReport<Value, Sig>>>>>

  function PhysicalViewCertCodec<Value, Sig>(auxcodec: AuxCodec) : Codec.Codec<PhysicalViewCert> {
    var report := PhysicalViewReportCodec(auxcodec);
    Codecs.Seq(Codecs.Copair(Codecs.Nat, Codecs.Copair(Codecs.Option(auxcodec.val), Codecs.Option(report))))
  }

  function EncodeViewCert<Value, Sig>(msg: ViewCert) : PhysicalViewCert {
    var x0 := Copair.I0(msg.view);
    var x1 := Copair.I1(Copair.I0(msg.val));
    var x2 := seq(|msg.reports|, (i: nat) requires i < |msg.reports| =>
      if msg.reports[i].Some? then
        Copair.I1(Copair.I1(Option.Some(EncodeViewReport(msg.reports[i].v))))
      else
        Copair.I1(Copair.I1(Option.None)));
    [x0, x1] + x2
  }

  function DecodeViewCert<Value, Sig>(val: PhysicalViewCert) : ViewCert {
    var invalid := ViewCert(val := Option.None, view := 0, reports := []);
    if |val| < 2 then
      invalid
    else
      if val[0].I0? && val[1].I1? && val[1].1.I0? then
        var view := val[0].0;
        var mval := val[1].1.0;
        var oreports := seq(|val|-2, (i: nat) requires i < |val|-2 =>
          if val[i+2].I1? && val[i+2].1.I1? then
            if val[i+2].1.1.Some? then
              var oreport := MaybeDecodeViewReport(val[i+2].1.1.v);
              if oreport.Some? then
                Option.Some(Option.Some(oreport.v))
              else
                Option.None
            else
              Option.Some(Option.None)
          else
            Option.None);
        if forall i: nat | i < |oreports| :: oreports[i].Some? then
          var reports := seq(|oreports|, (i: nat) requires i < |oreports| => oreports[i].v);
          ViewCert(val := mval, view := view, reports := reports)
        else
          invalid
      else
        invalid
  }
  
  function ViewCertCodec<Value, Sig>(auxcodec: AuxCodec) : Codec.Codec<ViewCert> {
    Codec.Compose(PhysicalViewCertCodec(auxcodec), EncodeViewCert, DecodeViewCert)
  }

  lemma PhysicalViewCertCodecLossless<Value(!new), Sig(!new)>(auxcodec: AuxCodec)
    requires Lossless(auxcodec)
    ensures Codec.Lossless(PhysicalViewCertCodec(auxcodec))
  {
    Codecs.OptionLossless(auxcodec.sig);
    Codecs.SeqLossless(Codecs.Option(auxcodec.sig));
    var proof := Codecs.Seq(Codecs.Option(auxcodec.sig));
    Codecs.NatLossless();
    Codecs.CopairLossless(auxcodec.val, Codecs.Nat);
    Codecs.CopairLossless(proof, Codecs.Copair(auxcodec.val, Codecs.Nat));
    Codecs.SeqLossless(Codecs.Copair(proof, Codecs.Copair(auxcodec.val, Codecs.Nat)));
    Codecs.OptionLossless(Codecs.Seq(Codecs.Copair(proof, Codecs.Copair(auxcodec.val, Codecs.Nat))));
    Codecs.CopairLossless(auxcodec.sig, Codecs.Option(Codecs.Seq(Codecs.Copair(proof, Codecs.Copair(auxcodec.val, Codecs.Nat)))));
    Codecs.SeqLossless(Codecs.Copair(auxcodec.sig, Codecs.Option(Codecs.Seq(Codecs.Copair(proof, Codecs.Copair(auxcodec.val, Codecs.Nat))))));
    var report := PhysicalViewReportCodec(auxcodec);

    Codecs.OptionLossless(report);
    Codecs.OptionLossless(auxcodec.val);
    Codecs.CopairLossless(Codecs.Option(auxcodec.val), Codecs.Option(report));
    Codecs.CopairLossless(Codecs.Nat, Codecs.Copair(Codecs.Option(auxcodec.val), Codecs.Option(report)));
    Codecs.SeqLossless(Codecs.Copair(Codecs.Nat, Codecs.Copair(Codecs.Option(auxcodec.val), Codecs.Option(report))));
  }

  lemma ViewCertCodecLossless<Value(!new), Sig(!new)>(auxcodec: AuxCodec)
    requires Lossless(auxcodec)
    ensures Codec.Lossless(ViewCertCodec(auxcodec))
  {
    PhysicalViewCertCodecLossless(auxcodec);

    reveal Codec.LogicalEncoding();

    forall x: ViewCert<Value, Sig>
      ensures Codec.LogicalEncodingFor(EncodeViewCert, DecodeViewCert, x)
    {
    }

    Codec.CompositionLossless(PhysicalViewCertCodec(auxcodec), EncodeViewCert, DecodeViewCert);
  }

  function {:opaque} ViewCertPartition(cert: ViewCert) : (part: Partition.T)
    ensures |cert.reports| == |part|
  {
    seq(|cert.reports|, (i: nat) requires i < |cert.reports| => cert.reports[i].Some?)
  }

  predicate CheckViewCertNoProofs(cert: ViewCert) {
    var part := ViewCertPartition(cert);
    Quorum.Supermajority(|part|, Partition.Count(part))
  }

  predicate CheckMinorViewCertNoProofs(cert: ViewCert) {
    var part := ViewCertPartition(cert);
    Quorum.Superminority(|part|, Partition.Count(part))
  }

  function {:opaque} WithoutSigs(proof: Proof) : (nproof: Proof<()>)
    ensures |proof| == |nproof|
  {
    seq(|proof|, (i:nat) requires i < |proof| => if proof[i].Some? then Option.Some(()) else Option.None)
  }

  function ReportAsSlot<Value, Sig>(val: Value, report: ViewReport<Value, Sig>) : AuthSlot<Value, Sig> {
    if report.ReportNull? then
      AuthNull
    else if report.ReportOld? then
      AuthOld(val := report.val, view := report.view, proof := report.proof)
    else
      AuthEntry(val := val, proof := report.proof)
  }

  predicate CheckPrevViewCert(size: nat, view: nat, cert: ViewCert) {
    && CheckViewCertNoProofs(cert)
    // bug found: during latent vote proof:
    // on receive proposal, did not check cert size (both reports and proofs)
    // also did not check cert view < view
    && (|cert.reports| == size)
    && (cert.view < view)
    && forall idx: nat | idx < |cert.reports| :: (
      && cert.reports[idx].Some?
      && !cert.reports[idx].v.ReportNull?
      ==> 
      && CheckProof(cert.reports[idx].v.proof)
      && (|cert.reports[idx].v.proof| == size)
      && (cert.reports[idx].v.ReportOld? ==> cert.reports[idx].v.view+1 < view))
  }

  function {:opaque} LatestClaimIndex<Value, Sig>(reports: seq<Option.T<ViewReport<Value, Sig>>>) : (i: nat)
    ensures i <= |reports|
    ensures i < |reports| ==> reports[i].Some?
    ensures i == |reports| ==> AllReportsNone(reports)
    // ensures !slot.AuthNull? ==> exists i: nat :: i < |reports| && reports[i].Some? && slot == ReportAsSlot(val, reports[i].v)
    // decreases |reports|
  {
    reveal AllReportsNone();
    if reports == [] then
      0
    else
      var i' := LatestClaimIndex(reports[1..]) + 1;
      if reports[0].None? then
        i'
      else if i' == |reports| then
        0
      else
        // var slot' := ReportAsSlot(reports[i'].v);
        // var slot0 := ReportAsSlot(reports[0].v);
        var report' := reports[i'].v;
        var report0 := reports[0].v;
        if report0.ReportNull? then
          i'
        else if report'.ReportNull? then
          0
        else if report0.ReportEntry? then
          0
        else if report'.ReportEntry? then
          i'
        else if report0.view < report'.view then
          i'
        else
          0
  }

  function LatestClaim(cert: ViewCert) : AuthSlot
    decreases |cert.reports|
  {
    // bug found during testing: incorrect to do following:
    //   if cert.val.None? then
    //     AuthNull
    //   else
    //     ...
    // this incorrectly handles case where AuthOld present but no AuthEntry

    var i := LatestClaimIndex(cert.reports);
    if i < |cert.reports| && cert.reports[i].Some? then
      var report := cert.reports[i].v;
      if report.ReportNull? then
        AuthNull
      else if report.ReportOld? then
        AuthOld(val := report.val, view := report.view, proof := report.proof)
      else
        if cert.val.Some? then
          AuthEntry(val := cert.val.v, proof := report.proof)
        else
          // ill-formed
          AuthNull
      // ReportAsSlot(cert.val.v, cert.reports[i].v)
    else
      AuthNull
  }

  lemma LatestClaimEntry<Value, Sig>(reports: seq<Option.T<ViewReport<Value, Sig>>>, idx: nat)
    requires idx < |reports|
    requires reports[idx].Some?
    requires reports[idx].v.ReportEntry?
    ensures LatestClaimIndex(reports) < |reports|
    ensures reports[LatestClaimIndex(reports)].Some?
    ensures reports[LatestClaimIndex(reports)].v.ReportEntry?
  {
    reveal LatestClaimIndex();
    if idx == 0 {
    } else if |reports| == 0 {
    } else {
      LatestClaimEntry(reports[1..], idx-1);
      var idx' := LatestClaimIndex(reports[1..]);
      assert reports[1..][idx'] == reports[idx'+1];
    }
  }

  predicate ReportBounded<Value, Sig>(report: ViewReport<Value, Sig>, bound: nat) {
    || report.ReportNull?
    || (report.ReportOld? && report.view <= bound)
  }

  predicate {:opaque} AllReportsNone<Value, Sig>(reports: seq<Option.T<ViewReport<Value, Sig>>>) {
    forall i: nat | i < |reports| :: reports[i].None?
  }

  predicate {:opaque} AllReportsNull<Value, Sig>(reports: seq<Option.T<ViewReport<Value, Sig>>>) {
    forall i: nat | i < |reports| && reports[i].Some? :: reports[i].v.ReportNull?
  }

  predicate {:opaque} AllReportsBounded<Value, Sig>(reports: seq<Option.T<ViewReport<Value, Sig>>>, bound: nat) {
    forall i: nat | i < |reports| && reports[i].Some? :: ReportBounded(reports[i].v, bound)
  }

  lemma LatestClaimNull<Value, Sig>(reports: seq<Option.T<ViewReport<Value, Sig>>>)
    requires LatestClaimIndex(reports) < |reports|
    requires reports[LatestClaimIndex(reports)].Some?
    requires reports[LatestClaimIndex(reports)].v.ReportNull?
    ensures AllReportsNull(reports)
  {
    reveal AllReportsNull();
    if |reports| == 1 {
      assert AllReportsNull(reports);
    } else if LatestClaimIndex(reports[1..]) == |reports[1..]| {
      forall i: nat | i < |reports| && reports[i].Some?
        ensures reports[i].v.ReportNull?
      {
        if i > 0 {
          assert reports[i] == reports[1..][i-1];
          assert reports[i].None? by {
            reveal AllReportsNone();
          }
          assert false;
        } else {
          reveal LatestClaimIndex();
        }
      }
      assert AllReportsNull(reports);
    } else {
      reveal LatestClaimIndex();
      LatestClaimNull(reports[1..]);
      assert AllReportsNull(reports);
    }
  }

  lemma LatestClaimOld<Value, Sig>(reports: seq<Option.T<ViewReport<Value, Sig>>>)
    requires LatestClaimIndex(reports) < |reports|
    requires reports[LatestClaimIndex(reports)].Some?
    requires reports[LatestClaimIndex(reports)].v.ReportOld?
    ensures AllReportsBounded(reports, reports[LatestClaimIndex(reports)].v.view)
  {
    reveal AllReportsBounded();
    if |reports| == 1 {
      assert AllReportsBounded(reports, reports[LatestClaimIndex(reports)].v.view);
    } else if LatestClaimIndex(reports) == |reports| {
      assert AllReportsBounded(reports, reports[LatestClaimIndex(reports)].v.view);
    } else if LatestClaimIndex(reports[1..]) == |reports[1..]| {
      assert AllReportsNone(reports[1..]);
      // assert (MapSome(reports[1..]) == Partition.NoneN(|reports[1..]|));
      assert LatestClaimIndex(reports) == 0 by {
        reveal LatestClaimIndex();
      }
      forall i: nat | i < |reports| && reports[i].Some?
        ensures ReportBounded(reports[i].v, reports[LatestClaimIndex(reports)].v.view)
      {
        if i > 0 {
          assert reports[i] == reports[1..][i-1];
          assert reports[i].None? by {
            reveal AllReportsNone();
          }
          assert false;
        } else {
          reveal LatestClaimIndex();
        }
      }
      assert AllReportsBounded(reports, reports[LatestClaimIndex(reports)].v.view);
    } else if !reports[1..][LatestClaimIndex(reports[1..])].v.ReportOld? {
      assert reports[1..][LatestClaimIndex(reports[1..])] == reports[LatestClaimIndex(reports[1..])+1];
      if reports[1..][LatestClaimIndex(reports[1..])].v.ReportEntry? {
        assert reports[LatestClaimIndex(reports[1..])+1].v.ReportEntry?;
        reveal LatestClaimIndex();
        assert LatestClaimIndex(reports[1..])+1 == LatestClaimIndex(reports);
        assert false;
      }
      assert reports[1..][LatestClaimIndex(reports[1..])].v.ReportNull?;
      LatestClaimNull(reports[1..]);
      forall i: nat | i < |reports| && reports[i].Some?
        ensures ReportBounded(reports[i].v, reports[LatestClaimIndex(reports)].v.view)
      {
        if i > 0 {
          assert reports[i] == reports[1..][i-1];
          assert reports[i].v.ReportNull? by {
            reveal AllReportsNull();
          }
        } else {
          reveal LatestClaimIndex();
        }
      }      
      assert AllReportsBounded(reports, reports[LatestClaimIndex(reports)].v.view);
    } else {
      reveal LatestClaimIndex();
      LatestClaimOld(reports[1..]);
      assert AllReportsBounded(reports, reports[LatestClaimIndex(reports)].v.view);
    }
  }

  function ComputePrevClaim<Value(==), Sig>(prev: ViewCert) : AuthSlot {
    var claim0 := LatestClaim(prev);
    if claim0.AuthEntry? then
      var cert := prev;
      AuthOld(cert.val.v, cert.view, claim0.proof)
    else
      claim0
  }

  function ToTransmit0<Message0, Message1>(tx: API.Transmit<Message0>) : API.Transmit<Copair.T<Message0, Message1>> {
    API.Transmit(tx.dest, Copair.I0(tx.msg))
  }

  function ToTransmit1<Message0, Message1>(tx: API.Transmit<Message1>) : API.Transmit<Copair.T<Message0, Message1>> {
    API.Transmit(tx.dest, Copair.I1(tx.msg))
  }

  function SubRun<T0,T1,U0,U1,V0,V1,Sig>(run0:API.Run<T0,U0,V0,Sig>, run1:API.Run<T1,U1,V1,Sig>, node:(T0,T1), recv:(Option.T<API.Receive<U0, V0, Sig>>, Option.T<API.Receive<U1, V1, Sig>>)) : ((T0,T1), seq<API.Transmit<Copair.T<U0,U1>>>) {
    var res0 := if recv.0.Some? then run0(node.0, recv.0.v) else (node.0, []);
    var res1 := if recv.1.Some? then run1(node.1, recv.1.v) else (node.1, []);
    var txs0 := Seq.Map(ToTransmit0, res0.1);
    var txs1 := Seq.Map(ToTransmit1, res1.1);
    ((res0.0, res1.0), txs0 + txs1)
  }

  function MapSome(nodes: seq<Option.T>) : seq<bool> {
    seq(|nodes|, (i: nat) requires i < |nodes| => nodes[i].Some?)
  }

  predicate {:opaque} MatchSome<T0, T1>(vs0: seq<Option.T<T0>>, vs1: seq<Option.T<T1>>) {
    && (|vs0| == |vs1|)
    && (forall i: nat | i < |vs0| :: vs0[i].Some? == vs1[i].Some?)
  }

}

module ProposalImplementation {
  import Copair
  import Option
  import API
  import Codec
  import Codecs
  import Shared = SharedCode

  datatype Payload<Value, Sig> =
    | ClientPayload(val: Value)
    | NewViewPayload(prev: Shared.ViewCert<Option.T<Value>, Sig>)

  function PayloadValue<Value, Sig>(pay: Payload<Value, Sig>) : Option.T<Value> {
    if pay.ClientPayload? then
      Option.Some(pay.val)
    else
      var claim := Shared.LatestClaim(pay.prev);
      if claim.AuthNull? then
        Option.None
      else
        claim.val
  }

  datatype Node<Value, Sig> = Node(peers: nat, leader0: nat, id: nat, view: nat, start: Option.T<Payload>, proposal: Option.T<Option.T>)
  datatype Message<Value, Sig> = Message(pay: Payload)
  datatype Argument<Value, Sig> = Argument(pay: Payload)

  function New<Value, Sig>(peers: nat, leader0: nat, id: nat, view: nat) : Node<Value, Sig> {
    Node(peers := peers, leader0 := leader0, id := id, view := view, start := Option.None, proposal := Option.None)
  }

  type PhysicalMessage<Value, Sig> = Copair.T<Value, Shared.PhysicalViewCert<Option.T<Value>, Sig>>

  function PhysicalCodec<Value, Sig>(auxcodec: Shared.AuxCodec) : Codec.Codec<PhysicalMessage> {
    var oauxcodec := Shared.AuxCodec(val := Codecs.Option(auxcodec.val), sig := auxcodec.sig);
    Codecs.Copair(auxcodec.val, Shared.PhysicalViewCertCodec(oauxcodec))
  }

  function EncodeMessage<Value, Sig>(msg: Message) : PhysicalMessage {
    if msg.pay.ClientPayload? then
      Copair.I0(msg.pay.val)
    else
      Copair.I1(Shared.EncodeViewCert(msg.pay.prev))
  }

  function DecodeMessage<Value, Sig>(val: PhysicalMessage) : Message {
    if val.I0? then
      Message(ClientPayload(val.0))
    else
      Message(NewViewPayload(Shared.DecodeViewCert(val.1)))
  }
  
  function MessageCodec<Value, Sig>(auxcodec: Shared.AuxCodec) : Codec.Codec<Message> {
    Codec.Compose(PhysicalCodec(auxcodec), EncodeMessage, DecodeMessage)
  }

  lemma MessageCodecLossless<Value(!new), Sig(!new)>(auxcodec: Shared.AuxCodec)
    requires Shared.Lossless(auxcodec)
    ensures Codec.Lossless(MessageCodec(auxcodec))
  {
    Codecs.OptionLossless(auxcodec.val);
    var oauxcodec := Shared.AuxCodec(val := Codecs.Option(auxcodec.val), sig := auxcodec.sig);
    Shared.PhysicalViewCertCodecLossless(oauxcodec);
    Codecs.CopairLossless(auxcodec.val, Shared.PhysicalViewCertCodec(oauxcodec));

    reveal Codec.LogicalEncoding();

    forall x: Message<Value, Sig>
      ensures Codec.LogicalEncodingFor(EncodeMessage, DecodeMessage, x)
    {
      if x.pay.NewViewPayload? {
        assert Shared.DecodeViewCert(Shared.EncodeViewCert(x.pay.prev)) == x.pay.prev;
      }
    }

    Codec.CompositionLossless(PhysicalCodec(auxcodec), EncodeMessage, DecodeMessage);
  }

  predicate NodeConfigAtView<Value(==), Sig>(nodes: seq<Option.T<Node>>, leader0: nat, id: nat, view: nat) {
    && id < |nodes|
    && nodes[id].Some?
    && var node := nodes[id];
      node.v == New(peers := |nodes|, leader0 := leader0, id := id, view := view)
  }

  predicate {:opaque} NodeConfigAt<Value(==), Sig>(nodes: seq<Option.T<Node>>, leader0: nat, id: nat) {
    forall id': nat | id' < |nodes| && nodes[id'].Some? :: NodeConfigAtView(nodes, leader0, id, nodes[id'].v.view)
  }

  predicate {:opaque} NodeConfig<Value(==), Sig>(nodes: seq<Option.T<Node>>, leader0: nat) {
    forall i: nat | i < |nodes| && nodes[i].Some? :: NodeConfigAt(nodes, leader0, i)
  }

  function Init<Value(==), Sig>(leader0: nat) : seq<Option.T<Node>> -> bool {
    (nodes: seq<Option.T<Node>>) =>
      && leader0 < |nodes|
      && NodeConfig(nodes, leader0)
  }

  datatype Metadata<Value> = 
  | Send
  | Receive(val: Option.T)

  predicate CheckPayload<Value, Sig>(size: nat, view: nat, pay: Payload<Value, Sig>) {
    if view == 0 then
      pay.ClientPayload?
    else
      && pay.NewViewPayload?
      && Shared.CheckPrevViewCert(size, view, pay.prev)
  }

  function NodeInfo<Value, Sig>(node: Node<Value, Sig>, recv: API.Receive<Message, Argument, Sig>) : Option.T<Metadata> {
    var leader := Shared.NewViewLeader(peers := node.peers, leader0 := node.leader0, view := node.view);
    if recv.Call? && leader == node.id && CheckPayload(node.peers, node.view, recv.arg.pay) then
      Option.Some(Send)
    else if recv.Message? && leader == recv.src && node.proposal.None? && CheckPayload(node.peers, node.view, recv.msg.pay) then
      Option.Some(Receive(PayloadValue(recv.msg.pay)))
    else
      Option.None
  }

  function Run<Value, Sig>(node: Node<Value, Sig>, recv: API.Receive<Message, Argument, Sig>) : (Node, seq<API.Transmit<Message>>) {
    var meta := NodeInfo(node, recv);
    if meta.Some? && meta.v.Send? && node.start.None? then
      (node.(start := Option.Some(recv.arg.pay)), Shared.TransmitAll(node.peers, Message(recv.arg.pay)))
    else if meta.Some? && meta.v.Receive? then
      (node.(proposal := Option.Some(meta.v.val)), [])
    else
      assert meta.None? || (meta.v.Send? && node.start.Some?);
      (node, [])
  }

  function Program<Value(==), Sig>(leader0: nat) : API.Program<Node<Value, Sig>, Message<Value, Sig>, Argument<Value, Sig>, Sig> {
    API.Program(API.EmptyAuth, Init(leader0), Run)
  }
}

module ByzantineEphemeralVotingRoundImplementation {
  import Fn = Function
  import Option
  import Seq
  import API
  import Codec
  import Quorum
  import Partition

  import Shared = SharedCode

  datatype Node<T,Sig> = Node(duration0: nat, view: nat, phase: Shared.Phase, claim: Option.T, votes: seq<Option.T<Shared.Vote>>)
  datatype Message<T> = Message(val: T)
  datatype Argument<T> = 
  | Start
  | Claim(val: T)
  | EarlyTimeout

  function New<Value, Sig>(peers: nat, duration0: nat, phase: Shared.Phase, view: nat) : Node<Value, Sig> {
    Node(duration0 := duration0, view := view, phase := phase, claim := Option.None, votes := seq(peers, (i: nat) => Option.None))
  }

  type PhysicalMessage<Value> = Value

  function PhysicalCodec<Value, Sig>(auxcodec: Shared.AuxCodec) : Codec.Codec<PhysicalMessage> {
    auxcodec.val
  }

  function EncodeMessage<Value>(msg: Message) : PhysicalMessage {
    msg.val
  }

  function DecodeMessage<Value>(val: PhysicalMessage) : Message {
    Message(val)
  }

  function MessageCodec<Value, Sig>(auxcodec: Shared.AuxCodec) : Codec.Codec<Message> {
    Codec.Compose(PhysicalCodec(auxcodec), EncodeMessage, DecodeMessage)
  }

  lemma MessageCodecLossless<Value(!new), Sig(!new)>(auxcodec: Shared.AuxCodec)
    requires Shared.Lossless(auxcodec)
    ensures Codec.Lossless(MessageCodec(auxcodec))
  {
    reveal Codec.LogicalEncoding();
    Codec.CompositionLossless(PhysicalCodec(auxcodec), EncodeMessage, DecodeMessage);
  }

  predicate NodeConfigAtView<Value(==), Sig>(peers: nat, duration0: nat, node: Node, view: nat) {
    node == New(peers := peers, duration0 := duration0, phase := Shared.Dormant(0), view := view)
  }

  predicate {:opaque} NodeConfigAt<Value(==), Sig>(nodes: seq<Option.T<Node>>, duration0: nat, node: Node) {
    forall id': nat | id' < |nodes| && nodes[id'].Some? :: NodeConfigAtView(|nodes|, duration0, node, nodes[id'].v.view)
  }

  predicate {:opaque} NodeConfig<Value(==), Sig>(nodes: seq<Option.T<Node>>, duration0: nat) {
    forall i: nat | i < |nodes| && nodes[i].Some? :: NodeConfigAt(nodes, duration0, nodes[i].v)
  }

  function Init<Value(==), Sig>(duration0: nat) : seq<Option.T<Node>> -> bool {
    (nodes: seq<Option.T<Node>>) =>
      var honest := Shared.MapSome(nodes);
      && Quorum.Supermajority(|honest|, Partition.Count(honest))
      && duration0 > 0
      && NodeConfig(nodes, duration0)
  }

  datatype Metadata<Sig> = 
  | NewClaim
  | Receive(view: nat, proof: Option.T<Shared.Proof<Sig>>)

  function NodeInfo<Value(==), Sig>(node: Node, recv: API.Receive<Message,Argument,Sig>) : Option.T<Metadata<Sig>> {
    if recv.Call? && recv.arg.Claim? && !node.phase.Late? && node.claim.None? then
      Option.Some(NewClaim)
    else if recv.Message? && recv.src < |node.votes| && node.votes[recv.src].None? then
      var votes := node.votes;
      var votes' := votes[recv.src := Option.Some(Shared.Vote(recv.msg.val, recv.sig))];
      var proof := Shared.MakeProof(votes, recv.msg.val);
      var proof' := Shared.MakeProof(votes', recv.msg.val);
      // bug found: leftover TODO on stub impl Receive(None) by inspecting trace
      if !Shared.CheckProof(proof) && Shared.CheckProof(proof') then
        Option.Some(Receive(node.view, Option.Some(proof')))
      else
        Option.Some(Receive(node.view, Option.None))
    else
      Option.None
  }
      
  function Run<Value(==), Sig>(node: Node, recv: API.Receive<Message,Argument,Sig>) : (Node, seq<API.Transmit<Message>>) {
    var otime := if recv.Timeout? then Option.Some(recv.time) else Option.None;
    var eto := recv.Call? && recv.arg.EarlyTimeout?;
    var duration := Shared.NewViewDuration(peers := |node.votes|, duration0 := node.duration0, view := node.view);
    var phase := if recv.Timeout? || (recv.Call? && !recv.arg.Claim?) then Shared.UpdatePhase(duration, node.phase, otime, eto) else node.phase;
    var meta := NodeInfo(node, recv);
    if meta.Some? && meta.v.NewClaim? then
      (node.(phase := phase, claim := Option.Some(recv.arg.val)), Shared.TransmitAll(|node.votes|, Message(recv.arg.val)))
    else if meta.Some? && meta.v.Receive? then
      var vote := Shared.Vote(recv.msg.val, recv.sig);
      (node.(phase := phase, votes := node.votes[recv.src := Option.Some(vote)]), [])
    else
      (node.(phase := phase), [])
  }

  function Program<Value(==), Sig>(duration0: nat) : API.Program<Node<Value, Sig>, Message<Value>, Argument<Value>, Sig> {
    API.Program(API.EmptyAuth, Init(duration0), Run)
  }
}

module ByzantineLatentVotingRoundImplementation {
  import Fn = Function
  import Copair
  import Codec
  import Codecs
  import Option
  import Seq
  import API
  import Quorum
  import Partition

  import Shared = SharedCode

  // x-inv: forall i:nat | i < |proof| :: proof[i] ==> st.nodes[i].g_belief == Some(slot.val)
  datatype Node<Value, Sig> = Node(duration0: nat, view: nat, phase: Shared.Phase, claim: Shared.AuthSlot, cert: Shared.ViewCert, prev: Option.T<Shared.ViewCert>)
  datatype Message<Value, Sig> = Message(slot: Shared.AuthSlot)
  datatype Argument<Value, Sig> = 
  | Start(prev: Option.T<Shared.ViewCert>)
  | Claim(val: Value, view: nat, proof: Shared.Proof<Sig>)

  function New<Value, Sig>(peers: nat, duration0: nat, phase: Shared.Phase, view: nat) : Node<Value, Sig> {
    Node(
      duration0 := duration0,
      view := view,
      phase := phase,
      claim := Shared.AuthNull,
      cert := Shared.ViewCert(
        val := Option.None,
        view := view,
        reports := seq(peers, (i: nat) => Option.None)),
      prev := Option.None)
  }

  type PhysicalMessage<Value, Sig> = Shared.PhysicalAuthSlot

  function PhysicalCodec<Value, Sig>(auxcodec: Shared.AuxCodec) : Codec.Codec<PhysicalMessage> {
    Shared.PhysicalAuthSlotCodec(auxcodec)
  }

  function EncodeMessage<Value, Sig>(msg: Message) : PhysicalMessage {
    Shared.EncodeAuthSlot(msg.slot)
  }

  function DecodeMessage<Value, Sig>(val: PhysicalMessage) : Message {
    Message(Shared.DecodeAuthSlot(val))
  }

  function MessageCodec<Value, Sig>(auxcodec: Shared.AuxCodec) : Codec.Codec<Message> {
    Codec.Compose(PhysicalCodec(auxcodec), EncodeMessage, DecodeMessage)
  }

  lemma MessageCodecLossless<Value(!new), Sig(!new)>(auxcodec: Shared.AuxCodec)
    requires Shared.Lossless(auxcodec)
    ensures Codec.Lossless(MessageCodec(auxcodec))
  {
    Shared.PhysicalAuthSlotCodecLossless(auxcodec);
    reveal Codec.LogicalEncoding();
    Codec.CompositionLossless(PhysicalCodec(auxcodec), EncodeMessage, DecodeMessage);
  }

  predicate NodeConfigAtView<Value(==), Sig>(peers: nat, duration0: nat, node: Node, view: nat) {
    && (node.duration0 == duration0)
    && (node.view == view)
    && (node.phase == Shared.Dormant(0))
    && node.claim.AuthNull?
    && node.cert.val.None?
    && (node.cert.view == view)
    && (|node.cert.reports| == peers)
    && (forall i: nat | i < peers :: node.cert.reports[i].None?)
    && node.prev.None?
  }

  predicate {:opaque} NodeConfigAt<Value(==), Sig>(nodes: seq<Option.T<Node>>, duration0: nat, node: Node) {
    forall id': nat | id' < |nodes| && nodes[id'].Some? :: NodeConfigAtView(|nodes|, duration0, node, nodes[id'].v.view)
  }

  predicate {:opaque} NodeConfig<Value(==), Sig>(nodes: seq<Option.T<Node>>, duration0: nat) {
    forall i: nat | i < |nodes| && nodes[i].Some? :: NodeConfigAt(nodes, duration0, nodes[i].v)
  }

  function Init<Value(==), Sig>(duration0: nat) : seq<Option.T<Node>> -> bool {
    (nodes:seq<Option.T<Node>>) => 
      var honest := Shared.MapSome(nodes);
      && Quorum.Supermajority(|honest|, Partition.Count(honest))
      && duration0 > 0
      && NodeConfig(nodes, duration0)
  }

  datatype Metadata<Value, Sig> = 
  | NewStart
  | NewClaim
  | Send
  | Receive(cert: Option.T<Shared.ViewCert>, timeout: bool)

  function ToViewReport<Value, Sig>(slot: Shared.AuthSlot, sig: Sig) : Shared.ViewReport<Value, Sig> {
    if slot.AuthEntry? then
      Shared.ReportEntry(proof := slot.proof, sig := sig)
    else if slot.AuthOld? then
      Shared.ReportOld(val := slot.val, view := slot.view, proof := slot.proof, sig := sig)
    else
      Shared.ReportNull(sig := sig)
  }

  function UpdateCert<Value(==), Sig>(cert: Shared.ViewCert, src: nat, slot: Shared.AuthSlot, sig: Sig) : Shared.ViewCert {
    if src < |cert.reports| then
      // note: condition will always be true due to protocol invar.; added to simplify proof
      // bug found in add: during latent vote refinement: fixed bad clause
      // if cert.val.None? || (slot.AuthEntry? && slot.val == cert.val.v) then
      if cert.val.None? || !slot.AuthEntry? || slot.val == cert.val.v then
        var val := if slot.AuthEntry? then Option.Some(slot.val) else cert.val;
        var reports' := cert.reports[src := Option.Some(ToViewReport(slot, sig))];
        cert.(val := val, reports := reports')
      else
        cert
    else
      cert
  }

  // XXX old UpdateCert clobbers
  // function UpdateCert<T,Sig>(cert: Shared.ViewCert, src: nat, slot: Shared.AuthSlot, sig: Sig) : Shared.ViewCert {
  //   if src < |cert.reports| then
  //     var val := if slot.AuthEntry? then Option.Some(slot.val) else cert.val;
  //     var reports' := cert.reports[src := Option.Some(ToViewReport(slot, sig))];
  //     cert.(val := val, reports := reports')
  //   else
  //     cert
  // }

  predicate NodeValidReceive<Value, Sig>(node: Node, recv: API.Receive<Message,Argument,Sig>) {
    && recv.Message?
    && recv.src < |node.cert.reports|
    && node.cert.reports[recv.src].None?
    && (!recv.msg.slot.AuthNull? ==>
      && Shared.CheckProof(recv.msg.slot.proof)
      && (|recv.msg.slot.proof| == |node.cert.reports|)
      && (recv.msg.slot.AuthOld? ==> recv.msg.slot.view < node.view))
  }

  function NodeInfo<Value(==), Sig>(node: Node, recv: API.Receive<Message,Argument,Sig>) : Option.T<Metadata> {
    var duration := Shared.NewViewDuration(peers := |node.cert.reports|, duration0 := node.duration0, view := node.view);

    if recv.Call? && recv.arg.Start? && !node.phase.Late? && recv.arg.prev.Some? && Shared.CheckPrevViewCert(|node.cert.reports|, node.view, recv.arg.prev.v) && node.prev.None? then
      Option.Some(NewStart)

    // not really a bug found during invar proof, but hanging invariant: need |recv.arg.proof| == |node.cert.reports|
    else if recv.Call? && recv.arg.Claim? && !node.phase.Late? && Shared.CheckProof(recv.arg.proof) && |recv.arg.proof| == |node.cert.reports| && node.claim.AuthNull? then
      Option.Some(NewClaim)

    // bug found: on inspection: during invariant checking fixing proof to prepare-values:
    // missing |recv.msg.slot.proof| == |node.cert.reports|
    // else if recv.Message? && recv.src < |node.cert.reports| && node.cert.reports[recv.src].None? && (recv.msg.slot.AuthEntry? ==> Shared.CheckProof(recv.msg.slot.proof) && |recv.msg.slot.proof| == |node.cert.reports|) && !Shared.CheckViewCertNoProofs(node.cert) then
    else if NodeValidReceive(node, recv) && !Shared.CheckViewCertNoProofs(node.cert) then
      var cert' := UpdateCert(node.cert, recv.src, recv.msg.slot, recv.sig);
      // bug found: missing !node.phase.Late? - should not vote twice if already voted once
      var timeout := !node.phase.Late? && !Shared.CheckMinorViewCertNoProofs(node.cert) && Shared.CheckMinorViewCertNoProofs(cert');
      if Shared.CheckViewCertNoProofs(cert') then
        Option.Some(Receive(Option.Some(cert'), timeout))
      else
        Option.Some(Receive(Option.None, timeout))
    else if recv.Timeout? && node.phase.Early? && Shared.ForwardPhase(duration, node.phase, recv.time).Late? then
      Option.Some(Send)
    else
      Option.None
  }

  // function ComputeClaim<Value(==), Sig>(node: Node) : Shared.AuthSlot {
  function ComputeClaim<Value(==), Sig>(claim: Shared.AuthSlot, prev: Option.T<Shared.ViewCert>) : Shared.AuthSlot {
    // if claim.AuthEntry? || prev.None? then
    //   claim

    if claim.AuthEntry? then
      claim
    else if prev.None? then
      Shared.AuthNull
    else
      Shared.ComputePrevClaim(prev.v)
      // var claim0 := Shared.LatestClaim(prev.v);
      // if claim0.AuthEntry? then
      //   var cert := prev.v;
      //   Shared.AuthOld(cert.val.v, cert.view, claim0.proof)
      // else
      //   claim0
  }

  // lemma TempCheck<Value, Sig>(node: Node, node': Node, recv: API.Receive<Message, Argument, Sig>)
  //   requires node' == Run(node, recv).0
  //   requires node.phase.Dormant?
  //   ensures (recv.Call? || recv.Message?) <==> !node'.phase.Dormant?
  // {
  //   if !node'.phase.Dormant? {
  //     assert recv.Call? || recv.Message?;
  //   }
  //   if ((recv.Call? && recv.arg.Start?) || recv.Message?) {
  //     assert !node'.phase.Dormant?;
  //   }
  // }

  function Run<Value(==), Sig>(node: Node, recv: API.Receive<Message, Argument, Sig>) : (Node, seq<API.Transmit<Message>>) {
    var duration := Shared.NewViewDuration(peers := |node.cert.reports|, duration0 := node.duration0, view := node.view);
    var otime := if recv.Timeout? then Option.Some(recv.time) else Option.None;
    var meta := NodeInfo(node, recv);
    var eto := meta.Some? && meta.v.Receive? && meta.v.timeout;
    var phase := if recv.Timeout? || (recv.Call? && !recv.arg.Claim?) || (meta.Some? && meta.v.Receive? && meta.v.timeout) then Shared.UpdatePhase(duration, node.phase, otime, eto) else node.phase;
    // bug found: passed off old claim as current claim if !node.claim.AuthEntry? && node.prev.Some?
    // var claim := if node.claim.AuthEntry? || node.prev.None? then node.claim else Shared.LatestClaim(node.prev.v);
    var claim := ComputeClaim(node.claim, node.prev);
    if meta.Some? && meta.v.NewStart? then
      (node.(phase := phase, prev := recv.arg.prev), [])
    else if meta.Some? && meta.v.NewClaim? then
      (node.(phase := phase, claim := Shared.AuthEntry(recv.arg.val, recv.arg.proof)), [])
    else if meta.Some? && meta.v.Receive? then
      // bug found: should not send twice if already sent
      var send := if meta.v.timeout then Shared.TransmitAll(|node.cert.reports|, Message(claim)) else [];
      (node.(phase := phase, cert := UpdateCert(node.cert, recv.src, recv.msg.slot, recv.sig)), send)
    else if meta.Some? && meta.v.Send? then
      (node.(phase := phase), Shared.TransmitAll(|node.cert.reports|, Message(claim)))
    else
      (node.(phase := phase), [])
  }

  function Program<Value(==), Sig>(duration0: nat) : API.Program<Node<Value, Sig>, Message<Value, Sig>, Argument<Value, Sig>, Sig> {
    API.Program(API.EmptyAuth, Init(duration0 := duration0), Run)
  }
}

module ByzantineCompoundVotingRoundImplementation {
  import Option
  import Codec
  import Codecs
  import Copair
  import API
  import API2
  import Shared = SharedCode

  import Early = ByzantineEphemeralVotingRoundImplementation
  import Late = ByzantineLatentVotingRoundImplementation

  type Node<Value, Sig> = (Early.Node, Late.Node<Value, Sig>)
  type Message<Value, Sig> = Copair.T<Early.Message<Value>, Late.Message>
  datatype Argument<Value, Sig> = 
  | Start(prev: Option.T<Shared.ViewCert<Value, Sig>>)
  | Claim(val: Value)

  function New<Value, Sig>(peers: nat, duration0: nat, phase: Shared.Phase, view: nat) : Node<Value, Sig> {
    (Early.New(peers, duration0, phase, view), Late.New(peers, duration0, phase, view))
  }

  function MessageCodec<Value, Sig>(auxcodec: Shared.AuxCodec) : Codec.Codec<Message> {
    Codecs.Copair(Early.MessageCodec(auxcodec), Late.MessageCodec(auxcodec))
  }

  lemma MessageCodecLossless<Value(!new), Sig(!new)>(auxcodec: Shared.AuxCodec)
    requires Shared.Lossless(auxcodec)
    ensures Codec.Lossless(MessageCodec(auxcodec))
  {
    Early.MessageCodecLossless(auxcodec);
    Late.MessageCodecLossless(auxcodec);
    Codecs.CopairLossless(Early.MessageCodec(auxcodec), Late.MessageCodec(auxcodec));
  }

  function{:opaque} SeqFilter<T>(pred:T -> bool, xs:seq) : (ys:seq)
    ensures forall x | x in xs && pred(x) :: x in ys
    ensures forall x | x in xs && !pred(x) :: x !in ys
    ensures forall x | x in ys :: x in xs && pred(x)
  {
    if xs == [] then
      []
    else if pred(xs[0]) then
      [xs[0]] + SeqFilter(pred, xs[1..])
    else
      SeqFilter(pred, xs[1..])
  }

  function Auth<Value, Sig>(msg: Message) : seq<(nat, Message, Sig)> {
    // TODO check view?
    if msg.I1? && msg.1.slot.AuthEntry? then
      var proof := msg.1.slot.proof;
      var msg := Copair.I0(Early.Message(msg.1.slot.val));
      var all: seq<(nat, Message, Option.T<Sig>)> := seq(|proof|, (i:nat) requires i < |proof| => (i, msg, proof[i]));
      var select := (x:(nat, Message, Option.T<Sig>)) => x.0 < |proof| && proof[x.0].Some?;
      var pick := SeqFilter(select, all);
      seq(|pick|, (i:nat) requires i < |pick| => assert pick[i] in pick && pick[i].2.Some?; (pick[i].0, pick[i].1, pick[i].2.v))
    else
      []
  }

  type Private<Value, Sig> = Copair.T<Early.Metadata<Sig>, Late.Metadata>

  function NodeInfo<Value(==), Sig>(node: Node, recv: API.Receive<Message,Argument,Sig>) : Option.T<Private> {
    if recv.Call? && recv.arg.Claim? then
      var meta0 := Early.NodeInfo(node.0, API.Call(Early.Claim(recv.arg.val)));
      if meta0.Some? then
        Option.Some(Copair.I0(meta0.v))
      else
        Option.None
    else if recv.Message? && recv.msg.I0? then
      var meta0 := Early.NodeInfo(node.0, API.Message(recv.src, recv.msg.0, recv.sig));
      if meta0.Some? then
        Option.Some(Copair.I0(meta0.v))
      else
        Option.None
    else if recv.Message? && recv.msg.I1? then
      var meta1 := Late.NodeInfo(node.1, API.Message(recv.src, recv.msg.1, recv.sig));
      if meta1.Some? then
        Option.Some(Copair.I1(meta1.v))
      else
        Option.None
    // bug fixed: forgot whole case of recv.Timeout?
    else if recv.Timeout? then
      var meta1 := Late.NodeInfo(node.1, API.Timeout(recv.time));
      if meta1.Some? then
        Option.Some(Copair.I1(meta1.v))
      else
        Option.None
    else
      Option.None
  }

  function Split<Value, Sig>(recv: API.Receive<Message,Argument,Sig>, priv: Option.T<Private>) : (Option.T<Early.Argument<Value>>, Option.T<Late.Argument>) {
    if recv.Timeout? then
      (Option.None, Option.None)
    else if recv.Call? && recv.arg.Start? then
      (Option.Some(Early.Start), Option.Some(Late.Start(recv.arg.prev)))
    else if recv.Call? && recv.arg.Claim? then
      (Option.Some(Early.Claim(recv.arg.val)), Option.None)
    else if recv.Message? && recv.msg.I0? then
      if priv.Some? && priv.v.I0? && priv.v.0.Receive? && priv.v.0.proof.Some? then
        (Option.None, Option.Some(Late.Claim(recv.msg.0.val, priv.v.0.view, priv.v.0.proof.v)))
      else
        (Option.None, Option.None)
    else if recv.Message? && recv.msg.I1? then
      if priv.Some? && priv.v.I1? && priv.v.1.Receive? && priv.v.1.timeout then
        (Option.Some(Early.EarlyTimeout), Option.None)
      else
        (Option.None, Option.None)
    else
      (Option.None, Option.None)
  }

  predicate {:opaque} ViewsMatch(nodes: seq<Option.T<(Early.Node, Late.Node)>>) {
    && forall i: nat | i < |nodes| && nodes[i].Some? :: nodes[i].v.0.view == nodes[i].v.1.view
  }

  function Sync<Value(==), Sig>() : API2.Sync<Early.Node, Late.Node, Early.Message<Value>, Late.Message, Argument<Value, Sig>, Early.Argument<Value>, Late.Argument, Sig, Private<Value, Sig>> {
    API2.Sync(auth := Auth, init := ViewsMatch, dispatch := Split)
  }

  function Coupling<Value(==), Sig>(duration0: nat) : API2.Coupling<Early.Node, Late.Node, Early.Message<Value>, Late.Message, Argument<Value, Sig>, Early.Argument<Value>, Late.Argument, Sig, Private<Value, Sig>> {
    API2.Coupling(0 := Early.Program(duration0 := duration0), 1 := Late.Program(duration0 := duration0), joint := Sync())
  }

  function Program<Value(==), Sig>(duration0: nat) : API.Program<Node, Message, Argument, Sig> {
    API2.Program(Coupling(duration0 := duration0), NodeInfo)
  }
}

module ByzantineGradedVoterImplementation {
  import Codec
  import Codecs
  import Copair
  import Option
  import Shared = SharedCode
  import API
  import API2

  import Main = ByzantineCompoundVotingRoundImplementation
  import Commit = ByzantineEphemeralVotingRoundImplementation
  import Early = ByzantineEphemeralVotingRoundImplementation

  type Node<Value, Sig> = (Main.Node, Commit.Node)
  type Message<Value, Sig> = Copair.T<Main.Message, Commit.Message>
  type Argument<Value, Sig> = Main.Argument<Value, Sig>
  
  function New<Value, Sig>(peers: nat, duration0: nat, phase: Shared.Phase, view: nat) : Node<Value, Sig> {
    (Main.New(peers, duration0, phase, view), Commit.New(peers, duration0, phase, view))
  }

  function MessageCodec<Value, Sig>(auxcodec: Shared.AuxCodec) : Codec.Codec<Message> {
    Codecs.Copair(Main.MessageCodec(auxcodec), Commit.MessageCodec(auxcodec))
  }

  lemma MessageCodecLossless<Value(!new), Sig(!new)>(auxcodec: Shared.AuxCodec)
    requires Shared.Lossless(auxcodec)
    ensures Codec.Lossless(MessageCodec(auxcodec))
  {
    Main.MessageCodecLossless(auxcodec);
    Commit.MessageCodecLossless(auxcodec);
    Codecs.CopairLossless(Main.MessageCodec(auxcodec), Commit.MessageCodec(auxcodec));
  }

  type Metadata<Value, Sig> = Main.Private

  function NodeInfo<Value(==), Sig>(node: Node, recv:API.Receive<Message,Argument,Sig>) : Option.T<Metadata<Value, Sig>> {
    if recv.Call? && recv.arg.Claim? then
      Main.NodeInfo(node.0, API.Call(recv.arg))
    else if recv.Message? && recv.msg.I0? then
      Main.NodeInfo(node.0, API.Message(recv.src, recv.msg.0, recv.sig))
    // bug fixed: forgot whole case of recv.Timeout?
    else if recv.Timeout? then
      Main.NodeInfo(node.0, API.Timeout(recv.time))
    else
      Option.None
  }

  function Split<Value, Sig>(recv: API.Receive<Message,Argument,Sig>, priv: Option.T<Metadata<Value, Sig>>) : (Option.T<Main.Argument<Value, Sig>>, Option.T<Commit.Argument>) {
    if recv.Timeout? then
      (Option.None, Option.None)
    else if recv.Call? && recv.arg.Start? then
      (Option.Some(recv.arg), Option.Some(Commit.Start))
    else if recv.Call? && recv.arg.Claim? then
      (Option.Some(recv.arg), Option.None)
    else if recv.Message? && recv.msg.I0? then
      if priv.Some? && priv.v.I0? && priv.v.0.Receive? && priv.v.0.proof.Some? then
        if recv.msg.0.I0? then
          (Option.None, Option.Some(Commit.Claim(recv.msg.0.0.val)))
        else
          // unreachable
          (Option.None, Option.None)
      else if priv.Some? && priv.v.I1? && priv.v.1.Receive? && priv.v.1.timeout then
        (Option.None, Option.Some(Commit.EarlyTimeout))
      else
        (Option.None, Option.None)
    else if recv.Message? && recv.msg.I1? then
      (Option.None, Option.None)
    else
      (Option.None, Option.None)
  }
      
  predicate {:opaque} ViewsMatch(nodes: seq<Option.T<(Main.Node, Commit.Node)>>) {
    && forall i: nat | i < |nodes| && nodes[i].Some? :: nodes[i].v.0.0.view == nodes[i].v.1.view
  }

  function Sync<Value(==), Sig>() : API2.Sync<Main.Node, Commit.Node, Main.Message<Value, Sig>, Commit.Message, Argument<Value, Sig>, Main.Argument<Value, Sig>, Commit.Argument, Sig, Main.Private<Value, Sig>> {
    API2.Sync(auth := API.EmptyAuth, init := ViewsMatch, dispatch := Split)
  }

  function Coupling<Value(==), Sig>(duration0: nat) : API2.Coupling<Main.Node, Commit.Node, Main.Message<Value, Sig>, Commit.Message, Argument<Value, Sig>, Main.Argument<Value, Sig>, Commit.Argument, Sig, Main.Private<Value, Sig>> {
    API2.Coupling(0 := Main.Program(duration0 := duration0), 1 := Commit.Program(duration0 := duration0), joint := Sync())
  }

  function Program<Value(==), Sig>(duration0: nat) : API.Program<Node, Message, Argument, Sig> {
    API2.Program(Coupling(duration0 := duration0), NodeInfo)
  }
}

module ByzantineGradecastImplementation {
  import Codec
  import Codecs
  import Copair
  import Option
  import Partition
  import Quorum
  import Seq
  import Shared = SharedCode
  import API
  import API2
  import APIMap

  // TODO Proposer will eventually need new-view vote attachments
  import Proposer = ProposalImplementation
  import Voter = ByzantineGradedVoterImplementation
  import Prepare = ByzantineEphemeralVotingRoundImplementation
  import Compound = ByzantineCompoundVotingRoundImplementation
  import ViewChange = ByzantineLatentVotingRoundImplementation

  type Node<Value, Sig> = (Proposer.Node<Value, Sig>, Voter.Node<Option.T<Value>, Sig>)
  type Message<Value, Sig> = Copair.T<Proposer.Message<Value, Sig>, Voter.Message<Option.T<Value>, Sig>>

  type Argument<Value, Sig> = Proposer.Argument

  function MessageCodec<Value, Sig>(auxcodec: Shared.AuxCodec) : Codec.Codec<Message> {
    var oauxcodec := Shared.AuxCodec(val := Codecs.Option(auxcodec.val), sig := auxcodec.sig);
    Codecs.Copair(Proposer.MessageCodec(auxcodec), Voter.MessageCodec(oauxcodec))
  }

  lemma MessageCodecLossless<Value(!new), Sig(!new)>(auxcodec: Shared.AuxCodec)
    requires Shared.Lossless(auxcodec)
    ensures Codec.Lossless(MessageCodec(auxcodec))
  {
    Codecs.OptionLossless(auxcodec.val);
    var oauxcodec := Shared.AuxCodec(val := Codecs.Option(auxcodec.val), sig := auxcodec.sig);
    Proposer.MessageCodecLossless(auxcodec);
    Voter.MessageCodecLossless(oauxcodec);
    Codecs.CopairLossless(Proposer.MessageCodec(auxcodec), Voter.MessageCodec(oauxcodec));
    reveal Codec.LogicalEncoding();
  }

  type Metadata<Value> = Proposer.Metadata

  function NodeInfo<Value, Sig>(node: Node, recv: API.Receive<Message, Argument, Sig>) : Option.T<Metadata> {
    if recv.Call? then
      Proposer.NodeInfo<Value, Sig>(node.0, API.Call(recv.arg))
    else if recv.Message? && recv.msg.I0? then
      Proposer.NodeInfo(node.0, API.Message(recv.src, recv.msg.0, recv.sig))
    else
      Option.None
  }

  function Split<Value, Sig>(recv: API.Receive<Message<Value, Sig>, Argument<Value, Sig>, Sig>, priv: Option.T<Metadata>) : (Option.T<Proposer.Argument<Value, Sig>>, Option.T<Voter.Argument<Option.T<Value>, Sig>>) {
    if recv.Timeout? then
      (Option.None, Option.None)
    else if recv.Call? then
      var prev := if recv.arg.pay.ClientPayload? then Option.None else Option.Some(recv.arg.pay.prev);
      var arg := Compound.Start(prev);
      (Option.Some(recv.arg), Option.Some(arg))
    else if recv.Message? && recv.msg.I0? then
      var meta0 := priv;
      if meta0.Some? && meta0.v.Receive? then
        (Option.None, Option.Some(Compound.Claim(meta0.v.val)))
      else
        (Option.None, Option.None)
    else if recv.Message? && recv.msg.I1? then
      // TODO will need to require retransmit eventually
      (Option.None, Option.None)
    else
      assert false;
      (Option.None, Option.None)
  }

  predicate {:opaque} ViewsMatch(nodes: seq<Option.T<Node>>) {
    && forall i: nat | i < |nodes| && nodes[i].Some? :: nodes[i].v.0.view == nodes[i].v.1.0.0.view
  }

  function Sync<Value(==), Sig>() : API2.Sync<Proposer.Node, Voter.Node<Option.T<Value>, Sig>, Proposer.Message<Value, Sig>, Voter.Message<Option.T<Value>, Sig>, Argument<Value, Sig>, Proposer.Argument<Value, Sig>, Voter.Argument<Option.T<Value>, Sig>, Sig, Proposer.Metadata> {
    API2.Sync(auth := API.EmptyAuth, init := ViewsMatch, dispatch := Split)
  }

  function Coupling<Value(==), Sig>(leader0: nat, duration0: nat) : API2.Coupling<Proposer.Node, Voter.Node<Option.T<Value>, Sig>, Proposer.Message<Value, Sig>, Voter.Message<Option.T<Value>, Sig>, Argument<Value, Sig>, Proposer.Argument<Value, Sig>, Voter.Argument<Option.T<Value>, Sig>, Sig, Proposer.Metadata> {
    API2.Coupling(
      0 := Proposer.Program<Value, Sig>(leader0 := leader0),
      1 := Voter.Program<Option.T<Value>, Sig>(duration0 := duration0),
      joint := Sync<Value, Sig>())
  }

  function Program<Value(==), Sig>(leader0: nat, duration0: nat) : API.Program<Node, Message, Argument, Sig> {
    API2.Program(Coupling(leader0 := leader0, duration0 := duration0), NodeInfo)
  }

  datatype NodeParameters = NodeParameters(
    peers: nat,
    leader0: nat,
    duration0: nat,
    id: nat,
    phase: Shared.Phase,
    view: nat)

  function NewNode<Value, Sig>(params: NodeParameters) : Node<Value, Sig> {
    New(
      peers := params.peers,
      leader0 := params.leader0,
      duration0 := params.duration0,
      id := params.id,
      phase := params.phase,
      view := params.view)
  }

  function New<Value, Sig>(peers: nat, leader0: nat, duration0: nat, id: nat, phase: Shared.Phase, view: nat) : Node<Value, Sig> {
    (Proposer.New(peers := peers, leader0 := leader0, id := id, view := view), Voter.New(peers := peers, duration0 := duration0, phase := phase, view := view))
  }

  datatype GlobalParameters = GlobalParameters(honest: seq<bool>, leader0: nat, duration0: nat, view: nat, clock: nat)

  function ExtractGlobal(vparams: seq<Option.T<NodeParameters>>) : GlobalParameters {
    var honest := Shared.MapSome(vparams);
    var picked := Seq.Find(honest);
    Seq.FindFirstTrueAt(honest, picked);
    Partition.Count1(honest);

    if Partition.Count(honest) > 0 then
      var i: nat :| i < |honest| && honest[i];
      Seq.FindFirstTrueAt(honest, i);
      var nparams := vparams[picked].v;
      GlobalParameters(
        honest := Shared.MapSome(vparams),
        leader0 := nparams.leader0,
        duration0 := nparams.duration0,
        view := nparams.view,
        clock := if nparams.phase.Dormant? then nparams.phase.clock else 0)
    else
      GlobalParameters(
        honest := Shared.MapSome(vparams),
        leader0 := 0,
        duration0 := 0,
        view := 0,
        clock := 0)
  }

  predicate CheckGlobal(gparams: GlobalParameters) {
    && Quorum.Supermajority(|gparams.honest|, Partition.Count(gparams.honest))
    && gparams.duration0 > 0
    && gparams.leader0 < |gparams.honest|
    && gparams.clock == 0
  }

  function SampleGlobal(gparams: GlobalParameters) : seq<Option.T<NodeParameters>> {
    seq(|gparams.honest|, (i: nat) requires i < |gparams.honest| =>
      if gparams.honest[i] then
        var nparams := NodeParameters(
          peers := |gparams.honest|,
          leader0 := gparams.leader0,
          duration0 := gparams.duration0,
          id := i,
          phase := Shared.Dormant(gparams.clock),
          view := gparams.view);
        Option.Some(nparams)
      else
        Option.None)
  }

  predicate CheckAll(vparams: seq<Option.T<NodeParameters>>) {
    && CheckGlobal(ExtractGlobal(vparams))
    && (vparams == SampleGlobal(ExtractGlobal(vparams)))
  }

  lemma InitInstantiate<Value, Sig>(vparams: seq<Option.T<NodeParameters>>)
    requires CheckAll(vparams)
    ensures Program<Value, Sig>(leader0 := ExtractGlobal(vparams).leader0, duration0 := ExtractGlobal(vparams).duration0).init(API.Instantiate(NewNode, vparams))
  {
    reveal API.Instantiate();

    var gparams := ExtractGlobal(vparams);

    var nodes := API.Instantiate(NewNode<Value, Sig>, vparams);
    var prog := Coupling(gparams.leader0, gparams.duration0);

    assert Shared.MapSome(nodes) == gparams.honest;

    reveal API2.SplitNodes0();
    reveal API2.SplitNodes1();

    var nodes0 := API2.SplitNodes0(nodes);
    var nodes1 := API2.SplitNodes1(nodes);

    assert Shared.MapSome(nodes) == Shared.MapSome(nodes0);
    assert Shared.MapSome(nodes) == Shared.MapSome(nodes1);

    var nodes10 := API2.SplitNodes0(nodes1);
    var nodes100 := API2.SplitNodes0(nodes10);
    var nodes101 := API2.SplitNodes1(nodes10);
    assert Shared.MapSome(nodes) == Shared.MapSome(nodes10);
    assert Shared.MapSome(nodes) == Shared.MapSome(nodes100);
    assert Shared.MapSome(nodes) == Shared.MapSome(nodes101);

    var nodes11 := API2.SplitNodes1(nodes1);
    assert Shared.MapSome(nodes) == Shared.MapSome(nodes11);

    assert Proposer.Init(gparams.leader0)(nodes0) by {
      reveal Proposer.NodeConfig();
      reveal Proposer.NodeConfigAt();
      assert Proposer.NodeConfig(nodes0, gparams.leader0);
    }
    assert prog.0.init(nodes0);

    var prog1 := Voter.Coupling(gparams.duration0);
    var prog10 := Compound.Coupling(gparams.duration0);

    assert prog10.0.init(nodes100) by {
      reveal Prepare.NodeConfig();
      reveal ViewChange.NodeConfig();
      reveal Prepare.NodeConfigAt();
      reveal ViewChange.NodeConfigAt();
      reveal Compound.ViewsMatch();
      reveal Voter.ViewsMatch();

      forall i: nat | i < |nodes100| && nodes100[i].Some?
        ensures Prepare.NodeConfigAt(nodes100, gparams.duration0, nodes100[i].v)
      {
        forall id': nat | id' < |nodes100| && nodes100[id'].Some?
          ensures Prepare.NodeConfigAtView(|nodes100|, gparams.duration0, nodes100[i].v, nodes100[id'].v.view)
        {
          assert |nodes100[i].v.votes| == |nodes100|;
          assert nodes100[i].v.duration0 == gparams.duration0;
          assert nodes100[i].v.phase == Shared.Dormant(0);
          assert nodes100[i].v.view == nodes100[id'].v.view;
        }
      }
      assert Prepare.NodeConfig(nodes100, gparams.duration0);
    }

    assert prog10.1.init(nodes101) by {
      reveal Prepare.NodeConfig();
      reveal ViewChange.NodeConfig();
      reveal Prepare.NodeConfigAt();
      reveal ViewChange.NodeConfigAt();
      reveal Compound.ViewsMatch();
      reveal Voter.ViewsMatch();
    }

    assert prog10.joint.init(nodes10) by {
      reveal Prepare.NodeConfig();
      reveal ViewChange.NodeConfig();
      reveal Prepare.NodeConfigAt();
      reveal ViewChange.NodeConfigAt();
      reveal Compound.ViewsMatch();
      reveal Voter.ViewsMatch();
    }

    assert prog1.0.init(nodes10) by {
      reveal Prepare.NodeConfig();
      reveal ViewChange.NodeConfig();
      reveal Prepare.NodeConfigAt();
      reveal ViewChange.NodeConfigAt();
      reveal Compound.ViewsMatch();
      reveal Voter.ViewsMatch();
    }

    assert prog1.1.init(nodes11) by {
      reveal Prepare.NodeConfig();
      reveal ViewChange.NodeConfig();
      reveal Prepare.NodeConfigAt();
      reveal ViewChange.NodeConfigAt();
      reveal Compound.ViewsMatch();
      reveal Voter.ViewsMatch();
    }

    assert prog1.joint.init(nodes1) by {
      reveal Prepare.NodeConfig();
      reveal ViewChange.NodeConfig();
      reveal Prepare.NodeConfigAt();
      reveal ViewChange.NodeConfigAt();
      reveal Compound.ViewsMatch();
      reveal Voter.ViewsMatch();
    }


    assert Voter.Program<Option.T<Value>, Sig>(duration0 := gparams.duration0).init(nodes1);

    assert prog.1.init(nodes1) by {
      reveal Prepare.NodeConfig();
      reveal ViewChange.NodeConfig();
      reveal Prepare.NodeConfigAt();
      reveal ViewChange.NodeConfigAt();
      reveal Compound.ViewsMatch();
      reveal Voter.ViewsMatch();
    }
    reveal ViewsMatch();

    assert API2.InitProduct(API.EmptyInit, prog.0.init, prog.1.init)(nodes);
  }

  function SampleNode<Value(==), Sig>(peers: nat, leader0: nat, duration0: nat, id: nat, view: nat) : Node {
    New(peers := peers, leader0 := leader0, duration0 := duration0, id := id, phase := Shared.Dormant(0), view := view)
  }

  datatype Parameters = Parameters(honest: seq<bool>, leader0: nat, duration0: nat, view: nat)

  function Sample<Value(==), Sig>(params: Parameters) : (sample: seq<Option.T<Node>>) {
    seq(|params.honest|, (i: nat) requires i < |params.honest| => if params.honest[i] then Option.Some(SampleNode(|params.honest|, params.leader0, params.duration0, i, params.view)) else Option.None)
  }

  predicate Check(params: Parameters) {
    && params.duration0 > 0
    && params.leader0 < |params.honest|
    && Quorum.Supermajority(|params.honest|, Partition.Count(params.honest))
  }

  lemma SampleInit<Value, Sig>(params: Parameters)
    requires Check(params)
    ensures Program<Value, Sig>(params.leader0, params.duration0).init(Sample(params))
  {
    var nodes := Sample<Value, Sig>(params);
    var prog := Coupling(params.leader0, params.duration0);

    assert Shared.MapSome(nodes) == params.honest;

    reveal API2.SplitNodes0();
    reveal API2.SplitNodes1();

    var nodes0 := API2.SplitNodes0(nodes);
    var nodes1 := API2.SplitNodes1(nodes);

    var nodes10 := API2.SplitNodes0(nodes1);
    var nodes100 := API2.SplitNodes0(nodes10);
    var nodes101 := API2.SplitNodes1(nodes10);
    assert Shared.MapSome(nodes) == Shared.MapSome(nodes100);
    assert Shared.MapSome(nodes) == Shared.MapSome(nodes101);

    var nodes11 := API2.SplitNodes1(nodes1);
    assert Shared.MapSome(nodes) == Shared.MapSome(nodes11);

    assert Proposer.Init(params.leader0)(nodes0) by {
      reveal Proposer.NodeConfig();
      reveal Proposer.NodeConfigAt();
      assert Proposer.NodeConfig(nodes0, params.leader0);
    }
    assert prog.0.init(nodes0);
    assert prog.1.init(nodes1) by {
      reveal Prepare.NodeConfig();
      reveal ViewChange.NodeConfig();
      reveal Prepare.NodeConfigAt();
      reveal ViewChange.NodeConfigAt();
      reveal Compound.ViewsMatch();
      reveal Voter.ViewsMatch();
    }
    reveal ViewsMatch();

    assert API2.InitProduct(API.EmptyInit, prog.0.init, prog.1.init)(nodes);
  }
}

module ByzantineBroadcastImplementation {
  import Codec
  import Codecs
  import Copair
  import Option
  import Partition
  import Quorum
  import Seq
  import Set

  import Shared = SharedCode
  import API
  import APIMap
  
  import Proposer = ProposalImplementation
  import Prepare = ByzantineEphemeralVotingRoundImplementation
  import Commit = ByzantineEphemeralVotingRoundImplementation
  import ViewChange = ByzantineLatentVotingRoundImplementation

  import View = ByzantineGradecastImplementation

  datatype NodeParameters = NodeParameters(peers: nat, id: nat, leader0: nat, duration0: nat)
  datatype NodeGlobal = NodeGlobal(params: NodeParameters, clock: nat)
  type Node<Value, Sig> = APIMap.DefaultMap<nat, View.Node<Value, Sig>, NodeGlobal>
  type Message<Value, Sig> = (nat, View.Message<Value, Sig>)
  datatype Argument<Value, Sig> = Argument(val: Value)
  
  type PhysicalMessage<Value, Sig> = seq<Copair.T<nat, View.Message<Value, Sig>>>

  function PhysicalCodec<Value, Sig>(auxcodec: Shared.AuxCodec) : Codec.Codec<PhysicalMessage> {
    Codecs.Seq(Codecs.Copair(Codecs.Nat, View.MessageCodec(auxcodec)))
  }

  function EncodeMessage<Value, Sig>(msg: Message) : PhysicalMessage {
    [Copair.I0(msg.0), Copair.I1(msg.1)]
  }

  function DecodeMessage<Value, Sig>(val: PhysicalMessage) : Message {
    var zero := Copair.I1(Copair.I0(Copair.I1(ViewChange.Message(Shared.AuthNull))));
    if |val| != 2 then
      (0, zero)
    else if !val[0].I0? || !val[1].I1? then
      (0, zero)
    else
      (val[0].0, val[1].1)
  }
    
  function MessageCodec<Value, Sig>(auxcodec: Shared.AuxCodec) : Codec.Codec<Message> {
    Codec.Compose(PhysicalCodec(auxcodec), EncodeMessage, DecodeMessage)
  }

  lemma MessageCodecLossless<Value(!new), Sig(!new)>(auxcodec: Shared.AuxCodec)
    requires Shared.Lossless(auxcodec)
    ensures Codec.Lossless(MessageCodec(auxcodec))
  {
    Codecs.NatLossless();
    View.MessageCodecLossless(auxcodec);
    Codecs.CopairLossless(Codecs.Nat, View.MessageCodec(auxcodec));
    Codecs.SeqLossless(Codecs.Copair(Codecs.Nat, View.MessageCodec(auxcodec)));
    reveal Codec.LogicalEncoding();
    Codec.CompositionLossless(PhysicalCodec(auxcodec), EncodeMessage, DecodeMessage);
  }

  datatype Metadata<Value, Sig> =
    | InView(meta: ViewChange.Metadata<Option.T<Value>, Sig>)
    | Commit(val: Option.T<Value>, proof: Shared.Proof<Sig>)
    
  function NewView(vglob: (nat, NodeGlobal)) : View.Node {
    var view := vglob.0;
    var glob := vglob.1;
    View.New(
      peers := glob.params.peers,
      leader0 := glob.params.leader0,
      duration0 := glob.params.duration0,
      id := glob.params.id,
      phase := Shared.Dormant(clock := glob.clock),
      view := view)
  }

  function NodeInfo<Value(==), Sig>(node: Node, recv: API.Receive<Message, Argument, Sig>) : Option.T<Metadata> {
    if recv.Message? && recv.msg.1.I1? && recv.msg.1.1.I0? && recv.msg.1.1.0.I1? then
      var node := APIMap.Lookup(NewView, node, recv.msg.0);
      var recvc := API.Message(recv.src, recv.msg.1.1.0.1, recv.sig);
      var info := ViewChange.NodeInfo(node.1.0.1, recvc);
      if info.None? then
        Option.None
      else
        Option.Some(InView(meta := info.v))
    else if recv.Message? && recv.msg.1.I1? && recv.msg.1.1.I1? then
      var node := APIMap.Lookup(NewView, node, recv.msg.0);
      var recvc := API.Message(recv.src, recv.msg.1.1.1, recv.sig);
      var info := Commit.NodeInfo(node.1.1, recvc);
      if info.Some? && info.v.Receive? && info.v.proof.Some? then // && recv.msg.1.1.1.val.Some? then
        // Option.Some(Commit(val := recv.msg.1.1.1.val.v, proof := info.v.proof.v))
        Option.Some(Commit(val := recv.msg.1.1.1.val, proof := info.v.proof.v))
      else
        Option.None
    else
      Option.None
  }

  function Split<Value, Sig>(recv: API.Receive<Message, Argument, Sig>, priv: Option.T<Metadata>) : map<nat, View.Argument<Value, Sig>> {
    if recv.Timeout? then
      map[]
    else if recv.Call? then
      map[0 := Proposer.Argument(pay := Proposer.ClientPayload(val := recv.arg.val))]
    else if recv.Message? && recv.msg.1.I1? && recv.msg.1.1.I0? && recv.msg.1.1.0.I1? && priv.Some? && priv.v.InView? && priv.v.meta.Receive? && priv.v.meta.cert.Some? then
      var nextview := recv.msg.0 + 1;
      var cert := priv.v.meta.cert.v;
      map[nextview := Proposer.Argument(pay := Proposer.NewViewPayload(prev := cert))]
    else
      map[]
  }

  function {:opaque} SeqFilter<T>(pred:T -> bool, xs:seq) : (ys:seq)
    ensures forall x | x in xs && pred(x) :: x in ys
    ensures forall x | x in xs && !pred(x) :: x !in ys
    ensures forall x | x in ys :: x in xs && pred(x)
  {
    if xs == [] then
      []
    else if pred(xs[0]) then
      [xs[0]] + SeqFilter(pred, xs[1..])
    else
      SeqFilter(pred, xs[1..])
  }

  lemma SeqFlattenIn<T>(xs: seq<seq>, x: T)
    requires x in SeqFlatten(xs)
    ensures exists ms :: x in ms && ms in xs
  {
    reveal SeqFlatten();
  }

  function {:opaque} SeqFlatten(xs: seq<seq>) : seq {
    if |xs| == 0 then
      []
    else
      xs[0] + SeqFlatten(xs[1..])
  }

  function AuthTargetSlot<Value, Sig>(slot: Shared.AuthSlot<Option.T<Value>, Sig>) : seq<(nat, Message, Sig)> {
    if slot.AuthOld? then
      var proof := slot.proof;
      var pmsg := Prepare.Message(slot.val);
      var vmsg: View.Message<Value, Sig> := Copair.I1(Copair.I0(Copair.I0(pmsg)));
      var msg: Message<Value, Sig> := (slot.view, vmsg);
      var all: seq<(nat, Message, Option.T<Sig>)> := seq(|proof|, (i: nat) requires i < |proof| => (i, msg, proof[i]));
      var select := (x: (nat, Message, Option.T<Sig>)) => x.0 < |proof| && proof[x.0].Some?;
      var pick := SeqFilter(select, all);
      seq(|pick|, (i:nat) requires i < |pick| => assert pick[i] in pick && pick[i].2.Some?; (pick[i].0, pick[i].1, pick[i].2.v))
    else
      []
  }

  function AuthViewChange<Value, Sig>(msg: ViewChange.Message<Option.T<Value>, Sig>) : seq<(nat, Message, Sig)> {
    AuthTargetSlot(msg.slot)
  }

  function ReportAsSlot<Value, Sig>(val: Option.T<Value>, report: Shared.ViewReport<Value, Sig>) : Shared.AuthSlot<Value, Sig> {
    if report.ReportEntry? && val.Some? then
      Shared.AuthEntry(val := val.v, proof := report.proof)
    else if report.ReportOld? then
      Shared.AuthOld(val := report.val, view := report.view, proof := report.proof)
    else
      // ReportNull or val.None?
      Shared.AuthNull
  }

  function ReportAsOldSlot<Value, Sig>(val: Option.T<Value>, view: nat, report: Shared.ViewReport<Value, Sig>) : Shared.AuthSlot<Value, Sig> {
    if report.ReportEntry? && val.Some? then
      Shared.AuthOld(val := val.v, view := view, proof := report.proof)
    else if report.ReportOld? then
      Shared.AuthOld(val := report.val, view := report.view, proof := report.proof)
    else
      // ReportNull or val.None?
      Shared.AuthNull
  }

  function AuthTargetReport<Value, Sig>(val: Option.T<Option.T<Value>>, view: nat, id: nat, report: Shared.ViewReport<Option.T<Value>, Sig>) : (nat, Message, Sig) {
    var vcmsg: ViewChange.Message<Option.T<Value>, Sig> := ViewChange.Message(slot := ReportAsSlot(val, report));
    var vmsg: View.Message<Value, Sig> := Copair.I1(Copair.I0(Copair.I1(vcmsg)));
    (id, (view, vmsg), report.sig)
  }

  function AuthNewViewRoot<Value, Sig>(pay: Proposer.Payload) : seq<(nat, Message, Sig)> {
    if pay.NewViewPayload? then
      var cert := pay.prev;
      var all: seq<(nat, Option.T<Shared.ViewReport<Option.T<Value>, Sig>>)> := seq(|cert.reports|, (i: nat) requires i < |cert.reports| => (i, cert.reports[i]));
      var select := (x: (nat, Option.T<Shared.ViewReport<Option.T<Value>, Sig>>)) => x.0 < |cert.reports| && cert.reports[x.0].Some?;
      var pick := SeqFilter(select, all);
      seq(|pick|, (i:nat) requires i < |pick| => assert pick[i] in pick && pick[i].1.Some?; AuthTargetReport(cert.val, cert.view, pick[i].0, pick[i].1.v))
    else
      []
  }

  function AuthNewViewLeaves<Value, Sig>(pay: Proposer.Payload) : seq<(nat, Message, Sig)> {
    if pay.NewViewPayload? then
      var cert := pay.prev;
      var all: seq<(nat, Option.T<Shared.ViewReport<Option.T<Value>, Sig>>)> := seq(|cert.reports|, (i: nat) requires i < |cert.reports| => (i, cert.reports[i]));
      var select := (x: (nat, Option.T<Shared.ViewReport<Option.T<Value>, Sig>>)) => x.0 < |cert.reports| && cert.reports[x.0].Some?;
      var pick := SeqFilter(select, all);
      var leaves := seq(|pick|, (i:nat) requires i < |pick| => assert pick[i] in pick && pick[i].1.Some?; AuthTargetSlot(ReportAsOldSlot(cert.val, cert.view, pick[i].1.v)));
      SeqFlatten(leaves)
    else
      []
  }

  function {:opaque} AuthNewView<Value, Sig>(pay: Proposer.Payload) : seq<(nat, Message, Sig)> {
    AuthNewViewRoot(pay) + AuthNewViewLeaves(pay)
  }

  function Auth<Value, Sig>(msg: Message) : seq<(nat, Message, Sig)> {
    if msg.1.I0? then
      AuthNewView(msg.1.0.pay)
      // AuthNewViewRoot(msg.1.0.pay) + AuthNewViewLeaves(msg.1.0.pay)
    else if msg.1.I1? && msg.1.1.I0? && msg.1.1.0.I1? then
      AuthViewChange(msg.1.1.0.1)
    else
      []
  }

  function Run<Value, Sig>(node: Node, recv: API.Receive<Message, Argument, Sig>) : NodeGlobal {
    if recv.Timeout? && recv.time > node.aux.clock then
      node.aux.(clock := recv.time)
    else
      node.aux
  }

  function NewNode(params: NodeParameters) : Node {
    APIMap.DefaultMap(m := map[], aux := NodeGlobal(params := params, clock := 0))
  }

  function Instantiated<Value(==), Sig(==)>(params: seq<Option.T<NodeParameters>>) : seq<Option.T<Node>> -> bool {
    (nodes: seq<Option.T<Node>>) => nodes == API.Instantiate(NewNode, params)
  }

  datatype GlobalParameters = GlobalParameters(honest: seq<bool>, leader0: nat, duration0: nat)

  function SampleGlobal(gparams: GlobalParameters) : seq<Option.T<NodeParameters>> {
    seq(|gparams.honest|, (i: nat) requires i < |gparams.honest| =>
      if gparams.honest[i] then
        var nparams := NodeParameters(
          peers := |gparams.honest|,
          leader0 := gparams.leader0,
          duration0 := gparams.duration0,
          id := i);
        Option.Some(nparams)
      else
        Option.None)
  }

  function Sync<Value(==), Sig(==)>(gparams: GlobalParameters) : APIMap.Sync<nat, View.Node<Value, Sig>, NodeGlobal, View.Message, Argument, View.Argument, Sig, Metadata> {
    APIMap.Sync(zero := NewView, choice := Set.ComputeMin, auth := Auth, init := Instantiated(SampleGlobal(gparams)), dispatch := Split, update := Run)
  }

  function Coupling<Value(==), Sig(==)>(gparams: GlobalParameters) : APIMap.Coupling<nat, View.Node<Value, Sig>, NodeGlobal, View.Message, Argument, View.Argument, Sig, Metadata> {
    APIMap.Coupling(local := View.Program(gparams.leader0, gparams.duration0), joint := Sync(gparams))
  }

  function Program<Value(==), Sig(==)>(gparams: GlobalParameters) : API.Program<Node, Message, Argument, Sig> {
    APIMap.Program(Coupling(gparams), NodeInfo)
  }

  predicate CheckGlobal(gparams: GlobalParameters) {
    && Quorum.Supermajority(|gparams.honest|, Partition.Count(gparams.honest))
    && gparams.duration0 > 0
    && gparams.leader0 < |gparams.honest|
  }

  function ExtractGlobal(vparams: seq<Option.T<NodeParameters>>) : GlobalParameters {
    var honest := Shared.MapSome(vparams);
    var picked := Seq.Find(honest);
    Seq.FindFirstTrueAt(honest, picked);
    Partition.Count1(honest);

    if Partition.Count(honest) > 0 then
      var i: nat :| i < |honest| && honest[i];
      Seq.FindFirstTrueAt(honest, i);
      var nparams := vparams[picked].v;
      GlobalParameters(
        honest := Shared.MapSome(vparams),
        leader0 := nparams.leader0,
        duration0 := nparams.duration0)
    else
      GlobalParameters(
        honest := Shared.MapSome(vparams),
        leader0 := 0,
        duration0 := 0)
  }

  predicate CheckAll(vparams: seq<Option.T<NodeParameters>>) {
    && CheckGlobal(ExtractGlobal(vparams))
    && (vparams == SampleGlobal(ExtractGlobal(vparams)))
  }

  lemma InitInstantiate<Value, Sig>(vparams: seq<Option.T<NodeParameters>>)
    requires CheckAll(vparams)
    ensures Program<Value, Sig>(gparams := ExtractGlobal(vparams)).init(API.Instantiate(NewNode, vparams))
  {
    reveal API.Instantiate();
    reveal APIMap.InitAll();
    reveal APIMap.InitAllFor();
  }

  function NewParameters(honest: seq<bool>, leader0: nat, duration0: nat) : GlobalParameters {
    GlobalParameters(honest := honest, leader0 := leader0, duration0 := duration0)
  }

  // function New<Value, Sig>(peers: nat, leader0: nat, duration0: nat, id: nat) : Node<Value, Sig> {
  //   APIMap.DefaultMap(m := map[], aux := NodeGlobal(NodeParameters(peers := peers, id := id, leader0 := leader0, duration0 := duration0), clock := 0))
  // }

  // function SampleNode<Value(==), Sig>(peers: nat, leader0: nat, duration0: nat, id: nat) : Node {
  //   New(peers := peers, leader0 := leader0, duration0 := duration0, id := id)
  // }

  // datatype Parameters = Parameters(honest: seq<bool>, leader0: nat, duration0: nat)

  // function Sample<Value(==), Sig>(params: Parameters) : (sample: seq<Option.T<Node>>) {
  //   seq(|params.honest|, (i: nat) requires i < |params.honest| => if params.honest[i] then Option.Some(SampleNode(|params.honest|, params.leader0, params.duration0, i)) else Option.None)
  // }
  
  // predicate Check(params: Parameters) {
  //   && params.duration0 > 0
  //   && params.leader0 < |params.honest|
  //   && Quorum.Supermajority(|params.honest|, Partition.Count(params.honest))
  // }
}

module ByzantineIncastImplementation {
  import Option
  import API
  import Codec
  import Shared = SharedCode

  import Partition
  import Quorum

  datatype NodeParameters = NodeParameters(peers: nat, target: nat, id: nat)
  datatype Node<Value, Sig> = Node(id: nat, target: nat, payload: Option.T<Value>, votes: seq<Option.T<Shared.Vote>>)

  function NewNode<Value, Sig>(params: NodeParameters) : Node {
    Node(
      id := params.id,
      target := params.target,
      payload := Option.None,
      votes := seq(params.peers, (i: nat) requires i < params.peers => Option.None))
  }

  datatype Message<Value> = Message(val: Value)
  datatype Argument<Value> = Argument(val: Value)

  type PhysicalMessage<Value> = Value

  function PhysicalCodec<Value, Sig>(auxcodec: Shared.AuxCodec) : Codec.Codec<PhysicalMessage> {
    auxcodec.val
  }

  function EncodeMessage<Value>(msg: Message) : PhysicalMessage {
    msg.val
  }

  function DecodeMessage<Value>(val: PhysicalMessage) : Message {
    Message(val)
  }
  
  function MessageCodec<Value, Sig>(auxcodec: Shared.AuxCodec) : Codec.Codec<Message> {
    Codec.Compose(PhysicalCodec(auxcodec), EncodeMessage, DecodeMessage)
  }

  lemma MessageCodecLossless<Value(!new), Sig(!new)>(auxcodec: Shared.AuxCodec)
    requires Shared.Lossless(auxcodec)
    ensures Codec.Lossless(MessageCodec(auxcodec))
  {
    reveal Codec.LogicalEncoding();
    Codec.CompositionLossless(PhysicalCodec(auxcodec), EncodeMessage, DecodeMessage);
  }

  predicate NodeConfigAt(nodes: seq<Option.T<Node>>, target: nat, i:nat)
    requires i < |nodes|
    requires nodes[i].Some?
  {
    var node := nodes[i];
    && |node.v.votes| == |nodes|
    && node.v.payload.None?
    && node.v.target == target
    && node.v.id == i
    && forall i: nat | i < |node.v.votes| :: node.v.votes[i].None?
  }

  predicate NodeConfig(nodes: seq<Option.T<Node>>, target: nat) {
    forall i:nat | i < |nodes| && nodes[i].Some? :: NodeConfigAt(nodes, target, i)
  }

  function Init(target: nat) : seq<Option.T<Node>> -> bool {
    (nodes: seq<Option.T<Node>>) =>
      var honest := Shared.MapSome(nodes);
      && NodeConfig(nodes, target)
      && Quorum.Supermajority(|honest|, Partition.Count(honest))
  }

  function Auth() : API.Auth {
    API.EmptyAuth
  }

  datatype Metadata<Value, Sig> =
    | Send
    | Receive(val: Value, proof: Option.T<Shared.Proof<Sig>>)

  function NodeInfo<Value(==), Sig>(node: Node, recv: API.Receive<Message, Argument, Sig>) : Option.T<Metadata<Value, Sig>> {
    if recv.Call? && node.payload.None? then
      Option.Some(Send)
    else if recv.Message? && node.id == node.target && recv.src < |node.votes| && node.votes[recv.src].None? then
      var proof := Shared.MakeProof(node.votes, recv.msg.val);
      if Shared.CheckMinorProof(proof) then
        Option.Some(Receive(recv.msg.val, Option.Some(proof)))
      else
        Option.Some(Receive(recv.msg.val, Option.None))
    else
        Option.None
  }

  function Run<Value(==), Sig>(node: Node, recv: API.Receive<Message, Argument, Sig>) : (Node, seq<API.Transmit<Message>>) {
    var meta := NodeInfo(node, recv);
    if meta.Some? && meta.v.Send? then
      var tx := API.Transmit(node.target, Message(recv.arg.val));
      (node.(payload := Option.Some(recv.arg.val)), [tx])
    else if meta.Some? && meta.v.Receive? then
      var votes := node.votes[recv.src := Option.Some(Shared.Vote(recv.msg.val, recv.sig))];
      (node.(votes := votes), [])
    else
      assert meta.None?;
      (node, [])
  }

  function Program<Value(==), Sig>(target: nat) : API.Program<Node, Message<Value>, Argument<Value>, Sig> {
    API.Program(API.EmptyAuth, Init(target), Run)
  }
}

module ByzantineBroadcastRequestImplementation {
  import Copair
  import Option

  import API
  import API2
  import Codec
  import Codecs
  import Shared = SharedCode

  import Requester = ProposalImplementation
  import Broadcast = ByzantineBroadcastImplementation

  datatype NodeParameters = NodeParameters(bcast: Broadcast.NodeParameters, client: nat)
  type Node<Value, Sig> = (Requester.Node, Broadcast.Node)
  type Message<Value, Sig> = Copair.T<Requester.Message, Broadcast.Message>
  datatype Argument<Value> = Argument(val: Value)
  type Metadata<Value> = Value

  function MessageCodec<Value, Sig>(auxcodec: Shared.AuxCodec) : Codec.Codec<Message> {
    Codecs.Copair(Requester.MessageCodec(auxcodec), Broadcast.MessageCodec(auxcodec))
  }

  lemma MessageCodecLossless<Value(!new), Sig(!new)>(auxcodec: Shared.AuxCodec)
    requires Shared.Lossless(auxcodec)
    ensures Codec.Lossless(MessageCodec(auxcodec))
  {
    Requester.MessageCodecLossless(auxcodec);
    Broadcast.MessageCodecLossless(auxcodec);
    Codecs.CopairLossless(Requester.MessageCodec(auxcodec), Broadcast.MessageCodec(auxcodec));
  }

  function NodeInfo<Value(==), Sig>(node: Node, recv: API.Receive<Message, Argument, Sig>) : Option.T<Metadata<Value>> {
    if recv.Message? && recv.msg.I1? then
      var priv := Broadcast.NodeInfo(node.1, API.Message(recv.src, recv.msg.1, recv.sig));
      if priv.Some? && priv.v.Commit? && priv.v.val.Some? then
        Option.Some(priv.v.val.v)
      else
        Option.None
    else
      Option.None
  }

  function Split<Value, Sig>(recv: API.Receive<Message, Argument, Sig>, priv: Option.T<Metadata<Value>>) : (Option.T<Requester.Argument>, Option.T<Broadcast.Argument>) {
    if recv.Timeout? then
      (Option.None, Option.None)
    else if recv.Call? then
      (Option.Some(Requester.Argument(pay := Requester.ClientPayload(recv.arg.val))), Option.None)
    else if recv.Message? && recv.msg.I0? && recv.msg.0.pay.ClientPayload? then
      (Option.None, Option.Some(Broadcast.Argument(val := recv.msg.0.pay.val)))
    else
      (Option.None, Option.None)
  }

  function Sync<Value(==), Sig>() : API2.Sync<Requester.Node, Broadcast.Node, Requester.Message, Broadcast.Message, Argument<Value>, Requester.Argument, Broadcast.Argument, Sig, Metadata<Value>> {
    API2.Sync(auth := API.EmptyAuth, init := API.EmptyInit, dispatch := Split)
  }

  datatype GlobalParameters = GlobalParameters(client: nat, broadcast: Broadcast.GlobalParameters)

  function Coupling<Value(==), Sig(==)>(gparams: GlobalParameters) : API2.Coupling<Requester.Node, Broadcast.Node<Value, Sig>, Requester.Message<Value, Sig>, Broadcast.Message<Value, Sig>, Argument<Value>, Requester.Argument<Value, Sig>, Broadcast.Argument<Value, Sig>, Sig, Metadata<Value>> {
    API2.Coupling(
      0 := Requester.Program<Value, Sig>(leader0 := gparams.client),
      1 := Broadcast.Program<Value, Sig>(gparams := gparams.broadcast),
      joint := Sync<Value, Sig>())
  }

  function Program<Value(==), Sig(==)>(gparams: GlobalParameters) : API.Program<Node, Message, Argument, Sig> {
    API2.Program(Coupling(gparams := gparams), NodeInfo)
  }

  function NewNode(params: NodeParameters) : Node {
    var requester := Requester.New(peers := params.bcast.peers, leader0 := params.client, id := params.bcast.id, view := 0);
    var broadcast := Broadcast.NewNode(params.bcast);
    (requester, broadcast)
  }

  function SampleGlobal(gparams: GlobalParameters) : seq<Option.T<NodeParameters>> {
    var bparams := Broadcast.SampleGlobal(gparams.broadcast);
    seq(|bparams|, (i: nat) requires i < |bparams| =>
      if bparams[i].Some? then
        var nparams := NodeParameters(
          bcast := bparams[i].v,
          client := gparams.client);
        Option.Some(nparams)
      else
        Option.None)
  }

  function NewParameters(honest: seq<bool>, client: nat, leader0: nat, duration0: nat) : GlobalParameters {
    var bcast := Broadcast.NewParameters(honest, leader0, duration0);
    GlobalParameters(client := client, broadcast := bcast)
  }

  // function New<Value, Sig>(peers: nat, client: nat, leader0: nat, duration0: nat, id: nat) : Node {
  //   var requester := Requester.New(peers := peers, leader0 := client, id := id, view := 0);
  //   var broadcast := Broadcast.New(peers := peers, leader0 := leader0, duration0 := duration0, id := id);
  //   (requester, broadcast)
  // }
}

module ByzantineBroadcastProtocolImplementation {
  import Copair
  import Option
  import Partition
  import Quorum

  import API
  import API2
  import APIMap
  import Codec
  import Codecs
  import Shared = SharedCode

  import ProposalImplementation
  import Broadcast = ByzantineBroadcastImplementation
  import Requester = ByzantineBroadcastRequestImplementation
  import Responder = ByzantineIncastImplementation

  // datatype NodeParameters = NodeParameters(bcast: Broadcast.NodeParameters, client: nat)
  type NodeParameters = Requester.NodeParameters
  type Node<Value, Sig> = (Requester.Node<Value, Sig>, Responder.Node<Value, Sig>)
  type Message<Value, Sig> = Copair.T<Requester.Message, Responder.Message>
  datatype Argument<Value> = Argument(val: Value)

  datatype Metadata<Value, Sig> =
    | Ordered(val: Value)
    | Response(val: Value, proof: Shared.Proof<Sig>, dummy: bool)

  function MessageCodec<Value, Sig>(auxcodec: Shared.AuxCodec) : Codec.Codec<Message> {
    Codecs.Copair(Requester.MessageCodec(auxcodec), Responder.MessageCodec(auxcodec))
  }

  lemma MessageCodecLossless<Value(!new), Sig(!new)>(auxcodec: Shared.AuxCodec)
    requires Shared.Lossless(auxcodec)
    ensures Codec.Lossless(MessageCodec(auxcodec))
  {
    Requester.MessageCodecLossless(auxcodec);
    Responder.MessageCodecLossless(auxcodec);
    Codecs.CopairLossless(Requester.MessageCodec(auxcodec), Responder.MessageCodec(auxcodec));
  }

  function NodeInfo<Value(==), Sig>(callback: Value -> bool) : (Node, API.Receive<Message, Argument, Sig>) -> Option.T<Metadata<Value, Sig>> {
    (node: Node, recv: API.Receive<Message, Argument, Sig>) => NodeInfoHelper(callback, node, recv)
  }

  function NodeInfoHelper<Value(==), Sig>(callback: Value -> bool, node: Node, recv: API.Receive<Message, Argument, Sig>) : Option.T<Metadata<Value, Sig>> {
    if recv.Message? && recv.msg.I0? then
      var priv := Requester.NodeInfo(node.0, API.Message(recv.src, recv.msg.0, recv.sig));
      if priv.Some? then
        Option.Some(Ordered(priv.v))
      else
        Option.None
    else if recv.Message? && recv.msg.I1? then
      var priv := Responder.NodeInfo(node.1, API.Message(recv.src, recv.msg.1, recv.sig));
      if priv.Some? && priv.v.Receive? && priv.v.proof.Some? then
        // Option.Some(Response(priv.v.val, priv.v.proof.v, callback(priv.v.val)))
        Option.Some(Response(priv.v.val, priv.v.proof.v, callback(priv.v.val)))
      else
        Option.None
    else
      Option.None
  }

  function Split<Value, Sig>(recv: API.Receive<Message, Argument, Sig>, priv: Option.T<Metadata<Value, Sig>>) : (Option.T<Requester.Argument>, Option.T<Responder.Argument>) {
    if recv.Timeout? then
      (Option.None, Option.None)
    else if recv.Call? then
      (Option.Some(Requester.Argument(recv.arg.val)), Option.None)
    else if recv.Message? && recv.msg.I0? then
      if priv.Some? && priv.v.Ordered? then
        (Option.None, Option.Some(Responder.Argument(priv.v.val)))
      else
        (Option.None, Option.None)
    else
      (Option.None, Option.None)
  }

  function Sync<Value(==), Sig>() : API2.Sync<Requester.Node, Responder.Node, Requester.Message, Responder.Message, Argument<Value>, Requester.Argument, Responder.Argument, Sig, Metadata<Value, Sig>> {
    API2.Sync(auth := API.EmptyAuth, init := API.EmptyInit, dispatch := Split)
  }

  type GlobalParameters = Requester.GlobalParameters

  function Coupling<Value(==), Sig(==)>(gparams: GlobalParameters) : API2.Coupling<Requester.Node, Responder.Node<Value, Sig>, Requester.Message<Value, Sig>, Responder.Message<Value>, Argument<Value>, Requester.Argument<Value>, Responder.Argument<Value>, Sig, Metadata<Value, Sig>> {
    API2.Coupling(
      0 := Requester.Program<Value, Sig>(gparams := gparams),
      1 := Responder.Program<Value, Sig>(target := gparams.client),
      joint := Sync<Value, Sig>())
  }

  function Program<Value(==), Sig(==)>(callback: Value -> bool, gparams: GlobalParameters) : API.Program<Node, Message, Argument, Sig> {
    API2.Program(Coupling(gparams := gparams), NodeInfo(callback))
  }

  function NewNode(params: NodeParameters) : Node {
    var rparams := Responder.NodeParameters(peers := params.bcast.peers, target := params.client, id := params.bcast.id);
    (Requester.NewNode(params), Responder.NewNode(rparams))
  }

  function SampleGlobal(gparams: GlobalParameters) : seq<Option.T<NodeParameters>> {
    Requester.SampleGlobal(gparams)
  }

  function NewParameters(honest: seq<bool>, client: nat, leader0: nat, duration0: nat) : GlobalParameters {
    Requester.NewParameters(honest := honest, client := client, leader0 := leader0, duration0 := duration0)
  }

  // function New<Value, Sig>(peers: nat, client: nat, leader0: nat, duration0: nat, id: nat) : Node {
  //   var requester := Requester.New(peers, client, leader0, duration0, id);
  //   var responder := Responder.New(peers, client, id);
  //   (requester, responder)
  // }

  // datatype Parameters<!Value> = Parameters(callback: Value -> bool, honest: seq<bool>, client: nat, leader0: nat, duration0: nat)

  // function SampleNode<Value(==), Sig>(peers: nat, client: nat, leader0: nat, duration0: nat, id: nat) : Node {
  //   New(peers := peers, client := client, leader0 := leader0, duration0 := duration0, id := id)
  // }

  // function Sample<Value(==), Sig>(params: Parameters) : (sample: seq<Option.T<Node>>) {
  //   seq(|params.honest|, (i: nat) requires i < |params.honest| => if params.honest[i] then Option.Some(SampleNode(|params.honest|, params.client, params.leader0, params.duration0, i)) else Option.None)
  // }

  // predicate Check(params: Parameters) {
  //   && params.duration0 > 0
  //   && params.leader0 < |params.honest|
  //   && params.client < |params.honest|
  //   && Quorum.Supermajority(|params.honest|, Partition.Count(params.honest))
  // }



  // TODO replace with CheckAll
  // lemma SampleInit<Value, Sig>(params: Parameters)
  //   requires Check(params)
  //   ensures Program<Value, Sig>(params.callback, params.client, params.leader0, params.duration0).init(Sample(params))
  // {
  //   var nodes := Sample<Value, Sig>(params);
  //   reveal Broadcast.AllEmpty();
  //   reveal APIMap.InitAll();
  //   reveal APIMap.InitAllFor();

  //   reveal API2.SplitNodes0();
  //   reveal API2.SplitNodes1();

  //   assert params.honest == Shared.MapSome(nodes);
  //   assert Shared.MapSome(nodes) == Shared.MapSome(API2.SplitNodes0(nodes));
  //   assert Shared.MapSome(nodes) == Shared.MapSome(API2.SplitNodes1(nodes));
  //   var nodes0 := API2.SplitNodes0(nodes);
  //   assert Shared.MapSome(nodes) == Shared.MapSome(API2.SplitNodes0(nodes0));
  //   assert Shared.MapSome(nodes) == Shared.MapSome(API2.SplitNodes1(nodes0));

  //   reveal ProposalImplementation.NodeConfig();
  //   reveal ProposalImplementation.NodeConfigAt();
  // }
}
