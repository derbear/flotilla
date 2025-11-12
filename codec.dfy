include "std.dfy"

module Codec {
  type byte = bv8

  type Encoder<!T> = T -> seq<byte>
  // type Decoder<T> = (seq<byte>, nat) -> (T, nat)
  type Decoder<T> = (seq<byte>) -> (T, seq<byte>)

  datatype Codec<!T> = Codec(enc: Encoder, dec: Decoder)

  // note: also requires that decoder exactly consumes encoder output
  predicate LosslessFor<T(==)>(codec: Codec, x: T, suffix: seq<byte>) {
    var stream := codec.enc(x);
    codec.dec(stream + suffix) == (x, suffix)
  }

  ghost predicate {:opaque} Lossless<T(!new)>(codec: Codec) {
    forall x: T, suffix: seq<byte> :: LosslessFor(codec, x, suffix)
  }

  predicate LogicalEncodingFor<T(==), U>(enc: T -> U, dec: U -> T, x: T) {
    dec(enc(x)) == x
  }

  ghost predicate {:opaque} LogicalEncoding<T(!new), U(!new)>(enc: T -> U, dec: U -> T) {
    forall x: T :: LogicalEncodingFor(enc, dec, x)
  }

  function Compose<Source, Target>(codec: Codec<Target>, enc: Source -> Target, dec: Target -> Source) : Codec<Source> {
    var enc := (x: Source) => codec.enc(enc(x));
    var dec := (stream: seq<byte>) => var (val, stream') := codec.dec(stream); (dec(val), stream');
    Codec(enc, dec)
  }

  lemma CompositionLossless<Source(!new), Target(!new)>(codec: Codec<Target>, enc: Source -> Target, dec: Target -> Source)
    requires Lossless(codec)
    requires LogicalEncoding(enc, dec)
    ensures Lossless(Compose(codec, enc, dec))
  {
    forall x: Source, suffix: seq<byte>
      ensures LosslessFor(Compose(codec, enc, dec), x, suffix)
    {
      var y := enc(x);
      assert LosslessFor(codec, y, suffix) by {
        reveal Lossless();
      }
      assert codec.dec(codec.enc(y) + suffix) == (y, suffix);

      assert LogicalEncodingFor(enc, dec, x) by {
        reveal LogicalEncoding();
      }
    }
    reveal Lossless();
  }

  predicate Canonical<T>(codec: Codec<T>, msgdata: seq<byte>) {
    codec.enc(codec.dec(msgdata).0) == msgdata
  }
}

module Codecs {
  import OptionM = Option
  import CopairM = Copair

  import opened Codec

  // little-endian
  function EncodeNat(k: nat) : seq<byte> {
    var first: byte := (k % 128) as byte;
    var rest := if k < 128 then [] else EncodeNat(k / 128);
    if rest == [] then
      [first]
    else
      [128 | first] + rest
  }

  // little-endian
  function DecodeNat(data: seq<byte>) : (nat, seq<byte>) {
    if data == [] then
      (0, [])
    else
      var first := (data[0] as int);
      if first < 128 then
        (first, data[1..])
      else
        var (rest, data') := DecodeNat(data[1..]);
        (rest * 128 + (first - 128), data')
  }

  const NatEncoder := EncodeNat
  const NatDecoder := DecodeNat
  const Nat := Codec(EncodeNat, DecodeNat)

  lemma LSBInvariance(k: nat)
    ensures (((k % 128) as byte) as int) == (k % 128)
  {
  }

  lemma NatLosslessForHelper(k: nat, x: byte)
    requires x >= 128
    requires x == ((k % 128) as byte | 128)
    ensures k == (k / 128) * 128 + (x as int - 128)
  {
    assert (((k % 128) as byte) as int) == (k % 128) by {
      LSBInvariance(k);
    }        
  }

  lemma NatLosslessFor(k: nat, suffix: seq<byte>)
    ensures LosslessFor(Nat, k, suffix)
    decreases k
  {
    var stream := EncodeNat(k);
    assert (stream + suffix)[1..] == stream[1..] + suffix;
    var first: byte := (k % 128) as byte;
    if k < 128 {
      assert stream == [first];
      assert (first as int) < 128;
      assert DecodeNat(stream + suffix) == (k, suffix);
      assert LosslessFor(Nat, k, suffix);
    } else {
      assert stream[0] >= 128;
      var stream0 := stream[0] as int;
      var rest := k / 128;
      assert k == (rest * 128 + (stream0 - 128)) by {
        NatLosslessForHelper(k, stream[0]);
      }

      assert LosslessFor(Nat, k / 128, suffix) by {
        NatLosslessFor(k / 128, suffix);
      }
      assert DecodeNat(stream[1..] + suffix) == (k / 128, suffix);

      assert DecodeNat(stream + suffix).0 == (DecodeNat(stream[1..] + suffix).0 * 128 + (stream0 - 128));

      assert DecodeNat(stream[1..] + suffix).0 == rest;
      assert DecodeNat(stream + suffix).0 == (rest * 128 + (stream0 - 128));

      assert DecodeNat(stream + suffix).0 == k;
      assert DecodeNat(stream + suffix).1 == suffix;

      assert DecodeNat(stream + suffix) == (k, suffix);
      assert LosslessFor(Nat, k, suffix);
    }
  }

  lemma NatLossless()
    ensures Lossless(Nat)
  {
    forall k: nat, suffix: seq<byte>
      ensures LosslessFor(Nat, k, suffix)
    {
      NatLosslessFor(k, suffix);
    }
    reveal Lossless();
  }

  function EncodeBlob(data: seq<byte>) : seq<byte> {
    NatEncoder(|data|) + data
  }

  function DecodeBlob(data: seq<byte>) : (seq<byte>, seq<byte>) {
    if |data| == 0 then
      ([], [])
    else
      var (size, left) := NatDecoder(data);
      if size > |left| then
        (left, [])
      else
        (left[..size], left[size..])
  }

  const BlobEncoder := EncodeBlob
  const BlobDecoder := DecodeBlob
  const Blob := Codec(EncodeBlob, DecodeBlob)

  lemma BlobLosslessFor(data: seq<byte>, suffix: seq<byte>)
    ensures LosslessFor(Blob, data, suffix)
  {
    var stream := EncodeBlob(data);

    var prefix' := NatEncoder(|data|);
    var suffix' := stream[|prefix'|..];
    assert stream == prefix' + suffix';
    assert suffix' == data;
    assert stream + suffix == (prefix' + suffix') + suffix;
    SeqAssoc(prefix', suffix', suffix);
    assert (prefix' + suffix') + suffix == prefix' + (suffix' + suffix);

    var (size, stream') := NatDecoder(prefix' + (suffix' + suffix));
    NatLossless();
    assert LosslessFor(Nat, |data|, suffix' + suffix) by {
      reveal Lossless();
    }
    assert stream' == suffix' + suffix;
    assert size == |data|;
  }

  lemma BlobLossless()
    ensures Lossless(Blob)
  {
    forall data: seq<byte>, suffix: seq<byte>
      ensures LosslessFor(Blob, data, suffix)
    {
      BlobLosslessFor(data, suffix);
    }
    reveal Lossless();
  }

  function OptionEncoder(enc: Encoder) : Encoder<OptionM.T> {
    (x: OptionM.T) =>
      if x.Some? then
        [1] + enc(x.v)
      else
        [0]
  }

  function OptionDecoder(dec: Decoder) : Decoder<OptionM.T> {
    (stream: seq<byte>) =>
      if stream == [] then
        (OptionM.None, [])
      else if stream[0] == 0 then
        (OptionM.None, stream[1..])
      else
        var (val, stream') := dec(stream[1..]);
        (OptionM.Some(val), stream')
  }

  function Option(codec: Codec) : Codec<OptionM.T> {
    Codec(OptionEncoder(codec.enc), OptionDecoder(codec.dec))
  }

  lemma OptionLossless<T(!new)>(codec: Codec)
    requires Lossless(codec)
    ensures Lossless(Option(codec))
  {
    reveal Lossless();
    forall x: OptionM.T, suffix: seq<byte>
      ensures LosslessFor(Option(codec), x, suffix)
    {
      if x.Some? {
        var stream := Option(codec).enc(x);
        assert (stream + suffix)[1..] == stream[1..] + suffix;
        assert LosslessFor(codec, x.v, suffix);
        assert LosslessFor(Option(codec), x, suffix);
      }
      assert LosslessFor(Option(codec), x, suffix);
    }
  }

  function CopairEncoder<T0, T1>(enc0: Encoder<T0>, enc1: Encoder<T1>) : Encoder<CopairM.T<T0, T1>> {
    (x: CopairM.T<T0, T1>) =>
      if x.I0? then
        [0] + enc0(x.0)
      else
        [1] + enc1(x.1)
  }

  function CopairDecoder<T0, T1>(dec0: Decoder<T0>, dec1: Decoder<T1>) : Decoder<CopairM.T<T0, T1>> {
    (stream: seq<byte>) =>
      if stream == [] then
        var (val, stream') := dec0([]);
        (CopairM.I0(val), stream')
      else if stream[0] == 0 then
        var (val, stream') := dec0(stream[1..]);
        (CopairM.I0(val), stream')
      else
        var (val, stream') := dec1(stream[1..]);
        (CopairM.I1(val), stream')
  }

  function Copair<T0, T1>(codec0: Codec<T0>, codec1: Codec<T1>) : Codec<CopairM.T<T0, T1>> {
    Codec(CopairEncoder(codec0.enc, codec1.enc), CopairDecoder(codec0.dec, codec1.dec))
  }

  lemma CopairLossless<T0(!new), T1(!new)>(codec0: Codec<T0>, codec1: Codec<T1>)
    requires Lossless(codec0)
    requires Lossless(codec1)
    ensures Lossless(Copair(codec0, codec1))
  {
    reveal Lossless();
    forall x: CopairM.T, suffix: seq<byte>
      ensures LosslessFor(Copair(codec0, codec1), x, suffix)
    {
      var stream := Copair(codec0, codec1).enc(x);
      assert (stream + suffix)[1..] == stream[1..] + suffix;
      if x.I0? {
        assert LosslessFor(codec0, x.0, suffix);
      } else {
        assert LosslessFor(codec1, x.1, suffix);
      }
    }
  }

  function SeqEncoderBody(enc: Encoder, x: seq) : seq<byte> {
    if |x| == 0 then
      []
    else
      enc(x[0]) + SeqEncoderBody(enc, x[1..])
  }

  function SeqEncoder(enc: Encoder) : Encoder<seq> {
    (x: seq) => NatEncoder(|x|) + SeqEncoderBody(enc, x)
  }

  function SeqDecoderBody(dec: Decoder, stream: seq<byte>, size: nat) : (seq, seq<byte>)
    decreases size
  {
    // if stream == [] then
    //   ([], stream)
    if size == 0 then
      ([], stream)
    else
      var (first, stream') := dec(stream);
      var (rest, stream'') := SeqDecoderBody(dec, stream', size - 1);
      ([first] + rest, stream'')
  }

  function SeqDecoder(dec: Decoder): Decoder<seq> {
    (stream: seq<byte>) =>
      var (size, stream') := NatDecoder(stream);
      SeqDecoderBody(dec, stream', size)
  }

  function Seq(codec: Codec) : Codec<seq> {
    Codec(SeqEncoder(codec.enc), SeqDecoder(codec.dec))
  }

  lemma SeqAssoc(x: seq, y: seq, z: seq)
    ensures (x + y) + z == x + (y + z)
  {
  }

  lemma SeqLosslessHelper<T(!new)>(codec: Codec, x: seq<T>, suffix: seq<byte>)
    requires Lossless(codec)
    ensures SeqDecoderBody(codec.dec, SeqEncoderBody(codec.enc, x) + suffix, |x|) == (x, suffix)
  {
    if x == [] {
      assert SeqEncoderBody(codec.enc, x) == [];
      assert [] + suffix == suffix;
      assert SeqDecoderBody(codec.dec, suffix, |x|) == (x, suffix);
    } else {
      var stream := codec.enc(x[0]);
      var rest := SeqEncoderBody(codec.enc, x[1..]);
      assert SeqEncoderBody(codec.enc, x) == stream + rest;
      
      assert LosslessFor(codec, x[0], rest + suffix) by {
        reveal Lossless();
      }
      var (first, stream') := codec.dec((stream + rest) + suffix);
      SeqAssoc(stream, rest, suffix);
      assert codec.dec((stream + rest) + suffix) == codec.dec(stream + (rest + suffix));
      assert stream' == rest + suffix;
      assert first == x[0];

      SeqLosslessHelper(codec, x[1..], suffix);
      assert SeqDecoderBody(codec.dec, rest + suffix, |x[1..]|) == (x[1..], suffix);
      assert |x[1..]| == |x|-1;
      assert SeqDecoderBody(codec.dec, rest + suffix, |x[1..]|) == SeqDecoderBody(codec.dec, rest + suffix, |x|-1);
      assert x == [x[0]] + x[1..];

      var (rem, stream'') := SeqDecoderBody(codec.dec, stream', |x|-1);
      assert stream'' == suffix;
      assert rem == x[1..];

      // assert (stream + rest) + suffix != [];
      assert SeqDecoderBody(codec.dec, (stream + rest) + suffix, |x|) == ([first] + rem, stream'');

      assert SeqDecoderBody(codec.dec, SeqEncoderBody(codec.enc, x) + suffix, |x|).0 == x;
      assert SeqDecoderBody(codec.dec, SeqEncoderBody(codec.enc, x) + suffix, |x|).1 == suffix;

      // assert SeqDecoderBody(codec.dec, SeqEncoderBody(codec.enc, x) + suffix, |x|).1 == 

      assert SeqDecoderBody(codec.dec, SeqEncoderBody(codec.enc, x) + suffix, |x|) == (x, suffix);
    }
  }

  lemma SeqLossless<T(!new)>(codec: Codec)
    requires Lossless(codec)
    ensures Lossless(Seq(codec))
  {
    forall x: seq<T>, suffix: seq<byte>
      ensures LosslessFor(Seq(codec), x, suffix)
    {
      var stream := Seq(codec).enc(x);

      var prefix' := NatEncoder(|x|);
      var suffix' := stream[|prefix'|..];
      assert stream == prefix' + suffix';
      assert suffix' == SeqEncoderBody(codec.enc, x);
      assert stream + suffix == (prefix' + suffix') + suffix;
      SeqAssoc(prefix', suffix', suffix);
      assert (prefix' + suffix') + suffix == prefix' + (suffix' + suffix);

      var (size, stream') := NatDecoder(prefix' + (suffix' + suffix));
      NatLossless();
      assert LosslessFor(Nat, |x|, suffix' + suffix) by {
        reveal Lossless();
      }
      assert stream' == suffix' + suffix;
      assert size == |x|;

      assert Seq(codec).dec(stream + suffix) == SeqDecoder(codec.dec)(stream + suffix);

      assert SeqDecoder(codec.dec)(stream + suffix) == SeqDecoderBody(codec.dec, suffix' + suffix, size);
      SeqLosslessHelper(codec, x, suffix);
      assert SeqDecoderBody(codec.dec, suffix' + suffix, size) == (x, suffix);

      assert SeqDecoder(codec.dec)(stream + suffix) == (x, suffix);

      assert Seq(codec).dec(stream + suffix) == (x, suffix);
    }
    reveal Lossless();
  }
}

  // function NatExp(base: nat, exp: int) : nat {
  //   if exp <= 0 then
  //     1
  //   else
  //     base * NatExp(base, exp - 1)
  // }

  // function DecodeNatExp(msb: nat, exp: int) : nat {
  //   NatExp(128, exp) * msb
  // }

  // // big-endian
  // function DecodeNatHelper(data: seq<byte>, acc: nat) : (nat, seq<byte>) {
  //   if data == [] then
  //     (acc, data)
  //   else
  //     var first := (data[0] as int);
  //     if first < 128 then
  //       (acc + first, data[1..])
  //     else
  //       DecodeNatHelper(data[1..], acc + 128 * (first - 128))
  //       // var (rest, data') := DecodeNat(data[1..]);
  //       // var exp := end - start - 1;
  //       // (DecodeNatExp(first - 128, exp) + rest, end)
  // }

  // lemma DecodeNatHelperInvariance(data: seq<byte>, acc: nat, acc': nat)
  //   ensures DecodeNatHelper(data, acc).1 == DecodeNatHelper(data, acc').1
  // {
  // }

  // lemma DecodeNatHelperCompatibility(data: seq<byte>, acc: nat, delta: nat)
  //   ensures DecodeNatHelper(data, acc).0 + delta == DecodeNatHelper(data, acc + delta).0
  // {
  //   if data != [] {
  //     DecodeNatHelperCompatibility(data[1..], acc, delta);
  //     assert DecodeNatHelper(data, acc).0 + delta == DecodeNatHelper(data, acc + delta).0;
  //   } else {
  //     assert DecodeNatHelper(data, acc).0 + delta == DecodeNatHelper(data, acc + delta).0;
  //   }
  // }

  // function DecodeNat(data: seq<byte>) : (nat, seq<byte>) {
  //   DecodeNatHelper(data, 0)
  // }

  // function DecodeNat(data: seq<byte>, start: nat) : (nat, nat)
  //   decreases |data| - start
  // {
  //   if start >= |data| then
  //     (0, start)
  //   else
  //     var first := (data[start] as int);
  //     if first < 128 then
  //       (first, start + 1)
  //     else
  //       var (rest, end) := DecodeNat(data, start + 1);
  //       var exp := end - start - 1;
  //       (DecodeNatHelper(first - 128, exp) + rest, end)
  // }
