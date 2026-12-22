module
public import CommonwareCryptography.ReedSolomon.Production.DecBegin
public import CommonwareCryptography.ReedSolomon.Production.DecChain
public import CommonwareCryptography.ReedSolomon.Production.DecCore
public import CommonwareCryptography.ReedSolomon.Production.EncHigh

/-! # The high-rate decoder

`HighRateDecoder` with the `Scalar` engine runs the model's schedule `decode_high` on every element
of its shards, with the erasure locator that the schedule needs. With the theorems about the model
it restores every missing original: proves `high_rate_restores_originals` of
`cryptography/src/reed_solomon/formal/claims.rs`. Checked; nothing here is trusted. -/

namespace commonware_cryptography.reed_solomon.production.dec_high
open Aeneas Aeneas.Std LawfulCheck
open commonware_cryptography.reed_solomon.tables commonware_cryptography.reed_solomon.skew
open commonware_cryptography.reed_solomon.walsh commonware_cryptography.reed_solomon.fwht
open commonware_cryptography.reed_solomon.locator_field (logZ)
open commonware_cryptography.reed_solomon.high_decode (Er Kn recv)
@[expose] public section
noncomputable section

abbrev Dec := rate.rate_high.HighRateDecoder Eng

/-! ## A new decoder -/

/-- The number of shards of the work buffer. -/
theorem size_chunk {O c n : Std.Usize} {kk : Nat} (hsz : high_encode.Size O.val c.val n.val kk)
    (hkk : kk ≤ 16) (x : Std.Usize) (hx : x.val = c.val + O.val) : IsChunk x.val n.val kk := by
  obtain ⟨h1, h2, h3⟩ := hsz
  refine ⟨h1, by omega, ?_, hkk⟩
  rcases kk with _ | m
  · exact Or.inl rfl
  · right
    rw [Nat.pow_succ] at h1
    simp only [Nat.add_sub_cancel]
    omega

theorem work_count_ok (O R c n0 n : Std.Usize) (mu kk : Nat) (h : Cfg R O c n0 mu)
    (hsz : high_encode.Size O.val c.val n.val kk) (hkk : kk ≤ 16) :
    rate.rate_high.HighRateDecoder.work_count SInst O R = .ok n := by
  have := h.sum
  obtain ⟨x, e, hx⟩ := add_ok c O (by scalar_tac)
  unfold rate.rate_high.HighRateDecoder.work_count rate.rate_high.HighRateDecoder.supports
  simp only [enc_high.supports_ok O R c n0 mu h, massert_ok True trivial, Std.bind_ok,
    next_pow_ok R c mu h.chunk, e]
  exact next_pow_ok x n kk (size_chunk hsz hkk x hx)

theorem place {O R B c n0 n w : Std.Usize} {mu kk : Nat} (h : Cfg R O c n0 mu)
    (hsz : high_encode.Size O.val c.val n.val kk) (hkk : kk ≤ 16) (hf : Fits n.val B.val w.val) :
    Place O R B c 0#usize n w := by
  have h1 := h.chunk.2.1
  have h2 := hsz.2.1
  have h0 : (0#usize : Std.Usize).val = 0 := rfl
  exact ⟨hf, h2, by omega, Or.inr (by omega), by
    rw [hsz.1]; exact Nat.pow_le_pow_right (by decide) hkk⟩

theorem new_ok (e : Eng) (O R B c n0 n w : Std.Usize) (mu kk : Nat) (os rs : Nat → List Std.U8)
    (gO gR : Nat → Bool) (h : Cfg R O c n0 mu) (hsz : high_encode.Size O.val c.val n.val kk)
    (hkk : kk ≤ 16) (hf : Fits n.val B.val w.val) :
    ∃ x : DWork, rate.rate_high.HighRateDecoder.new SInst O R B e none =
        .ok (core.result.Result.Ok { engine := e, work := x }) ∧ DOk x O R B c 0#usize n w ∧
      Added x B.val c.val (0#usize : Std.Usize).val os rs gO gR 0 0 := by
  obtain ⟨x0, x, e0, e1, h1, h2⟩ := dec_reset_ok O R B c 0#usize n w os rs gO gR
    (place h hsz hkk hf)
  refine ⟨x, ?_, h1, h2⟩
  have hB : ¬ B = 0#usize := by
    have := hf.pos
    scalar_tac
  have hn : 0 < n.val := by rw [hsz.1]; exact Nat.two_pow_pos kk
  unfold rate.rate_high.HighRateDecoder.new core.option.Option.unwrap_or_default
  simp only [rate.decoder_work.DecoderWork.Insts.CoreDefaultDefault.default, e0, Std.bind_ok]
  unfold rate.rate_high.HighRateDecoder.reset_work rate.rate_high.HighRateDecoder.validate
    rate.rate_high.HighRate.validate
  simp only [enc_high.supports_ok O R c n0 mu h, work_count_ok O R c n0 n mu kk h hsz hkk,
    Std.bind_ok, hB, ite_false, ite_true, lift, and_one_zero B hf.even, bne_self_eq_false,
    Bool.false_eq_true, core.result.Result.Insts.CoreOpsTry.branch,
    validate_work_size_ok n B w hn hf, next_pow_ok R c mu h.chunk, e1, uncurry_apply_pair]

/-! ## Adding the received shards -/

theorem origs_val (s : Slice (alloc.vec.Vec Std.U8)) (i : Nat) :
    (alloc.vec.Vec.deref s.val[i]!).val = origs s i := by
  unfold origs alloc.vec.Vec.deref
  rw [Slice.from_val]

theorem add_loop0_ok (m : Nat) (e : Eng) (d : DWork) (O R B c n w : Std.Usize)
    (os rs : Slice (alloc.vec.Vec Std.U8)) (r : Slice Bool) (gR : Nat → Bool)
    (hp : Place O R B c 0#usize n w) (hO : O.val = os.val.length)
    (hr : O.val ≤ r.val.length) (hB : ∀ j < O.val, (origs os j).length = B.val)
    (i : Std.Usize) (hm : m = O.val - i.val) (hi : i.val ≤ O.val)
    (hd : DOk d O R B c 0#usize n w)
    (ha : Added d B.val c.val (0#usize : Std.Usize).val (origs os) (origs rs)
      (fun x => r.val[x]!) gR i.val 0) :
    ∃ d', formal.environment.codec.add_received_high_loop0 e.mul16 e.skew d os r true i =
        .ok (e.mul16, e.skew, d', true) ∧ DOk d' O R B c 0#usize n w ∧
      Added d' B.val c.val (0#usize : Std.Usize).val (origs os) (origs rs)
        (fun x => r.val[x]!) gR O.val 0 := by
  have hs := os.property
  induction m generalizing i d with
  | zero =>
    have hie : i.val = O.val := by omega
    refine ⟨d, ?_, hd, by rw [← hie]; exact ha⟩
    unfold formal.environment.codec.add_received_high_loop0
    dsimp only
    rw [ite_eq_right (by scalar_tac)]
  | succ m ih =>
    obtain ⟨i1, e3, hi'⟩ := add_ok i 1#usize (by scalar_tac)
    have hi1 : i1.val = i.val + 1 := hi'
    unfold formal.environment.codec.add_received_high_loop0
    dsimp only
    rw [ite_eq_left (by scalar_tac)]
    cases hb : r.val[i.val]! with
    | true =>
      obtain ⟨d1, e1, hd1, ha1⟩ := dec_add_original_ok d O R B c 0#usize n w (origs os) (origs rs)
        (fun x => r.val[x]!) gR hp hd i 0 (by omega) (Nat.zero_le _) ha hb
        (alloc.vec.Vec.deref os.val[i.val]!) (origs_val _ _)
        (by rw [origs_val]; exact hB _ (by omega))
      obtain ⟨d2, e2, hd2, ha2⟩ := ih d1 i1 (by omega) (by omega) hd1 (by rw [hi1]; exact ha1)
      refine ⟨d2, ?_, hd2, ha2⟩
      refine bind_eq (slice_bool_index_ok r i (by omega)) ?_
      rw [hb]
      refine bind_eq (x := ({ engine := e, work := d1 }, true)) ?_ ?_
      · rw [ite_eq_left rfl, ite_eq_left rfl]
        refine bind_eq (slice_vec_index_ok os i (by omega)) ?_
        refine bind_eq (x := alloc.vec.Vec.deref os.val[i.val]!) rfl ?_
        refine bind_eq (x := (core.result.Result.Ok (), ({ engine := e, work := d1 } : Dec))) ?_ ?_
        · unfold rate.rate_high.HighRateDecoder.add_original_shard
          exact bind_eq e1 rfl
        · simp only [uncurry_apply_pair, core.result.Result.is_ok, Std.bind_ok]
      · exact bind_eq e3 e2
    | false =>
      obtain ⟨d2, e2, hd2, ha2⟩ := ih d i1 (by omega) (by omega) hd
        (by rw [hi1]; exact ha.skip_original hb)
      refine ⟨d2, ?_, hd2, ha2⟩
      refine bind_eq (slice_bool_index_ok r i (by omega)) ?_
      rw [hb]
      refine bind_eq (x := (({ engine := e, work := d } : Dec), true)) rfl ?_
      exact bind_eq e3 e2

theorem add_loop1_ok (m : Nat) (e : Eng) (d : DWork) (O R B c n w : Std.Usize)
    (os rs : Slice (alloc.vec.Vec Std.U8)) (r : Slice Bool) (gO : Nat → Bool)
    (hp : Place O R B c 0#usize n w) (hO : O.val = os.val.length) (hR : R.val = rs.val.length)
    (hr : O.val + R.val ≤ r.val.length) (hB : ∀ j < R.val, (origs rs j).length = B.val)
    (i : Std.Usize) (hm : m = R.val - i.val) (hi : i.val ≤ R.val)
    (hd : DOk d O R B c 0#usize n w)
    (ha : Added d B.val c.val (0#usize : Std.Usize).val (origs os) (origs rs)
      gO (fun x => r.val[O.val + x]!) O.val i.val) :
    ∃ d', formal.environment.codec.add_received_high_loop1 e.mul16 e.skew d os rs r true i =
        .ok (e.mul16, e.skew, d', true) ∧ DOk d' O R B c 0#usize n w ∧
      Added d' B.val c.val (0#usize : Std.Usize).val (origs os) (origs rs)
        gO (fun x => r.val[O.val + x]!) O.val R.val := by
  have hs := rs.property
  have hrp := r.property
  induction m generalizing i d with
  | zero =>
    have hie : i.val = R.val := by omega
    refine ⟨d, ?_, hd, by rw [← hie]; exact ha⟩
    unfold formal.environment.codec.add_received_high_loop1
    dsimp only
    rw [ite_eq_right (by scalar_tac)]
  | succ m ih =>
    obtain ⟨i1, e3, hi'⟩ := add_ok i 1#usize (by scalar_tac)
    have hi1 : i1.val = i.val + 1 := hi'
    have hol : (Slice.len os).val = O.val := by rw [Slice.len_val]; exact hO.symm
    obtain ⟨q, e4, hq'⟩ := add_ok (Slice.len os) i (by omega)
    have hq : q.val = O.val + i.val := by omega
    unfold formal.environment.codec.add_received_high_loop1
    dsimp only
    rw [ite_eq_left (by scalar_tac)]
    cases hb : r.val[q.val]! with
    | true =>
      obtain ⟨d1, e1, hd1, ha1⟩ := dec_add_recovery_ok d O R B c 0#usize n w (origs os) (origs rs)
        gO (fun x => r.val[O.val + x]!) hp hd O.val i (Nat.le_refl _) (by omega) ha
        (by rw [← hq]; exact hb)
        (alloc.vec.Vec.deref rs.val[i.val]!) (origs_val _ _)
        (by rw [origs_val]; exact hB _ (by omega))
      obtain ⟨d2, e2, hd2, ha2⟩ := ih d1 i1 (by omega) (by omega) hd1 (by rw [hi1]; exact ha1)
      refine ⟨d2, ?_, hd2, ha2⟩
      refine bind_eq e4 ?_
      refine bind_eq (slice_bool_index_ok r q (by omega)) ?_
      rw [hb]
      refine bind_eq (x := ({ engine := e, work := d1 }, true)) ?_ ?_
      · rw [ite_eq_left rfl, ite_eq_left rfl]
        refine bind_eq (slice_vec_index_ok rs i (by omega)) ?_
        refine bind_eq (x := alloc.vec.Vec.deref rs.val[i.val]!) rfl ?_
        refine bind_eq (x := (core.result.Result.Ok (), ({ engine := e, work := d1 } : Dec))) ?_ ?_
        · unfold rate.rate_high.HighRateDecoder.add_recovery_shard
          exact bind_eq e1 rfl
        · simp only [uncurry_apply_pair, core.result.Result.is_ok, Std.bind_ok]
      · exact bind_eq e3 e2
    | false =>
      obtain ⟨d2, e2, hd2, ha2⟩ := ih d i1 (by omega) (by omega) hd
        (by rw [hi1]; exact ha.skip_recovery (by rw [← hq]; exact hb))
      refine ⟨d2, ?_, hd2, ha2⟩
      refine bind_eq e4 ?_
      refine bind_eq (slice_bool_index_ok r q (by omega)) ?_
      rw [hb]
      refine bind_eq (x := (({ engine := e, work := d } : Dec), true)) rfl ?_
      exact bind_eq e3 e2

/-! ## Decoding -/

/-- The erasure locator that the decoder computes. -/
def Locator (t : ExpLog) (O R mu kk : Nat) (fl : Bits) (er : Slice Std.U16) : Prop :=
  er.val.length = 2 ^ kk ∧ ∀ i < 2 ^ kk, zf er i =
    ∑ j ∈ (Er (flagsOf fl) O R (2 ^ mu)).erase i, logZ t.log (i ^^^ j)

theorem decode_ok (e : Eng) (t : ExpLog) (ht : engine.tables.get_exp_log = .ok t)
    (he : EngineOk e t) (d : DWork) (O R B c n0 n w : Std.Usize) (mu kk : Nat)
    (h : Cfg R O c n0 mu) (hsz : high_encode.Size O.val c.val n.val kk) (hkk : kk ≤ 16)
    (hf : Fits n.val B.val w.val) (hd : DOk d O R B c 0#usize n w) (cr : Bool)
    (hrr : d.recovery_received_count.val ≤ R.val)
    (hs : O.val ≤ d.original_received_count.val + d.recovery_received_count.val)
    (ho : d.original_received_count.val < O.val) :
    ∃ (d2 : DWork) (v : View) (er : Slice Std.U16),
      (∃ back, rate.rate_high.HighRateDecoder.decode SInst { engine := e, work := d } cr =
        .ok (core.result.Result.Ok (some { work := d2 }), back)) ∧
      DOk d2 O R B c 0#usize n w ∧ d2.received = d.received ∧
      (∀ i < O.val, ∀ k < B.val / 2,
        byteElem (shardBytes (sview d2.shards) (c.val + i) B.val) k = laneV v k (c.val + i)) ∧
      Upd (sview d.shards) v ∧ Locator t O.val R.val mu kk d.received er ∧
      ∀ k < lanes (sview d.shards), formal.environment.model.schedule.decode_high WInst RInst
        (work t e.skew (sview d.shards) k) O R er (flagsOf d.received) cr =
          .ok (work t e.skew v k) := by
  have hp := place (R := R) h hsz hkk hf
  have hsum := h.sum
  have hltR := h.ltA
  have hltO := h.ltM
  obtain ⟨hc1, hc2, hc3, hc4⟩ := h.chunk
  obtain ⟨bk, g1, hbk⟩ := begin_some d (by omega) (by rw [hd.original]; omega) hd.wf
    (by rw [hd.original]; exact hs) (by rw [hd.original]; exact ho)
  rw [hd.original, hd.recovery] at g1 hbk
  obtain ⟨en, g2, hen⟩ := add_ok c O (by scalar_tac)
  have hszc := size_chunk hsz hkk en hen
  have g3 := next_pow_ok en n kk hszc
  obtain ⟨z, g4, hz, hzl⟩ := exists_of_spec (alloc.vec.from_elem_spec core.clone.CloneU16 0#u16 n rfl)
  have hzl' : z.slice.val.length = 2 ^ kk := by rw [← hsz.1]; exact hzl
  have hz0 : ∀ j, sget z.slice j = 0 := by
    intro j
    have hz' : z.slice.val = List.replicate n.val 0#u16 := hz
    unfold sget
    rw [hz']
    by_cases hj : j < n.val
    · simp [hj]
    · simp [hj]
  obtain ⟨er, g5, herl, her⟩ := eval_erasures_ok t ht z.slice O R d.received mu kk
    ⟨h.posM, h.posA, rfl, by omega, hc3, by omega⟩ hkk hzl'
    (by rw [← hc1, ← hen]; exact (low.np2_eq _ kk (by rw [← hsz.1]; exact hszc.2.1) hszc.2.2.1).symm)
    hz0
  have hder : alloc.vec.Vec.deref { slice := er } = er := deref_eq _
  have hcn : (sview d.shards).shard_count = n := hd.count
  have h0 : (0#usize : Std.Usize).val = 0 := rfl
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, b1, b3, b8, b9, z2, z4, i5, d6, f7, C⟩ :=
    chain_ok e t he d.received (alloc.vec.Vec.deref { slice := er })
      (high_loop0 e t e.skew he d.received _) (high_loop1 e t e.skew he d.received _)
      (high_loop2 e t e.skew he d.received _) (high_loop3 e t e.skew he d.received _)
      (sview d.shards) R c en { start := c, «end» := en } { start := 0#usize, «end» := R } kk
      hd.wf hkk (by rw [hcn]; exact hsz.1) hc2 (by omega) (by rw [← hsz.1]; exact hszc.2.1)
      (by rw [hder, herl, ← hsz.1]; exact hszc.2.1) (Nat.le_refl _) (by dsimp only; omega)
  have hdom : ∀ k < lanes (sview d.shards), ∀ x : Work,
      (if cr = true then mReveal (work t e.skew v8 k) er (flagsOf d.received) R 0#usize
        else .ok (work t e.skew v8 k)) = .ok x →
      formal.environment.model.schedule.decode_high WInst RInst
        (work t e.skew (sview d.shards) k) O R er (flagsOf d.received) cr = .ok x := by
    intro k hk x hx
    have m7 := C.m7 k hk
    have m8 := C.m8 k hk
    rw [hder] at m7 m8
    unfold formal.environment.model.schedule.decode_high
    refine bind_eq (model_pow_ok R c mu h.chunk) ?_
    refine bind_eq g2 ?_
    refine bind_eq m7 ?_
    exact bind_eq m8 hx
  cases cr with
  | true =>
    obtain ⟨d1, d2, g6, g7, hd2, hrec, hby⟩ := dec_undo_ok d O R B c 0#usize n w hp hd v9 C.u9 true
    refine ⟨d2, v9, er, ?_, hd2, hrec, hby, C.u9, ⟨herl, her⟩, fun k hk => hdom k hk _ ?_⟩
    rotate_left
    · rw [ite_eq_left rfl]
      have := C.m9 k hk
      rw [hder] at this
      exact this
    unfold rate.rate_high.HighRateDecoder.decode rate.rate_high.HighRateDecoder.decode_impl
    refine bind_fst g1 ?_
    refine bind_fst (next_pow_ok R c mu h.chunk) ?_
    refine bind_fst g2 ?_
    refine bind_fst (len_eq _) ?_
    refine bind_fst g3 ?_
    refine bind_fst g4 ?_
    refine bind_fst (x := alloc.vec.Vec.deref_mut z) rfl ?_
    refine bind_fst g5 ?_
    refine bind_fst C.e1 ?_
    refine bind_fst C.e2 ?_
    refine bind_fst C.e3 ?_
    refine bind_fst C.e4 ?_
    refine bind_fst C.e5 ?_
    refine bind_fst C.e6 ?_
    refine bind_fst C.e7 ?_
    refine bind_fst C.e8 ?_
    refine bind_fst C.e9 ?_
    refine bind_fst (x := d1) ?_ ?_
    · simp only [C.h1, C.h2.data, C.h3, C.h4.data, C.h5.data, C.h6.data, C.h7.data, C.h8, C.h9]
      rw [hbk v9 C.u9]
      exact g6
    refine bind_fst g7 ?_
    exact bind_fst (x := ({ work := d2 }, fun dr => dr.work)) rfl ⟨_, rfl⟩
  | false =>
    obtain ⟨d1, d2, g6, g7, hd2, hrec, hby⟩ := dec_undo_ok d O R B c 0#usize n w hp hd v8 C.u8 false
    refine ⟨d2, v8, er, ?_, hd2, hrec, hby, C.u8, ⟨herl, her⟩, fun k hk => hdom k hk _ ?_⟩
    rotate_left
    · rw [ite_eq_right (by decide)]
    unfold rate.rate_high.HighRateDecoder.decode rate.rate_high.HighRateDecoder.decode_impl
    refine bind_fst g1 ?_
    refine bind_fst (next_pow_ok R c mu h.chunk) ?_
    refine bind_fst g2 ?_
    refine bind_fst (len_eq _) ?_
    refine bind_fst g3 ?_
    refine bind_fst g4 ?_
    refine bind_fst (x := alloc.vec.Vec.deref_mut z) rfl ?_
    refine bind_fst g5 ?_
    refine bind_fst C.e1 ?_
    refine bind_fst C.e2 ?_
    refine bind_fst C.e3 ?_
    refine bind_fst C.e4 ?_
    refine bind_fst C.e5 ?_
    refine bind_fst C.e6 ?_
    refine bind_fst C.e7 ?_
    refine bind_fst C.e8 ?_
    refine bind_fst (x := d1) ?_ ?_
    · simp only [C.h1, C.h2.data, C.h3, C.h4.data, C.h5.data, C.h6.data, C.h7.data, C.h8]
      rw [hbk v8 C.u8]
      exact g6
    refine bind_fst g7 ?_
    exact bind_fst (x := ({ work := d2 }, fun dr => dr.work)) rfl ⟨_, rfl⟩

theorem decode_few (e : Eng) (d : DWork) (cr : Bool)
    (hs : d.original_received_count.val + d.recovery_received_count.val < d.original_count.val) :
    ∃ x, ∃ back, rate.rate_high.HighRateDecoder.decode SInst { engine := e, work := d } cr =
      .ok (core.result.Result.Err x, back) := by
  obtain ⟨x, bk, e1⟩ := begin_few d hs
  refine ⟨x, ?_⟩
  unfold rate.rate_high.HighRateDecoder.decode rate.rate_high.HighRateDecoder.decode_impl
  refine bind_fst e1 ?_
  exact bind_fst (x := x) rfl ⟨_, rfl⟩

theorem decode_all (e : Eng) (d : DWork) (cr : Bool) (h65 : d.recovery_received_count.val ≤ 65536)
    (hO : d.original_count.val ≤ 65536)
    (h : d.original_received_count.val = d.original_count.val) :
    ∃ back, rate.rate_high.HighRateDecoder.decode SInst { engine := e, work := d } cr =
      .ok (core.result.Result.Ok none, back) := by
  obtain ⟨bk, e1⟩ := begin_all d h65 hO h
  obtain ⟨d', e2⟩ := dec_reset_received_ok (bk (core.result.Result.Ok none))
  unfold rate.rate_high.HighRateDecoder.decode rate.rate_high.HighRateDecoder.decode_impl
  refine bind_fst e1 ?_
  exact bind_fst e2 ⟨_, rfl⟩

/-! ## The bytes of the restored originals -/

/-- What `decode_high_shards` returns for the shards `g` marks as received. -/
def Outcome (s : Slice (alloc.vec.Vec Std.U8)) (g : Nat → Bool) (O R : Nat) :
    formal.environment.codec.Decoded → Prop
  | .Error => marks g (O + R) < O
  | .Complete => ∀ j < O, g j = true
  | .Restored v => O ≤ marks g (O + R) ∧ v.val.length = O ∧
      ∀ j < O, g j = false → ∃ x, v.val[j]! = some x ∧ x.val = origs s j

/-- The recovery shards `rec` hold the elements that the model's encoder computes. -/
def Encoded (s rec : Slice (alloc.vec.Vec Std.U8)) (O R B n0 : Std.Usize) : Prop :=
  ∀ (t : ExpLog) (sk : SkewT), formal.environment.model.tables.new_exp_log = .ok t →
    formal.environment.model.tables.new_skew t.exp t.log = .ok sk →
    ∀ k < B.val / 2, ∀ el : alloc.vec.Vec Std.U16, el.val.length = n0.val →
      (∀ j < n0.val, el.val[j]! =
        if j < s.val.length then byteElem (origs s j) k else 0#u16) →
      ∃ m, formal.environment.model.schedule.encode_high WInst (mk el t sk) O R = .ok m ∧
        m.elements.data.val.length = n0.val ∧
        ∀ i < R.val, m.elements.data.val[i]! = byteElem (origs rec i) k

theorem decode_high_shards_ok (s rec : Slice (alloc.vec.Vec Std.U8)) (r : Slice Bool) (cr : Bool)
    (O R B c n0 n w : Std.Usize) (mu kk : Nat) (h : Cfg R O c n0 mu)
    (h0 : n0.val < O.val + c.val)
    (hsz : high_encode.Size O.val c.val n.val kk) (hkk : kk ≤ 16) (hf : Fits n.val B.val w.val)
    (hO : O.val = s.val.length) (hR : R.val = rec.val.length)
    (hr : r.val.length = O.val + R.val) (hBs : ∀ j < O.val, (origs s j).length = B.val)
    (hBr : ∀ j < R.val, (origs rec j).length = B.val) (H : Encoded s rec O R B n0) :
    ∃ dec, formal.environment.codec.decode_high_shards s rec B r cr = .ok dec ∧
      Outcome s (fun x => r.val[x]!) O.val R.val dec := by
  obtain ⟨e, t, ht, e1, he⟩ := scalar_new_ok
  have hp := place (R := R) h hsz hkk hf
  have hltR := h.ltA
  have hltO := h.ltM
  obtain ⟨hc1, hc2, hc3, hc4⟩ := h.chunk
  have z0 : (0#usize : Std.Usize).val = 0 := rfl
  obtain ⟨x0, e2, k0, a0⟩ := new_ok e O R B c n0 n w mu kk (origs s) (origs rec)
    (fun x => r.val[x]!) (fun x => r.val[O.val + x]!) h hsz hkk hf
  obtain ⟨x1, e3, k1, a1⟩ := add_loop0_ok _ e x0 O R B c n w s rec r (fun x => r.val[O.val + x]!) hp
    hO (by omega) hBs 0#usize rfl (Nat.zero_le _) k0 a0
  obtain ⟨d, e4, hd, ha⟩ := add_loop1_ok _ e x1 O R B c n w s rec r (fun x => r.val[x]!) hp
    hO hR (by omega) hBr 0#usize rfl (Nat.zero_le _) k1 a1
  have hOl : Slice.len s = O := UScalar.eq_of_val_eq (by rw [hO]; simp)
  have hRl : Slice.len rec = R := UScalar.eq_of_val_eq (by rw [hR]; simp)
  have hadd : formal.environment.codec.add_received_high { engine := e, work := x0 } s rec r =
      .ok (true, { engine := e, work := d }) := by
    unfold formal.environment.codec.add_received_high
    refine bind_eq e3 ?_
    exact bind_eq e4 rfl
  have hma := marks_add (fun x => r.val[x]!) O.val R.val
  have hcO : d.original_received_count.val = marks (fun x => r.val[x]!) O.val := ha.cO
  have hcR : d.recovery_received_count.val = marks (fun x => r.val[O.val + x]!) R.val := ha.cR
  have hmO := marks_le (fun x => r.val[x]!) O.val
  have hmR := marks_le (fun x => r.val[O.val + x]!) R.val
  unfold formal.environment.codec.decode_high_shards
  rw [hOl, hRl]
  by_cases hfew : marks (fun x => r.val[x]!) (O.val + R.val) < O.val
  · obtain ⟨x, bk, e5⟩ := decode_few e d cr (by rw [hd.original]; omega)
    refine ⟨.Error, ?_, hfew⟩
    refine bind_eq e1 ?_
    refine bind_eq e2 ?_
    refine bind_eq hadd ?_
    exact bind_eq e5 rfl
  by_cases hall : marks (fun x => r.val[x]!) O.val = O.val
  · obtain ⟨bk, e5⟩ := decode_all e d cr (by omega) (by rw [hd.original]; omega)
      (by rw [hd.original]; omega)
    refine ⟨.Complete, ?_, fun j hj => marks_all _ _ hall j hj⟩
    refine bind_eq e1 ?_
    refine bind_eq e2 ?_
    refine bind_eq hadd ?_
    exact bind_eq e5 rfl
  obtain ⟨d2, v, er, ⟨bk, e5⟩, hd2, hrec, hby, hu, ⟨herl, her⟩, hmod⟩ := decode_ok e t ht he d O R B
    c n0 n w mu kk h hsz hkk hf hd cr (by omega) (by omega) (by omega)
  obtain ⟨res, bk2, e6, hrl, hres⟩ := restored_originals_ok d2 O R B c 0#usize n w hp hd2
  obtain ⟨y, e7⟩ := dec_drop_ok d2
  refine ⟨.Restored res, ?_, by omega, hrl, fun j hj hgj => ?_⟩
  · refine bind_eq e1 ?_
    refine bind_eq e2 ?_
    refine bind_eq hadd ?_
    refine bind_eq e5 ?_
    refine bind_eq e6 ?_
    exact bind_eq e7 rfl
  have hbit : bit d.received (c.val + j) = false := by
    rw [Bool.eq_false_iff]
    intro hb
    rcases (ha.bits _).mp hb with ⟨_, _, hg⟩ | ⟨_, _, _⟩
    · rw [Nat.add_sub_cancel_left] at hg
      have hgj' : r.val[j]! = false := hgj
      rw [hgj'] at hg
      exact absurd hg (by decide)
    · omega
  have hh := hres j hj
  unfold Holds at hh
  rw [hrec, hbit, ite_eq_right (by decide)] at hh
  obtain ⟨x, hx1, hx2⟩ := hh
  refine ⟨x, hx1, ?_⟩
  rw [hx2]
  have f1 := hf.even
  have f2 := hf.le
  have hobn := hp.obn
  have hbl : (shardBytes (sview d2.shards) (c.val + j) B.val).length = B.val := by
    apply shardBytes_length _ _ _ hd2.wf
    · show _ < d2.shards.shard_count.val
      rw [hd2.count]
      omega
    · show _ ≤ 64 * d2.shards.shard_chunk_count.val
      rw [hd2.chunks]
      exact f2
  apply byteElem_ext _ _ (by rw [hbl, hBs j hj]) (by rw [hbl]; exact f1)
  intro k hk
  rw [hbl] at hk
  rw [hby j hj k hk]
  have hcn : (sview d.shards).shard_count.val = n.val := congrArg _ hd.count
  have hkl : k < lanes (sview d.shards) := by
    show k < 32 * d.shards.shard_chunk_count.val
    rw [hd.chunks]
    omega
  -- The lane `k` of the encoder's work buffer.
  obtain ⟨el, l1, l2⟩ := elements_exist (fun j => byteElem (origs s j) k) n0 s.val.length
  obtain ⟨m, e8, hml, hm⟩ := H t e.skew he.tables he.skew k hk el l1 l2
  have hch : high_encode.Chunk O.val R.val (2 ^ mu) mu :=
    ⟨h.posM, h.posA, rfl, by omega, hc3, by have := h.sum; omega⟩
  obtain ⟨Q, hQ⟩ := h.whole
  have hn := hsz.1
  have hle := h.le
  have hT : TableSpec t.exp t.log := by
    have := field.tables.spec
    rw [he.tables, WP.spec_ok] at this
    exact this
  have hS : SkewSpec t.log e.skew := by
    have := skew.new_skew.spec t.exp t.log hT
    rw [he.skew, WP.spec_ok] at this
    exact this
  have key := high_core t e.skew hT hS O R mu kk Q hch
    (by rw [← hc1, ← hn]; exact hsz) hkk el (by rw [l1, hQ, hc1]) (by rw [← hc1, ← hQ]; exact hle)
    (by rw [← hc1, ← hQ]; exact h0) m e8 (lane (sview d.shards) k) (flagsOf d.received) er cr
    (by rw [lane_length, hcn, hn])
    (by
      intro p hp'
      obtain ⟨p1, p2, p3⟩ := (high_decode.mem_Kn _ _ _ _ _).mp hp'
      rw [← hc1] at p1 p2
      rw [lane_get _ _ _ (by omega)]
      rcases (ha.bits p).mp p3 with ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩
      · rw [ite_eq_right (by omega), ← hc1, l2 _ (by omega), ite_eq_left (by omega)]
        have := ha.laneO (p - c.val) (by omega) q3 k hk
        rwa [Nat.add_sub_cancel' q1] at this
      · rw [ite_eq_left (by omega), hm p (by omega)]
        have := ha.laneR (p - (0#usize : Std.Usize).val) (by omega) q3 k hk
        rwa [Nat.add_sub_cancel' q1] at this)
    (by
      rw [card_marks _ (fun x => r.val[x]!) (fun x => r.val[O.val + x]!) c.val 0 O.val R.val
        (Or.inr (by omega)) ?_]
      · omega
      · intro p
        rw [high_decode.mem_Kn, ← hc1]
        have hb := ha.bits p
        rw [z0] at hb
        constructor
        · rintro ⟨_, _, p3⟩
          exact hb.mp p3
        · intro hx
          refine ⟨?_, ?_, hb.mpr hx⟩
          · rcases hx with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
          · rcases hx with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
    herl her (work t e.skew v k) (hmod k hkl) j hj (by rw [← hc1]; exact hbit)
  rw [← hc1, l2 j (by omega), ite_eq_left (by omega)] at key
  rw [← key]
  exact (lane_get v k _ (by rw [hu.1, hcn]; omega)).symm

/-! ## The claim -/

theorem uge (x y : Std.Usize) (h : y.val ≤ x.val) : x ≥ y := h

theorem uge_not (x y : Std.Usize) (h : ¬ y.val ≤ x.val) : ¬ x ≥ y := h

theorem high_rate_restores_originals_true
    (input : formal.claims.inputs.HighRateRestoresOriginals) :
    formal.claims.high_rate_restores_originals input = RustM.ok true := by
  obtain ⟨originals, R, B, received, cr, i⟩ := input
  unfold formal.claims.high_rate_restores_originals
  simp only [alloc.vec.Vec.as_slice, Std.bind_ok]
  have hrl : (alloc.vec.Vec.len received).val = (alloc.vec.Vec.deref received).val.length := by
    unfold alloc.vec.Vec.deref
    rw [Slice.from_val]
    simp
  generalize alloc.vec.Vec.deref received = r at *
  generalize alloc.vec.Vec.len received = rl at *
  generalize alloc.vec.Vec.deref originals = s
  obtain ⟨O, hOl⟩ : ∃ O, Slice.len s = O := ⟨_, rfl⟩
  have hO : O.val = s.val.length := by rw [← hOl]; simp
  rw [hOl]
  obtain ⟨b, e0, -⟩ := exists_of_spec (high_encode.high_supports.spec O R)
  rw [e0]
  simp only [Std.bind_ok]
  cases b with
  | false => simp only [Bool.false_eq_true, ite_false]
  | true =>
  obtain ⟨c, n0, mu, e1, h⟩ := high_cfg O R e0
  have hltR := h.ltA
  have hltO := h.ltM
  obtain ⟨hc1, hc2, hc3, hc4⟩ := h.chunk
  have hch : high_encode.Chunk O.val R.val c.val mu :=
    ⟨h.posM, h.posA, hc1, hc2, hc3, h.sum⟩
  obtain ⟨n, e2, kk, hsz⟩ := exists_of_spec (high_encode.high_decoder_work_count.spec O R c mu hch)
  have hkk : kk ≤ 16 := by
    obtain ⟨kappa, h1, h2⟩ := hsz.chunks hch
    rw [hsz.1, ← pow_add] at h2
    have := Nat.pow_right_injective (le_refl 2) h2
    omega
  have h0 : n0.val < O.val + c.val := by
    obtain ⟨n', e1', P, q1, q2, q3⟩ := exists_of_spec
      (high_encode.high_encoder_work_count.spec O R c mu hch)
    rw [e1, Result.ok.injEq] at e1'
    rw [e1', q1]
    exact q3
  have hn : 0 < n.val := by rw [hsz.1]; exact Nat.two_pow_pos kk
  obtain ⟨tot, e3, htot⟩ := add_ok O R (by scalar_tac)
  simp only [ite_true, e3, Std.bind_ok]
  by_cases hlen : rl = tot
  · have hne : (rl != tot) = false := by rw [hlen]; simp
    have hr : r.val.length = O.val + R.val := by rw [← hrl, hlen, htot]
    obtain ⟨b1, e4, hfit⟩ := shard_size_fits_ok n B hn
    simp only [hne, Bool.false_eq_true, ite_false, e2, e4, Std.bind_ok]
    cases b1 with
    | false => simp only [Bool.false_eq_true, ite_false]
    | true =>
    obtain ⟨w, hf⟩ := hfit rfl
    obtain ⟨o, e5, -, hsome⟩ := enc_high.encode_high_shards_ok s O R B c n0 w mu hO h
      (hf.mono h.n_pos (by have := hsz.2.1; omega))
    simp only [ite_true, e5, Std.bind_ok]
    cases o with
    | none => rfl
    | some rec =>
    obtain ⟨hB, hl, hlb, hm⟩ := hsome rec rfl
    dsimp only
    have hrv : ∀ j, origs (alloc.vec.Vec.deref rec) j = (rec.val[j]!).val := by
      intro j
      unfold origs alloc.vec.Vec.deref
      rw [Slice.from_val]
    obtain ⟨cnt, e6, hcnt⟩ := count_received_ok r
    rw [hr] at hcnt
    obtain ⟨dec, e7, hout⟩ := decode_high_shards_ok s (alloc.vec.Vec.deref rec) r cr O R B c n0 n w
      mu kk h h0 hsz hkk hf hO
      (by unfold alloc.vec.Vec.deref; rw [Slice.from_val]; exact hl.symm) hr
      (fun j hj => hB j (by omega)) (fun j hj => by rw [hrv]; exact hlb j hj)
      (fun t sk h1 h2 k hk el hel1 hel2 => by
        obtain ⟨m, m1, m2, m3⟩ := hm t sk h1 h2 k hk el hel1 hel2
        exact ⟨m, m1, m2, fun i hi => by rw [hrv]; exact m3 i hi⟩)
    simp only [e6, e7, Std.bind_ok]
    cases dec with
    | Error =>
      have : marks (fun x => r.val[x]!) (O.val + R.val) < O.val := hout
      dsimp only
      congr 1
      apply decide_eq_true
      show ¬ O.val ≤ cnt.val
      omega
    | Complete =>
      have hc : ∀ j < O.val, r.val[j]! = true := hout
      dsimp only
      by_cases hi : i.val < O.val
      · rw [ite_eq_right (uge_not i O (by omega)), slice_bool_index_ok r i (by omega), hc _ hi]
      · rw [ite_eq_left (uge i O (by omega))]
    | Restored res =>
      obtain ⟨o1, o2, o3⟩ : O.val ≤ marks (fun x => r.val[x]!) (O.val + R.val) ∧
        res.val.length = O.val ∧ ∀ j < O.val, r.val[j]! = false →
          ∃ x, res.val[j]! = some x ∧ x.val = origs s j := hout
      dsimp only
      rw [ite_eq_left (uge cnt O (by omega))]
      by_cases hi : i.val < O.val
      · rw [ite_eq_right (uge_not i O (by omega)), slice_bool_index_ok r i (by omega)]
        simp only [Std.bind_ok]
        cases hg : r.val[i.val]! with
        | true => rfl
        | false =>
          obtain ⟨x, x1, x2⟩ := o3 i.val hi hg
          have e8 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (Option (alloc.vec.Vec Std.U8))) res i = .ok res.val[i.val]! := by
            apply ok_of_spec
            step as ⟨y, hy⟩
            rw [hy, getElem!_pos res.val i.val (by omega)]
          simp only [Bool.false_eq_true, ite_false]
          rw [e8, x1]
          simp only [Std.bind_ok]
          rw [slice_vec_index_ok s i (by omega)]
          simp only [Std.bind_ok]
          exact vec_eq_ok _ _ x2
      · rw [ite_eq_left (uge i O (by omega))]
  · have hne : (rl != tot) = true := by simpa using hlen
    simp only [hne, ite_true]

end
end
end commonware_cryptography.reed_solomon.production.dec_high
