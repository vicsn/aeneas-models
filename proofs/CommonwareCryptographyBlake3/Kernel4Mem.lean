import CommonwareCryptographyBlake3.Kernel4Compress

/-! # Loading blocks into lanes and storing lanes as chaining values

The counters, the splatted key, the transposed message buffer and the transposed output of the
kernel on four chunks. Checked; nothing here is trusted. -/

set_option maxHeartbeats 1000000

namespace Blake3.Kernel4Mem
open Aeneas Aeneas.Std Result WP
open commonware_cryptography_blake3
open Kernel4Ops Kernel4Round
open Kernel4Model (addu set_get)

theorem load_arr (a : Reg) : SI.u32x4_load () (Array.to_slice a) = ok a := by
  obtain ⟨w, h, h'⟩ := load (Array.to_slice a) (by simp [Array.to_slice])
  rw [h]
  congr 1
  apply (Array.eq_iff _ _).2
  rw [h']
  simp [Array.to_slice]

/-- The same for the function that `SI` holds. -/
theorem load_raw (a : Reg) : commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_load
    () (Array.to_slice a) = ok a := load_arr a

theorem splat_lane (x : U32) (l : Nat) (h : l < 4) : (Array.repeat 4#usize x).val[l]! = x := by
  simp only [Array.repeat_val]
  show (List.replicate 4 x)[l]! = x
  interval_cases l <;> rfl

theorem splat (key : Key) : ∃ CV : Array Reg 8#usize, simd.splat_cv8_u32x4 SI () key = ok CV ∧
    ∀ l < 4, Lane CV l key := by
  have ix : ∀ (i : Usize) (k : Nat), i.val = k → k < 8 → Array.index_usize key i = ok key.val[k]! :=
    fun i k h hk => h ▸ index_eq key i (by rw [h]; exact hk)
  refine ⟨Array.make 8#usize [Array.repeat 4#usize key.val[0]!, Array.repeat 4#usize key.val[1]!, Array.repeat 4#usize key.val[2]!, Array.repeat 4#usize key.val[3]!, Array.repeat 4#usize key.val[4]!, Array.repeat 4#usize key.val[5]!, Array.repeat 4#usize key.val[6]!, Array.repeat 4#usize key.val[7]!], ?_, ?_⟩
  · unfold simd.splat_cv8_u32x4
    simp only [lift, load_raw, Aeneas.Std.bind_ok, ix 0#usize 0 rfl (by decide), ix 1#usize 1 rfl (by decide), ix 2#usize 2 rfl (by decide), ix 3#usize 3 rfl (by decide), ix 4#usize 4 rfl (by decide), ix 5#usize 5 rfl (by decide), ix 6#usize 6 rfl (by decide), ix 7#usize 7 rfl (by decide)]
  · intro l hl i hi
    have hi : i < 8 := hi
    interval_cases i <;> exact splat_lane _ l hl

/-- Storing a register to four words of the buffer. -/
theorem put (D : Array U32 64#usize) (i j : Usize) (t : Reg) (h : j.val = i.val + 4)
    (hj : j.val ≤ 64) : ∃ (s : Slice U32) (back : Slice U32 → Array U32 64#usize) (s' : Slice U32),
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U32)) D { start := i, «end» := j } = ok (s, back) ∧
      SI.u32x4_store () t s = ok s' ∧
      (∀ l < 4, (back s').val[i.val + l]! = t.val[l]!) ∧
      ∀ n, n < i.val ∨ i.val + 4 ≤ n → (back s').val[n]! = D.val[n]! := by
  obtain ⟨s, back, h1, h2, h3⟩ := amut D i j (by omega) hj
  obtain ⟨s', h4, h5⟩ := store t s (by omega)
  have hl : s'.val.length = 4 := by rw [h5]; simp
  refine ⟨s, back, s', h1, h4, fun l hl' => ?_, fun n hn => ?_⟩
  · rw [h3, List.getElem!_setSlice!_middle _ _ _ _ (by simp [hl]; omega), h5]
    simp
  · rw [h3, List.getElem!_setSlice!_same _ _ _ _ (by rw [hl]; omega)]

/-- Loading sixteen bytes of a block. -/
theorem get (a : Array U8 64#usize) (i j : Usize) (h : j.val = i.val + 16) (hj : j.val ≤ 64) :
    ∃ (s : Slice U8) (w : Reg), core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) a { start := i, «end» := j } = ok s ∧
      SI.u32x4_load_le () s = ok w ∧ ∀ l < 4, w.val[l]! = le4 a.val (i.val + 4 * l) := by
  obtain ⟨s, h1, h2⟩ := aslice a i j (by omega) hj
  have hl : s.val.length = 16 := by rw [h2]; simp; omega
  obtain ⟨w, h3, h4⟩ := load_le s hl.symm
  refine ⟨s, w, h1, h3, fun l hl => ?_⟩
  have e : ∀ k < 16, s.val[k]! = a.val[i.val + k]! := fun k hk => by
    rw [h2]; simp [show k < j.val - i.val by omega]
  rw [h4 l hl]
  unfold le4
  rw [e _ (by omega), e _ (by omega), e _ (by omega), e _ (by omega)]
  simp only [Nat.add_assoc]

/-- A quarter of the message: words `W` to `W + 3` of the four blocks. -/
theorem quarter (O W : Usize) (hO : O.val = 4 * W.val) (hW : W.val ≤ 12)
    (B : Array (Array U8 64#usize) 4#usize) (D : Array U32 64#usize) :
    ∃ D', simd.store_quarter_4x4 O W SI () B D = ok D' ∧
      (∀ w < 4, ∀ l < 4, D'.val[(W.val + w) * 4 + l]! = le4 B.val[l]!.val (4 * (W.val + w))) ∧
      ∀ n < W.val * 4, D'.val[n]! = D.val[n]! := by
  obtain ⟨i, hi, hi'⟩ := addu O 16#usize (by show _ + 16 < _; omega)
  have hi' : i.val = O.val + 16 := hi'
  obtain ⟨s0, t0, a0, b0, L0⟩ := get B.val[0]! O i hi' (by omega)
  obtain ⟨s1, t1, a1, b1, L1⟩ := get B.val[1]! O i hi' (by omega)
  obtain ⟨s2, t2, a2, b2, L2⟩ := get B.val[2]! O i hi' (by omega)
  obtain ⟨s3, t3, a3, b3, L3⟩ := get B.val[3]! O i hi' (by omega)
  obtain ⟨T, hT, LT⟩ := transpose (Array.make 4#usize [t0, t1, t2, t3])
  obtain ⟨x0, c0, c0'⟩ := addu W 0#usize (by show _ + 0 < _; omega)
  have c0' : x0.val = W.val + 0 := c0'
  obtain ⟨y0, d0, d0'⟩ := of_spec (Usize.mul_spec (x := x0) (y := 4#usize) (by scalar_tac))
  have d0' : y0.val = x0.val * 4 := d0'
  obtain ⟨z0, e0, e0'⟩ := addu y0 4#usize (by show _ + 4 < _; omega)
  have e0' : z0.val = y0.val + 4 := e0'
  obtain ⟨x1, c1, c1'⟩ := addu W 1#usize (by show _ + 1 < _; omega)
  have c1' : x1.val = W.val + 1 := c1'
  obtain ⟨y1, d1, d1'⟩ := of_spec (Usize.mul_spec (x := x1) (y := 4#usize) (by scalar_tac))
  have d1' : y1.val = x1.val * 4 := d1'
  obtain ⟨z1, e1, e1'⟩ := addu y1 4#usize (by show _ + 4 < _; omega)
  have e1' : z1.val = y1.val + 4 := e1'
  obtain ⟨x2, c2, c2'⟩ := addu W 2#usize (by show _ + 2 < _; omega)
  have c2' : x2.val = W.val + 2 := c2'
  obtain ⟨y2, d2, d2'⟩ := of_spec (Usize.mul_spec (x := x2) (y := 4#usize) (by scalar_tac))
  have d2' : y2.val = x2.val * 4 := d2'
  obtain ⟨z2, e2, e2'⟩ := addu y2 4#usize (by show _ + 4 < _; omega)
  have e2' : z2.val = y2.val + 4 := e2'
  obtain ⟨x3, c3, c3'⟩ := addu W 3#usize (by show _ + 3 < _; omega)
  have c3' : x3.val = W.val + 3 := c3'
  obtain ⟨y3, d3, d3'⟩ := of_spec (Usize.mul_spec (x := x3) (y := 4#usize) (by scalar_tac))
  have d3' : y3.val = x3.val * 4 := d3'
  obtain ⟨z3, e3, e3'⟩ := addu y3 4#usize (by show _ + 4 < _; omega)
  have e3' : z3.val = y3.val + 4 := e3'
  have hx : x0 = W := UScalar.eq_of_val_eq (by omega)
  subst hx
  obtain ⟨u0, back0, r0, p0, q0, G0, H0⟩ := put D y0 z0 T.val[0]! e0' (by omega)
  obtain ⟨u1, back1, r1, p1, q1, G1, H1⟩ := put (back0 r0) y1 z1 T.val[1]! e1' (by omega)
  obtain ⟨u2, back2, r2, p2, q2, G2, H2⟩ := put (back1 r1) y2 z2 T.val[2]! e2' (by omega)
  obtain ⟨u3, back3, r3, p3, q3, G3, H3⟩ := put (back2 r2) y3 z3 T.val[3]! e3' (by omega)
  have iB : ∀ (i : Usize) (k : Nat), i.val = k → k < 4 → Array.index_usize B i = ok B.val[k]! :=
    fun i k h hk => h ▸ index_eq B i (by rw [h]; exact hk)
  have iT : ∀ (i : Usize) (k : Nat), i.val = k → k < 4 → Array.index_usize T i = ok T.val[k]! :=
    fun i k h hk => h ▸ index_eq T i (by rw [h]; exact hk)
  refine ⟨back3 r3, ?_, ?_, ?_⟩
  · unfold simd.store_quarter_4x4
    rw [iB 0#usize 0 rfl (by decide), Aeneas.Std.bind_ok, hi, Aeneas.Std.bind_ok, a0, Aeneas.Std.bind_ok, b0, Aeneas.Std.bind_ok,
      iB 1#usize 1 rfl (by decide), Aeneas.Std.bind_ok, a1, Aeneas.Std.bind_ok, b1, Aeneas.Std.bind_ok,
      iB 2#usize 2 rfl (by decide), Aeneas.Std.bind_ok, a2, Aeneas.Std.bind_ok, b2, Aeneas.Std.bind_ok,
      iB 3#usize 3 rfl (by decide), Aeneas.Std.bind_ok, a3, Aeneas.Std.bind_ok, b3, Aeneas.Std.bind_ok,
      hT, Aeneas.Std.bind_ok, iT 0#usize 0 rfl (by decide), Aeneas.Std.bind_ok, d0, Aeneas.Std.bind_ok, e0, Aeneas.Std.bind_ok, p0, Aeneas.Std.bind_ok]
    show Aeneas.Std.bind (SI.u32x4_store () T.val[0]! u0) _ = _
    rw [q0, Aeneas.Std.bind_ok, iT 1#usize 1 rfl (by decide), Aeneas.Std.bind_ok, c1, Aeneas.Std.bind_ok, d1, Aeneas.Std.bind_ok, Aeneas.Std.bind_ok, e1, Aeneas.Std.bind_ok, p1, Aeneas.Std.bind_ok]
    show Aeneas.Std.bind (SI.u32x4_store () T.val[1]! u1) _ = _
    rw [q1, Aeneas.Std.bind_ok, iT 2#usize 2 rfl (by decide), Aeneas.Std.bind_ok, c2, Aeneas.Std.bind_ok, d2, Aeneas.Std.bind_ok, Aeneas.Std.bind_ok, e2, Aeneas.Std.bind_ok, p2, Aeneas.Std.bind_ok]
    show Aeneas.Std.bind (SI.u32x4_store () T.val[2]! u2) _ = _
    rw [q2, Aeneas.Std.bind_ok, iT 3#usize 3 rfl (by decide), Aeneas.Std.bind_ok, c3, Aeneas.Std.bind_ok, d3, Aeneas.Std.bind_ok, Aeneas.Std.bind_ok, e3, Aeneas.Std.bind_ok, p3, Aeneas.Std.bind_ok]
    show Aeneas.Std.bind (SI.u32x4_store () T.val[3]! u3) _ = _
    rw [q3, Aeneas.Std.bind_ok]
  · intro w hw l hl
    have hR : ∀ r < 4, T.val[r]!.val[l]! = le4 B.val[l]!.val (O.val + 4 * r) := fun r hr => by
      rw [LT r hr l hl]
      interval_cases l
      · exact L0 r hr
      · exact L1 r hr
      · exact L2 r hr
      · exact L3 r hr
    have hw' := hR w hw
    rw [show 4 * (x0.val + w) = O.val + 4 * w by omega, ← hw']
    interval_cases w
    · rw [H3 _ (by omega), H2 _ (by omega), H1 _ (by omega), show (x0.val + 0) * 4 + l = y0.val + l by omega, G0 l hl]
    · rw [H3 _ (by omega), H2 _ (by omega), show (x0.val + 1) * 4 + l = y1.val + l by omega, G1 l hl]
    · rw [H3 _ (by omega), show (x0.val + 2) * 4 + l = y2.val + l by omega, G2 l hl]
    · rw [show (x0.val + 3) * 4 + l = y3.val + l by omega, G3 l hl]
  · intro n hn
    rw [H3 n (by omega), H2 n (by omega), H1 n (by omega), H0 n (by omega)]

theorem load16 (B : Array (Array U8 64#usize) 4#usize) (D : Array U32 64#usize) :
    ∃ D', simd.load_transpose_4x16_into SI () B D = ok D' ∧
      ∀ l < 4, ∀ w < 16, D'.val[w * 4 + l]! = le4 B.val[l]!.val (4 * w) := by
  obtain ⟨D0, h0, L0, -⟩ := quarter 0#usize 0#usize rfl (by decide) B D
  obtain ⟨D1, h1, L1, P1⟩ := quarter 16#usize 4#usize rfl (by decide) B D0
  obtain ⟨D2, h2, L2, P2⟩ := quarter 32#usize 8#usize rfl (by decide) B D1
  obtain ⟨D3, h3, L3, P3⟩ := quarter 48#usize 12#usize rfl (by decide) B D2
  refine ⟨D3, ?_, fun l hl w hw => ?_⟩
  · unfold simd.load_transpose_4x16_into
    rw [h0, Aeneas.Std.bind_ok, h1, Aeneas.Std.bind_ok, h2, Aeneas.Std.bind_ok, h3]
  · have P1 : ∀ n < 16, D1.val[n]! = D0.val[n]! := P1
    have P2 : ∀ n < 32, D2.val[n]! = D1.val[n]! := P2
    have P3 : ∀ n < 48, D3.val[n]! = D2.val[n]! := P3
    have L0 : ∀ w < 4, ∀ l < 4, D0.val[(0 + w) * 4 + l]! = le4 B.val[l]!.val (4 * (0 + w)) := L0
    have L1 : ∀ w < 4, ∀ l < 4, D1.val[(4 + w) * 4 + l]! = le4 B.val[l]!.val (4 * (4 + w)) := L1
    have L2 : ∀ w < 4, ∀ l < 4, D2.val[(8 + w) * 4 + l]! = le4 B.val[l]!.val (4 * (8 + w)) := L2
    have L3 : ∀ w < 4, ∀ l < 4, D3.val[(12 + w) * 4 + l]! = le4 B.val[l]!.val (4 * (12 + w)) := L3
    rcases (by omega : w < 4 ∨ (4 ≤ w ∧ w < 8) ∨ (8 ≤ w ∧ w < 12) ∨ 12 ≤ w) with h | h | h | h
    · have := L0 w h l hl
      rw [P3 _ (by omega), P2 _ (by omega), P1 _ (by omega)]
      simpa using this
    · have := L1 (w - 4) (by omega) l hl
      rw [show 4 + (w - 4) = w by omega] at this
      rw [P3 _ (by omega), P2 _ (by omega), this]
    · have := L2 (w - 8) (by omega) l hl
      rw [show 8 + (w - 8) = w by omega] at this
      rw [P3 _ (by omega), this]
    · have := L3 (w - 12) (by omega) l hl
      rwa [show 12 + (w - 12) = w by omega] at this

/-- The low and the high words of the counters. -/
theorem counters (ctr : U64) (hc : ctr.val + 3 ≤ U64.max) : ∀ (k : Nat) (i : Usize) (A A' : Reg),
    4 - i.val = k → i.val ≤ 4 → ∃ R R' : Reg,
      simd.hash_4_chunks_u32x4_loop0 { start := i, «end» := 4#usize } ctr A A' = ok (R, R') ∧
      (∀ j < i.val, R.val[j]! = A.val[j]! ∧ R'.val[j]! = A'.val[j]!) ∧
      ∀ j < 4, i.val ≤ j → ∀ c hi : U64, c.val = ctr.val + j → c >>> 32#i32 = ok hi →
        R.val[j]! = UScalar.cast .U32 c ∧ R'.val[j]! = UScalar.cast .U32 hi := by
  intro k
  induction k with
  | zero =>
    intro i A A' hk hi
    refine ⟨A, A', ?_, fun j hj => ⟨rfl, rfl⟩, fun j hj hj' => by omega⟩
    rw [simd.hash_4_chunks_u32x4_loop0.eq_1, next_none _ _ (by show 4 ≤ _; omega), Aeneas.Std.bind_ok]
    rfl
  | succ k ih =>
    intro i A A' hk hi
    obtain ⟨i', hi', hn⟩ := next_some i 4#usize (by show _ < 4; omega)
    have hcast : (UScalar.cast .U64 i : U64).val = i.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have : UScalarTy.U64.numBits = 64 := rfl; rw [this]; omega)
    obtain ⟨c, h1, h1'⟩ := of_spec (U64.add_spec (x := ctr) (y := UScalar.cast .U64 i) (by rw [hcast]; omega))
    rw [hcast] at h1'
    obtain ⟨hi0, h2, -⟩ := of_spec (U64.ShiftRight_IScalar_spec c 32#i32 (by decide) (by decide))
    obtain ⟨R, R', h3, h4, h5⟩ := ih i' (A.set i (UScalar.cast .U32 c)) (A'.set i (UScalar.cast .U32 hi0)) (by omega) (by omega)
    have h4i : i.val < 4 := by omega
    refine ⟨R, R', ?_, fun j hj => ?_, fun j hj hj' c' hi1 hc' hh => ?_⟩
    · rw [simd.hash_4_chunks_u32x4_loop0.eq_1, hn, Aeneas.Std.bind_ok]
      show Aeneas.Std.bind (lift (UScalar.cast .U64 i)) _ = _
      simp only [lift, Aeneas.Std.bind_ok]
      rw [h1, Aeneas.Std.bind_ok, update_eq A i _ h4i, Aeneas.Std.bind_ok, h2, Aeneas.Std.bind_ok, update_eq A' i _ h4i, Aeneas.Std.bind_ok, h3]
    · have := h4 j (by omega)
      rw [set_get _ _ _ _ h4i, set_get _ _ _ _ h4i, ite_eq_right (by omega), ite_eq_right (by omega)] at this
      exact this
    · by_cases e : j = i.val
      · have := h4 j (by omega)
        rw [set_get _ _ _ _ h4i, set_get _ _ _ _ h4i, ite_eq_left e, ite_eq_left e] at this
        have hcc : c' = c := UScalar.eq_of_val_eq (by omega)
        subst hcc
        rw [h2, Result.ok.injEq] at hh
        subst hh
        exact this
      · exact h5 j hj (by omega) c' hi1 hc' hh

theorem wordsBytes_length (l : List U32) : (wordsBytes l).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have : (core.num.U32.to_le_bytes a).val.length = 4 := by simp
    unfold wordsBytes at *
    rw [List.flatMap_cons, List.length_append, ih, this, List.length_cons]; omega

theorem append_left (a b : List U32) (n : Nat) (h : n < a.length) : (a ++ b)[n]! = a[n]! := by
  simp only [List.getElem!_eq_getElem?_getD]; rw [List.getElem?_append_left h]

theorem append_right (a b : List U32) (n : Nat) (h : a.length ≤ n) :
    (a ++ b)[n]! = b[n - a.length]! := by
  simp only [List.getElem!_eq_getElem?_getD]; rw [List.getElem?_append_right h]

theorem set_two (a : List U8) (x y : List U8) (ha : a.length = 32) (hx : x.length = 16)
    (hy : y.length = 16) : (a.setSlice! 0 x).setSlice! 16 y = x ++ y := by
  apply List.ext_getElem!
  · simp [ha, hx, hy]
  · intro n
    by_cases h : n < 16
    · rw [List.getElem!_setSlice!_same _ _ _ _ (Or.inl h),
        List.getElem!_setSlice!_middle _ _ _ _ (by omega)]
      simp [List.getElem?_append_left, hx, h]
    · by_cases h' : n < 32
      · rw [List.getElem!_setSlice!_middle _ _ _ _ (by simp; omega)]
        simp [List.getElem?_append_right, hx, Nat.not_lt.1 h]
      · rw [List.getElem!_setSlice!_same _ _ _ _ (by omega),
          List.getElem!_setSlice!_same _ _ _ _ (by omega)]
        simp [ha, hx, hy, Nat.not_lt.1 h']

/-- Storing the low and the high half of each output. -/
theorem store_loop (hb : BytesSpec) (lo hi : Array Reg 4#usize) : ∀ (k : Nat) (i : Usize) (out : Slice Cv),
    4 - i.val = k → i.val ≤ 4 → out.val.length = 4 → ∃ R : Slice Cv,
      simd.store_transpose_4x8_loop SI { start := i, «end» := 4#usize } () out lo hi = ok R ∧
      R.val.length = 4 ∧ ∀ j < 4, R.val[j]!.val =
        if j < i.val then out.val[j]!.val else wordsBytes (lo.val[j]!.val ++ hi.val[j]!.val) := by
  intro k
  induction k with
  | zero =>
    intro i out hk hi4 ho
    refine ⟨out, ?_, ho, fun j hj => by rw [ite_eq_left (by omega)]⟩
    rw [simd.store_transpose_4x8_loop.eq_1, next_none _ _ (by show 4 ≤ _; omega), Aeneas.Std.bind_ok]
    rfl
  | succ k ih =>
    intro i out hk hi4 ho
    have h4i : i.val < 4 := by omega
    obtain ⟨i', hi', hn⟩ := next_some i 4#usize h4i
    have hmut : ∀ v : Slice Cv, v.val.length = 4 → Slice.index_mut_usize v i = ok (v.val[i.val]!, Slice.set v i) := by
      intro v hv
      rw [Slice.index_mut_usize, sindex_eq v i (by omega), bind_tc_ok]
    obtain ⟨s, back, h1, h2, h3⟩ := amut out.val[i.val]! 0#usize 16#usize (by decide) (by decide)
    obtain ⟨s1, h4, h5⟩ := hb.store lo.val[i.val]! s h2
    generalize hout1 : Slice.set out i (back s1) = out1
    have ho1 : out1.val.length = 4 := by rw [← hout1]; simpa using ho
    have he : out1.val[i.val]! = back s1 := by
      rw [← hout1]; simp [ho, h4i]
    obtain ⟨s2, back2, g1, g2, g3⟩ := amut out1.val[i.val]! 16#usize 32#usize (by decide) (by decide)
    obtain ⟨s3, g4, g5⟩ := hb.store hi.val[i.val]! s2 g2
    obtain ⟨R, r1, r2, r3⟩ := ih i' (Slice.set out1 i (back2 s3)) (by omega) (by omega) (by simpa using ho1)
    refine ⟨R, ?_, r2, fun j hj => ?_⟩
    · rw [simd.store_transpose_4x8_loop.eq_1, hn, Aeneas.Std.bind_ok]
      show Aeneas.Std.bind (Array.index_usize lo i) _ = _
      rw [index_eq lo i h4i, Aeneas.Std.bind_ok, hmut out ho, Aeneas.Std.bind_ok]
      show Aeneas.Std.bind (core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) out.val[i.val]! { start := 0#usize, «end» := 16#usize }) _ = _
      rw [h1, Aeneas.Std.bind_ok]
      show Aeneas.Std.bind (SI.u32x4_store_le () lo.val[i.val]! s) _ = _
      rw [h4, Aeneas.Std.bind_ok, index_eq hi i h4i, Aeneas.Std.bind_ok]
      show Aeneas.Std.bind (Slice.index_mut_usize (Slice.set out i (back s1)) i) _ = _
      rw [hout1, hmut out1 ho1, Aeneas.Std.bind_ok]
      show Aeneas.Std.bind (core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) out1.val[i.val]! { start := 16#usize, «end» := 32#usize }) _ = _
      rw [g1, Aeneas.Std.bind_ok]
      show Aeneas.Std.bind (SI.u32x4_store_le () hi.val[i.val]! s2) _ = _
      rw [g4, Aeneas.Std.bind_ok]
      exact r1
    · rw [r3 j hj, hi']
      have hs : ∀ (v : Slice Cv) (x : Cv), v.val.length = 4 →
          (Slice.set v i x).val[j]! = if j = i.val then x else v.val[j]! := by
        intro v x hv
        by_cases e : j = i.val
        · subst e; simp [hv, h4i]
        · simp [e, Ne.symm e]
      rcases Nat.lt_trichotomy j i.val with h | h | h
      · rw [ite_eq_left (by omega), ite_eq_left h, hs _ _ ho1, ite_eq_right (by omega), ← hout1, hs _ _ ho,
          ite_eq_right (by omega)]
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), hs _ _ ho1, ite_eq_left h, g3, he, h3, h5, g5, h]
        show List.setSlice! (List.setSlice! _ 0 _) 16 _ = _
        rw [set_two _ _ _ (by simp) (by rw [wordsBytes_length]; simp) (by rw [wordsBytes_length]; simp)]
        simp [wordsBytes]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem store8 (hb : BytesSpec) (CV : Array Reg 8#usize) (out : Slice Cv) (ho : out.val.length = 4) :
    ∃ R : Slice Cv, simd.store_transpose_4x8 SI () CV out = ok R ∧ R.val.length = 4 ∧
      ∀ l < 4, ∀ cv : Key, Lane CV l cv → R.val[l]! = bytesV cv := by
  have ix : ∀ (i : Usize) (k : Nat), i.val = k → k < 8 → Array.index_usize CV i = ok CV.val[k]! :=
    fun i k h hk => h ▸ index_eq CV i (by rw [h]; exact hk)
  obtain ⟨lo, h1, L1⟩ := transpose (Array.make 4#usize [CV.val[0]!, CV.val[1]!, CV.val[2]!, CV.val[3]!])
  obtain ⟨hi, h2, L2⟩ := transpose (Array.make 4#usize [CV.val[4]!, CV.val[5]!, CV.val[6]!, CV.val[7]!])
  obtain ⟨R, h3, h4, h5⟩ := store_loop hb lo hi 4 0#usize out rfl (by decide) ho
  refine ⟨R, ?_, h4, fun l hl cv hcv => ?_⟩
  · unfold simd.store_transpose_4x8
    rw [ix 0#usize 0 rfl (by decide), Aeneas.Std.bind_ok, ix 1#usize 1 rfl (by decide), Aeneas.Std.bind_ok, ix 2#usize 2 rfl (by decide), Aeneas.Std.bind_ok, ix 3#usize 3 rfl (by decide), Aeneas.Std.bind_ok, h1, Aeneas.Std.bind_ok,
      ix 4#usize 4 rfl (by decide), Aeneas.Std.bind_ok, ix 5#usize 5 rfl (by decide), Aeneas.Std.bind_ok, ix 6#usize 6 rfl (by decide), Aeneas.Std.bind_ok, ix 7#usize 7 rfl (by decide), Aeneas.Std.bind_ok, h2, Aeneas.Std.bind_ok, h3]
  · apply (Array.eq_iff _ _).2
    rw [h5 l hl, ite_eq_right (by show ¬ l < 0; omega), hb.val]
    congr 1
    have hlo : lo.val[l]!.val.length = 4 := by simp
    have hhi : hi.val[l]!.val.length = 4 := by simp
    apply List.ext_getElem!
    · rw [List.length_append, hlo, hhi]; simp
    · intro n
      by_cases hn : n < 8
      · have hc := hcv n hn
        rw [← hc]
        by_cases hn4 : n < 4
        · have := L1 l hl n hn4
          rw [append_left _ _ _ (by omega), this]
          interval_cases n <;> rfl
        · have := L2 l hl (n - 4) (by omega)
          rw [append_right _ _ _ (by omega), hlo, this]
          interval_cases n <;> rfl
      · have a1 : (lo.val[l]!.val ++ hi.val[l]!.val).length ≤ n := by rw [List.length_append, hlo, hhi]; omega
        have a2 : cv.val.length ≤ n := by simp; omega
        rw [getElem!_neg _ _ (by omega), getElem!_neg _ _ (by omega)]

end Blake3.Kernel4Mem
