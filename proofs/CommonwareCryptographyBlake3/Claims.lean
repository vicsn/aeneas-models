import CommonwareCryptographyBlake3.Compress
import CommonwareCryptographyBlake3.Kernel4
import CommonwareCryptographyBlake3.Chunk
import CommonwareCryptographyBlake3.OneShot
import CommonwareCryptographyBlake3.Stream

/-! # The claims return `true`

The parts that the other files prove, put together, and for each function of
`cryptography/blake3/src/formal/claims.rs` the theorem that it returns `true` on every input.
Checked; nothing here is trusted. -/

namespace Blake3
open Aeneas Aeneas.Std Result
open commonware_cryptography_blake3

namespace Claims
open ChunkFold (eq_ok)

/-! ## The parts -/

theorem chunks : ChunkSpec := chunkSpec compressTotal bytesSpec compressRows

theorem parents : ParentSpec :=
  parentSpec compressTotal bytesSpec compressScalar compressRows compressXof

theorem trees : TreeSpec := treeSpec chunks parents

theorem oneShots : OneShot := oneShot chunks parents (kernel4 bytesSpec) trees

theorem streams : ∃ HS, StreamSpec HS :=
  streamSpec parents (chunkStateSpec compressTotal bytesSpec compressScalar compressXof) trees
    oneShots

/-! ## The harness -/

theorem same_loop (a : Cv) (i : Usize) : formal.environment.harness.same_loop a a i = ok true := by
  induction hn : 32 - i.val using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    apply eq_ok
    rw [formal.environment.harness.same_loop]
    split
    · step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      rw [ite_eq_right (by simp [hx, hy])]
      step as ⟨j, hj⟩
      rw [ih _ (by scalar_tac) j rfl]
      simp
    · simp

theorem same (a : Cv) : formal.environment.harness.same a a = ok true := same_loop a _

theorem deref_val (v : alloc.vec.Vec U8) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem isize_max : (core.num.Isize.MAX : Isize).val + 1024 ≤ Usize.max ∧
    0 ≤ (core.num.Isize.MAX : Isize).val := by
  have h : (core.num.Isize.MAX : Isize).val = Isize.max := IScalar.ofInt_val_eq _
  rw [h]
  simp only [Isize.max, Usize.max, Isize.numBits, Usize.numBits, UScalarTy.numBits, IScalarTy.numBits]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num

theorem u64_rmax : U64.rMax = U64.max := by simp [U64.rMax, U64.max, U64.numBits]

/-- The length of a Rust slice leaves room for one chunk. -/
theorem fits (s : Slice U8) : ∃ b, formal.environment.harness.fits s = ok b ∧
    (b = true → s.val.length + 1024 ≤ Usize.max) := by
  unfold formal.environment.harness.fits
  simp only [lift, Std.bind_ok]
  refine ⟨_, rfl, fun h => ?_⟩
  have h1 : s.val.length ≤ (IScalar.hcast .Usize core.num.Isize.MAX).val := by simpa using h
  obtain ⟨h2, h3⟩ := isize_max
  obtain ⟨x, hx, hv⟩ := StreamCore.exists_of_spec (IScalar.hcast_inBounds_spec .Usize
    core.num.Isize.MAX ⟨h3, by rw [UScalar.max_USize_eq]; omega⟩)
  simp only [lift, Result.ok.injEq] at hx
  rw [hx] at h1
  omega

/-- The bytes of all parts. -/
def flat (l : List (alloc.vec.Vec U8)) : List U8 := l.flatMap (·.val)

theorem append_loop (m : alloc.vec.Vec U8) (s : Slice U8) (i : Usize)
    (h : m.val.length + (s.val.length - i.val) ≤ Usize.max) :
    formal.environment.harness.append_loop m s i ⦃ m' => m'.val = m.val ++ s.val.drop i.val ⦄ := by
  induction hn : s.val.length - i.val using Nat.strong_induction_on generalizing m i with
  | _ n ih =>
    rw [formal.environment.harness.append_loop]
    split
    · have hi : i.val < s.val.length := by scalar_tac
      step as ⟨x, hx⟩
      step as ⟨m1, hm⟩
      step as ⟨j, hj⟩
      have := ih (s.val.length - j.val) (by omega) m1 j
        (by rw [hm, List.length_append, List.length_singleton]; omega) rfl
      refine WP.spec_mono this fun m' hm' => ?_
      rw [hm', hm, hj, hx, List.append_assoc, List.drop_eq_getElem_cons hi]
      rfl
    · have hi : s.val.length ≤ i.val := by scalar_tac
      simp [List.drop_eq_nil_of_le hi]

theorem concat_loop (p : Slice (alloc.vec.Vec U8)) (m : alloc.vec.Vec U8) (i : Usize) :
    formal.environment.harness.concat_loop p m i ⦃ o => ∀ m', o = some m' →
      m'.val = m.val ++ flat (p.val.drop i.val) ⦄ := by
  induction hn : p.val.length - i.val using Nat.strong_induction_on generalizing m i with
  | _ n ih =>
    rw [formal.environment.harness.concat_loop]
    simp only []
    split
    · have hi : i.val < p.val.length := by scalar_tac
      step as ⟨v, hv⟩
      step as ⟨r, hr⟩
      split
      · simp
      · have hl : m.val.length + v.val.length ≤ Usize.max := by scalar_tac
        have := append_loop m (alloc.vec.Vec.deref v) 0#usize (by simpa [deref_val] using hl)
        step with this as ⟨m1, hm⟩
        step as ⟨j, hj⟩
        refine WP.spec_mono (ih (p.val.length - j.val) (by omega) m1 j rfl) fun o ho m' hm' => ?_
        rw [ho m' hm', hm, hj, List.drop_eq_getElem_cons hi, ← hv]
        simp [flat, deref_val]
    · have hi : p.val.length ≤ i.val := by scalar_tac
      simp [List.drop_eq_nil_of_le hi, flat]

theorem stream_loop {HS} (hs : StreamSpec HS) (p : Slice (alloc.vec.Vec U8)) {key flags} (h : Hasher)
    (l : List U8) (i : Usize) (H : HS h key flags l)
    (hl : (l ++ flat (p.val.drop i.val)).length ≤ Usize.max) :
    formal.environment.harness.stream_loop h p i ⦃ h' =>
      HS h' key flags (l ++ flat (p.val.drop i.val)) ⦄ := by
  induction hn : p.val.length - i.val using Nat.strong_induction_on generalizing h l i with
  | _ n ih =>
    rw [formal.environment.harness.stream_loop]
    simp only []
    split
    · have hi : i.val < p.val.length := by scalar_tac
      step as ⟨v, hv⟩
      have e : l ++ flat (p.val.drop i.val) = l ++ v.val ++ flat (p.val.drop (i.val + 1)) := by
        rw [List.drop_eq_getElem_cons hi, ← hv]; simp [flat]
      rw [e] at hl ⊢
      obtain ⟨h1, back, e1, H1⟩ := hs.update (alloc.vec.Vec.deref v) H
        (by simp only [List.length_append] at hl; rw [deref_val]; omega)
      rw [deref_val] at H1
      rw [e1]
      simp only [Std.bind_ok, uncurry_apply_pair]
      step as ⟨j, hj⟩
      rw [← hj] at hl ⊢
      exact ih (p.val.length - j.val) (by omega) _ _ j H1 hl rfl
    · have hi : p.val.length ≤ i.val := by scalar_tac
      simpa [List.drop_eq_nil_of_le hi, flat] using H

/-! ## Subtrees -/

/-- The lowest bit that is set. -/
theorem lowest : ∀ (w v x : Nat), 0 < x → x < 2 ^ w → w ≤ v →
    x &&& (2 ^ w - x) = 2 ^ Nat.trailingZeros v x := by
  intro w
  induction w with
  | zero => intro v x h0 h1; omega
  | succ w ih =>
    intro v x h0 h1 hv
    obtain ⟨v, rfl⟩ : ∃ u, v = u + 1 := ⟨v - 1, by omega⟩
    have hp : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ, Nat.mul_comm]
    have hd : (x &&& (2 ^ (w + 1) - x)) / 2 = x / 2 &&& (2 ^ (w + 1) - x) / 2 := Nat.and_div_two
    have hm : (x &&& (2 ^ (w + 1) - x)) % 2 = x % 2 * ((2 ^ (w + 1) - x) % 2) := by
      rw [Nat.and_mod_two_pow (n := 1)]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;>
        rcases Nat.mod_two_eq_zero_or_one (2 ^ (w + 1) - x) with h' | h' <;> simp [h, h']
    unfold Nat.trailingZeros
    split
    · rename_i h
      have := ih v (x / 2) (by omega) (by omega) (by omega)
      rw [show (2 ^ (w + 1) - x) / 2 = 2 ^ w - x / 2 by omega, this] at hd
      have hx : x % 2 = 0 := by omega
      rw [hx, Nat.zero_mul] at hm
      rw [show 2 ^ (Nat.trailingZeros v (x / 2) + 1) = 2 ^ Nat.trailingZeros v (x / 2) * 2 from
        Nat.pow_succ _ _]
      omega
    · have hx : x % 2 = 1 := by omega
      have : x / 2 &&& (2 ^ w - (x / 2 + 1)) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and, Nat.testBit_two_pow_sub_succ (by omega)]
        cases Nat.testBit (x / 2) i <;> simp
      rw [show (2 ^ (w + 1) - x) / 2 = 2 ^ w - (x / 2 + 1) by omega, this] at hd
      rw [hx, show (2 ^ (w + 1) - x) % 2 = 1 by omega] at hm
      simp only [Nat.pow_zero]; omega

/-- What `is_subtree` checks. -/
def Fits (s : Slice U8) (off : U64) : Prop :=
  0 < s.val.length ∧ s.val.length + 1024 ≤ Usize.max ∧ 1024 ∣ off.val ∧
    off.val + s.val.length ≤ U64.max ∧
    (off.val = 0 ∨ s.val.length ≤ 2 ^ Nat.trailingZeros 64 (off.val / 1024) * 1024)

theorem lowest_chunk (m : Nat) (h0 : 0 < m) (h : 1024 * m < 2 ^ 64) :
    1024 * m &&& (2 ^ 64 - 1024 * m) = 2 ^ Nat.trailingZeros 64 m * 1024 := by
  rw [show 2 ^ 64 - 1024 * m = 2 ^ 10 * (2 ^ 54 - m) by omega,
    show 1024 * m = 2 ^ 10 * m by omega, ← lowest 54 64 m h0 (by omega) (by omega), Nat.mul_comm _ 1024]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show 1024 = 2 ^ 10 from rfl]
  simp only [Nat.testBit_and, Nat.testBit_two_pow_mul]
  by_cases hi : 10 ≤ i <;> simp [hi]

theorem len_le (s : Slice U8) : s.val.length ≤ U64.max := by
  have := StreamCore.max_le
  scalar_tac

theorem cast_1024 : (UScalar.cast .U64 1024#usize : U64) = 1024#u64 :=
  UScalar.eq_of_val_eq (by simp)

theorem cast_len (s : Slice U8) : (UScalar.cast .U64 (Slice.len s)).val = s.val.length := by
  have := len_le s
  rw [UScalar.cast_val_eq]
  simp only [Slice.len_val]
  exact Nat.mod_eq_of_lt (by simp; scalar_tac)

/-- The chunks of a slice leave room for one more in `u64`. -/
theorem room (s : Slice U8) : (0#u64 : U64).val + s.val.length / 1024 + 1 ≤ U64.max := by
  have := len_le s
  have : 2 ^ 32 ≤ U64.max := by scalar_tac
  simp; omega

theorem is_subtree (s : Slice U8) (off : U64) :
    formal.environment.harness.is_subtree s off ⦃ b => b = true → Fits s off ⦄ := by
  unfold formal.environment.harness.is_subtree
  obtain ⟨b, hb, hfit⟩ := fits s
  have hlen := cast_len s
  simp only [lift, hb, Std.bind_ok]
  generalize UScalar.cast .U64 (Slice.len s) = len at hlen ⊢
  split
  · rename_i h1
    replace hfit := hfit h1
    split
    · simp
    · rename_i h2
      have h2' : 0 < s.val.length := by rw [← hlen]; scalar_tac
      unfold core.num.U64.is_multiple_of UScalar.is_multiple_of
      simp only [Std.bind_ok]
      split
      · rename_i h3
        have h3' : 1024 ∣ off.val := Nat.dvd_of_mod_eq_zero (by simpa using h3)
        have hM : off.val ≤ (core.num.U64.MAX : U64).val := by
          show off.val ≤ 18446744073709551615; scalar_tac
        step as ⟨i1, e1⟩
        split
        · simp
        · have h4 : off.val + s.val.length ≤ U64.max := by rw [← hlen, ← u64_rmax]; scalar_tac
          split
          · rename_i h5
            simp only [WP.spec_ok]
            exact fun _ => ⟨h2', hfit, h3', h4, .inl (by simp [h5])⟩
          · rename_i h5
            have h0 : 0 < off.val := by scalar_tac
            have en : (~~~off).val = 2 ^ 64 - 1 - off.val := by
              show (~~~off.bv).toNat = _
              rw [BitVec.toNat_not]; rfl
            step as ⟨i3, e3⟩
            simp only [decide_eq_true_eq]
            intro h6
            refine ⟨h2', hfit, h3', h4, .inr ?_⟩
            obtain ⟨m, hm⟩ := h3'
            have hu := off.hBounds
            have e : i3.val = 2 ^ 64 - 1024 * m := by rw [e3, en]; simp at hu; omega
            have h7 : len.val ≤ off.val &&& i3.val := by
              have := (UScalar.le_equiv _ _).1 h6
              simpa using this
            rw [hlen, e, hm, lowest_chunk m (by omega) (by simp at hu; omega)] at h7
            rw [hm, Nat.mul_div_cancel_left _ (by omega)]
            exact h7
      · simp
  · simp

theorem hash_subtree (s : Slice U8) (off c : U64) (h : Fits s off) (hc : c.val = off.val / 1024) :
    hazmat.hash_subtree_non_root s off .Hash =
      ok (treeV formal.environment.model.IV s.val c 0#u32 0#u32) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hlen := cast_len s
  have hu := off.hBounds
  have e : (UScalar.cast .U64 CHUNK_LEN : U64) = 1024#u64 := by simp only [global_simps, cast_1024]
  apply eq_ok
  unfold hazmat.hash_subtree_non_root
  simp only [StreamCore.is_empty, lift, Std.bind_ok, e]
  generalize UScalar.cast .U64 (Slice.len s) = len at hlen ⊢
  rw [show (massert _ : Result Unit) = ok () from by
    simp only [massert]; exact ite_eq_left (by simpa using List.length_pos_iff.1 h1)]
  simp only [Std.bind_ok]
  step as ⟨r, hr⟩
  rw [ite_eq_left (by scalar_tac)]
  step as ⟨base, hbase⟩
  obtain rfl : base = c := UScalar.eq_of_val_eq (by rw [hbase, hc])
  have htz := StreamCore.tz_u64 base
  have hfit : base ≠ 0#u64 → len ≤ core.option.Option.unwrap_or
      (core.num.U64.checked_shl 1024#u64 (TrailingZeros.u64 base)) core.num.U64.MAX := by
    intro h0
    have hpos : 0 < base.val := by scalar_tac
    have hdvd := StreamCore.tz_dvd 64 base.val
    have hle := Nat.le_of_dvd hpos hdvd
    have hb : base.val < 2 ^ 54 := by rw [hc]; simp at hu; omega
    have hk : Nat.trailingZeros 64 base.val < 54 :=
      (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1 (by omega)
    have hs := core.num.U64.checked_shl_bv_spec 1024#u64 (TrailingZeros.u64 base)
    rw [htz] at hs
    split at hs
    · rename_i z hz
      rw [hz]
      simp only [core.option.Option.unwrap_or]
      rw [UScalar.le_equiv, hs.2.1, hlen, Nat.shiftLeft_eq]
      have hk' : 2 ^ Nat.trailingZeros 64 base.val < 2 ^ 54 := Nat.pow_lt_pow_right (by omega) hk
      rw [Nat.mod_eq_of_lt (by rw [show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]]; simp; omega)]
      rw [← hc] at h5
      rcases h5 with h5 | h5
      · rw [h5] at hc; omega
      · simp; omega
    · omega
  rw [show (if (base != 0#u64) = true then do
        let i3 ← core.num.U64.trailing_zeros base
        massert (len ≤ core.option.Option.unwrap_or
          (core.num.U64.checked_shl 1024#u64 i3) core.num.U64.MAX)
      else ok () : Result Unit) = ok () from by
    rw [TrailingZeros.u64_eq]
    by_cases h0 : base = 0#u64
    · simp [h0]
    · simp only [Std.bind_ok, massert]
      rw [ite_eq_left (hfit h0)]
      simp]
  simp only [Std.bind_ok, hazmat.Mode.key_and_flags, uncurry_apply_pair, ChunkRegs.IV_eq]
  unfold tree.compress_subtree_non_root
  rw [oneShots _ s base 0#u32 false h2 (by scalar_tac)]
  simp [rootFlag]

end Claims

open Claims

/-! ## The claims -/

theorem model_hash (s : Slice U8) : formal.environment.model.hash s =
    ok (treeV formal.environment.model.IV s.val 0#u64 0#u32 8#u32) := by
  unfold formal.environment.model.hash
  rw [show formal.environment.model.ROOT = 8#u32 by simp [global_simps]]
  exact trees.total _ s _ _ _ (room s)

theorem hash_is_blake3_true : ∀ input, formal.claims.hash_is_blake3 input = ok true := by
  intro ⟨m⟩
  obtain ⟨b, hb, hfit⟩ := fits (alloc.vec.Vec.deref m)
  unfold formal.claims.hash_is_blake3
  simp only [hb, Std.bind_ok]
  split
  · rename_i h
    replace hfit := hfit h
    have hh : commonware_cryptography_blake3.hash (alloc.vec.Vec.deref m) =
        ok (treeV formal.environment.model.IV (alloc.vec.Vec.deref m).val 0#u64 0#u32 8#u32) := by
      by_cases hl : (alloc.vec.Vec.deref m).val.length ≤ 1024
      · rw [chunks.short _ hl, trees.leaf _ _ _ _ _ hl]
      · unfold commonware_cryptography_blake3.hash
        simp only []
        rw [ite_eq_right (by simp [global_simps]; scalar_tac)]
        unfold tree.hash_one_shot
        rw [oneShots _ _ 0#u64 0#u32 true hfit (room _), ChunkRegs.IV_eq]
        simp [rootFlag]
    rw [hh, model_hash]
    simp only [Hash.as_bytes, Std.bind_ok, Claims.same]
  · rfl

theorem keyed_hash_is_blake3_true : ∀ input, formal.claims.keyed_hash_is_blake3 input = ok true := by
  intro ⟨k, m⟩
  obtain ⟨b, hb, hfit⟩ := fits (alloc.vec.Vec.deref m)
  obtain ⟨w, hw, hw'⟩ := bytesSpec.key k
  have hf : compress.KEYED_HASH = ok 16#u32 := by
    apply ChunkFold.eq_ok; unfold compress.KEYED_HASH; step*
  unfold formal.claims.keyed_hash_is_blake3
  simp only [hb, Std.bind_ok]
  split
  · rename_i h
    unfold keyed_hash tree.hash_one_shot formal.environment.model.keyed_hash
    rw [show formal.environment.model.ROOT = 8#u32 by simp [global_simps],
      show formal.environment.model.KEYED_HASH = 16#u32 by simp [global_simps]]
    simp only [hw, hw', hf, Std.bind_ok]
    rw [oneShots w _ 0#u64 16#u32 true (hfit h) (room _),
      trees.total w _ 0#u64 16#u32 8#u32 (room _)]
    simp only [Hash.as_bytes, Std.bind_ok, rootFlag, ite_true, Claims.same]
  · rfl

theorem streaming_is_blake3_true : ∀ input, formal.claims.streaming_is_blake3 input = ok true := by
  intro ⟨u⟩
  obtain ⟨HS, hs⟩ := streams
  obtain ⟨o, ho, hv⟩ := StreamCore.exists_of_spec (concat_loop (alloc.vec.Vec.deref u)
    (alloc.vec.Vec.new U8) 0#usize)
  unfold formal.claims.streaming_is_blake3
  simp only [ho, Std.bind_ok]
  cases o with
  | none => rfl
  | some m =>
    have hm := hv m rfl
    obtain ⟨h, e, H⟩ := hs.new
    have hl : m.val.length ≤ Usize.max := m.property
    obtain ⟨h', e', H'⟩ := StreamCore.exists_of_spec
      (stream_loop hs (alloc.vec.Vec.deref u) h [] 0#usize H (by simpa [hm] using hl))
    unfold formal.environment.harness.stream
    simp only [e, e', Std.bind_ok, hs.finalize H', model_hash, Hash.as_bytes]
    rw [show (alloc.vec.Vec.deref m).val = [] ++ flat ((alloc.vec.Vec.deref u).val.drop (0#usize : Usize).val) from by
      rw [deref_val, hm]; simp]
    exact Claims.same _

theorem subtree_is_blake3_true : ∀ input, formal.claims.subtree_is_blake3 input = ok true := by
  intro ⟨b, off⟩
  obtain ⟨r, hr, hfit⟩ := StreamCore.exists_of_spec (is_subtree (alloc.vec.Vec.deref b) off)
  unfold formal.claims.subtree_is_blake3
  simp only [hr, Std.bind_ok]
  split
  · rename_i h
    have hf := hfit h
    obtain ⟨c, hc, hv⟩ : ∃ c : U64, (off / (UScalar.cast .U64 formal.environment.model.CHUNK : U64) :
        Result U64) = ok c ∧ c.val = off.val / 1024 := by
      rw [show (UScalar.cast .U64 formal.environment.model.CHUNK : U64) = 1024#u64 by
        simp only [global_simps, cast_1024]]
      obtain ⟨c, hc, hv⟩ := StreamCore.exists_of_spec (U64.div_spec off (y := 1024#u64) (by simp))
      exact ⟨c, hc, by simpa using hv⟩
    rw [hash_subtree _ off c hf hv]
    simp only [lift, Std.bind_ok, hc]
    rw [trees.total _ _ c 0#u32 0#u32 (by have := hf.2.2.2.1; scalar_tac)]
    simp only [Std.bind_ok, Claims.same]
  · rfl

theorem merge_is_blake3_true : ∀ input, formal.claims.merge_is_blake3 input = ok true := by
  intro ⟨l, r⟩
  unfold formal.claims.merge_is_blake3 hazmat.merge_subtrees_non_root hazmat.Mode.key_and_flags
  rw [show formal.environment.model.ROOT = 8#u32 by simp [global_simps]]
  simp only [Std.bind_ok, uncurry_apply_pair, parents.cv, parents.total, ChunkRegs.IV_eq,
    ChunkParent.merge_root_eq bytesSpec compressRows, Claims.same, ite_true, Hash.as_bytes,
    ChunkFold.parentV_eq compressTotal bytesSpec]

end Blake3
