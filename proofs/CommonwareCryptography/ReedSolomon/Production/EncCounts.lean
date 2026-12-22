module
import all Init.Data.Nat.Power2.Basic
public import CommonwareCryptography.ReedSolomon.Production.Layout
public import CommonwareCryptography.ReedSolomon.EncodeHigh
public import CommonwareCryptography.ReedSolomon.EncodeLow

/-! # The counts and sizes that production's encoders accept

Production computes chunk sizes and work counts with the methods of `usize`; the model with loops.
They agree (`next_pow_ok`, `next_mult_ok`), and the sizes that the claims accept pass production's
validation (`Fits`). Checked; nothing here is trusted. -/

namespace commonware_cryptography.reed_solomon.production
open Aeneas Aeneas.Std LawfulCheck
@[expose] public section
noncomputable section

/-- `c = 2^mu` is the power of two that is `n` rounded up. -/
def IsChunk (n c mu : Nat) : Prop :=
  c = 2 ^ mu ∧ n ≤ c ∧ (mu = 0 ∨ 2 ^ (mu - 1) < n) ∧ mu ≤ 16

theorem IsChunk.pos {n c mu : Nat} (h : IsChunk n c mu) : 0 < c := by
  rw [h.1]
  exact Nat.two_pow_pos mu

private theorem next_pow_go (n p : Nat) (h : p > 0) (j : Nat) (hp : p = 2 ^ j)
    (hj : j = 0 ∨ 2 ^ (j - 1) < n) :
    ∃ k, Nat.nextPowerOfTwo.go n p h = 2 ^ k ∧ n ≤ 2 ^ k ∧ (k = 0 ∨ 2 ^ (k - 1) < n) := by
  rw [Nat.nextPowerOfTwo.go]
  split
  · rename_i hlt
    exact next_pow_go n (p * 2) _ (j + 1) (by rw [hp, pow_succ])
      (Or.inr (by rw [Nat.add_sub_cancel, ← hp]; exact hlt))
  · exact ⟨j, hp, by omega, hj⟩
termination_by n - p
decreasing_by omega

theorem try_mk_ok (x : Nat) (r : Std.Usize) (h : r.val = x) : UScalar.tryMk .Usize x = .ok r := by
  have hb := UScalar.tryMk_eq .Usize x
  have hr : UScalar.inBounds .Usize x := by
    rw [← h]
    exact r.hBounds
  cases hm : UScalar.tryMk .Usize x with
  | ret y =>
    rw [hm] at hb
    exact congrArg _ (UScalar.eq_of_val_eq (hb.1.trans h.symm))
  | _ =>
    simp_all
    try omega

/-- `usize::next_power_of_two`. -/
theorem next_pow_ok (n c : Std.Usize) (mu : Nat) (h : IsChunk n.val c.val mu) :
    core.num.Usize.next_power_of_two n = .ok c := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  apply try_mk_ok
  unfold Nat.nextPowerOfTwo
  obtain ⟨k, e, k1, k2⟩ := next_pow_go n.val 1 (by decide) 0 rfl (Or.inl rfl)
  rw [e, h1, high_encode.pow_two_unique k mu n.val k1 k2 (by omega) h3]

/-- The model's `next_power_of_two`. -/
theorem model_pow_ok (n c : Std.Usize) (mu : Nat) (h : IsChunk n.val c.val mu) :
    formal.environment.model.schedule.next_power_of_two n = .ok c := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨r, e, hr⟩ := exists_of_spec (high_encode.next_power_of_two.spec n mu (by omega) h3 h4)
  rw [e, UScalar.eq_of_val_eq (hr.trans h1.symm)]

/-- `usize::next_multiple_of` is the model's function. -/
theorem next_mult_ok (x m n : Std.Usize) (hm : 0 < m.val)
    (h : formal.environment.model.schedule.next_multiple_of x m = .ok n) :
    core.num.Usize.next_multiple_of x m = .ok n := by
  obtain ⟨l, e, hl⟩ := rem_ok x m (by omega)
  have hlt := Nat.mod_lt x.val hm
  have hle := Nat.mod_le x.val m.val
  unfold formal.environment.model.schedule.next_multiple_of at h
  simp only [e, Std.bind_ok] at h
  unfold core.num.Usize.next_multiple_of
  rw [ite_eq_right (by omega)]
  by_cases h0 : l.val = 0
  · rw [ite_eq_left (UScalar.eq_of_val_eq h0)] at h
    rw [ite_eq_left (by omega)]
    exact h
  · rw [ite_eq_right (fun h' => h0 (by rw [h']; rfl))] at h
    rw [ite_eq_right (by omega)]
    obtain ⟨d, e1, hd⟩ := sub_ok x l (by omega)
    simp only [e1, Std.bind_ok] at h
    apply try_mk_ok
    have h' := h ▸ (UScalar.add_equiv d m)
    simp only [Result.match.ok] at h'
    omega

/-! ## Shard sizes -/

/-- `MAX_ALLOCATION_BYTES`. -/
def maxAlloc : Std.Usize := IScalar.hcast .Usize core.num.Isize.MAX

theorem max_alloc_ok : commonware_utils.MAX_ALLOCATION_BYTES = .ok maxAlloc := by
  unfold commonware_utils.MAX_ALLOCATION_BYTES
  rfl

/-- Shards of `B` bytes, which are `w` chunks, are accepted for a work buffer of `n` shards. -/
structure Fits (n B : Nat) (w : Nat) : Prop where
  pos : 0 < B
  even : B % 2 = 0
  le : B ≤ 64 * w
  lt : 64 * w < B + 64
  fits : w ≤ maxAlloc.val / 64 / n

theorem Fits.mono {n m B w : Nat} (h : Fits n B w) (hm : 0 < m) (hle : m ≤ n) : Fits m B w :=
  ⟨h.pos, h.even, h.le, h.lt, Nat.le_trans h.fits (Nat.div_le_div_left hle hm)⟩

theorem Fits.w_pos {n B w : Nat} (h : Fits n B w) : 0 < w := by
  have := h.pos
  have := h.le
  omega

theorem Fits.bound {n B w : Nat} (h : Fits n B w) : 64 * (n * w) ≤ Usize.max := by
  have h1 := Nat.mul_le_mul_left n h.fits
  have h2 := Nat.mul_div_le (maxAlloc.val / 64) n
  have h3 := maxAlloc.hBounds
  have h4 : maxAlloc.val ≤ Usize.max := by scalar_tac
  omega

/-- The number of chunks of a shard. -/
theorem div_ceil_ok (n : Nat) (B w : Std.Usize) (h : Fits n B.val w.val) :
    core.num.Usize.div_ceil B 64#usize = .ok w := by
  obtain ⟨z, e, h1, h2⟩ := exists_of_spec (core.num.Usize.div_ceil.spec_bounds B 64#usize (by decide))
  have h1' : B.val ≤ z.val * 64 := h1
  have h2' : z.val * 64 < B.val + 64 := h2
  have := h.le
  have := h.lt
  rw [e, UScalar.eq_of_val_eq (show z.val = w.val by omega)]

/-- What the claims' `shard_size_fits` says. -/
theorem shard_size_fits_ok (n B : Std.Usize) (hn : 0 < n.val) :
    ∃ b, formal.environment.codec.shard_size_fits n B = .ok b ∧
      (b = true → ∃ w : Std.Usize, Fits n.val B.val w.val) := by
  unfold formal.environment.codec.shard_size_fits
  simp only [engine.SHARD_CHUNK_BYTES]
  split
  · rename_i hp
    obtain ⟨r, e, hr⟩ := rem_ok B 2#usize (by decide)
    have hr' : r.val = B.val % 2 := hr
    simp only [e, Std.bind_ok]
    split
    · rename_i h0
      obtain ⟨w, e1, h1, h2⟩ := exists_of_spec
        (core.num.Usize.div_ceil.spec_bounds B 64#usize (by decide))
      have h1' : B.val ≤ w.val * 64 := h1
      have h2' : w.val * 64 < B.val + 64 := h2
      obtain ⟨a, e2, ha⟩ := div_ok maxAlloc 64#usize (by decide)
      obtain ⟨q, e3, hq⟩ := div_ok a n (by omega)
      simp only [e1, max_alloc_ok, e2, e3, Std.bind_ok]
      refine ⟨_, rfl, fun hb => ⟨w, by scalar_tac, ?_, by omega, by omega, ?_⟩⟩
      · rw [← hr', h0]
        rfl
      · have hle : w.val ≤ q.val := by simpa using hb
        have ha' : a.val = maxAlloc.val / 64 := ha
        rw [hq, ha'] at hle
        exact hle
    · exact ⟨false, rfl, fun h => by simp at h⟩
  · exact ⟨false, rfl, fun h => by simp at h⟩

/-- Production's `validate_work_size` accepts sizes that fit. -/
theorem validate_work_size_ok (n B w : Std.Usize) (hn : 0 < n.val) (h : Fits n.val B.val w.val) :
    rate.validate_work_size B n = .ok (core.result.Result.Ok ()) := by
  unfold rate.validate_work_size
  obtain ⟨a, e2, ha⟩ := div_ok maxAlloc 64#usize (by decide)
  obtain ⟨q, e3, hq⟩ := div_ok a n (by omega)
  have ha' : a.val = maxAlloc.val / 64 := ha
  have hf := h.fits
  rw [← ha', ← hq] at hf
  simp only [engine.SHARD_CHUNK_BYTES, max_alloc_ok, e2, div_ceil_ok _ B w h, e3, Std.bind_ok]
  rw [ite_eq_right (by scalar_tac)]

/-- An even number of bytes has a zero low bit. -/
theorem and_one_zero (B : Std.Usize) (h : B.val % 2 = 0) : B &&& 1#usize = 0#usize := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and]
  show B.val &&& 1 = 0
  rw [Nat.and_one_is_mod, h]

/-! ## Counts -/

/-- Counts that an encoder supports. `c = 2^mu` is the chunk size, the count `A` rounded up to a power
of two, and the work buffer has `n` shards, the count `M` rounded up to a multiple of `c`. The high rate has
`A = recovery_count` and `M = original_count`, the low rate the reverse. -/
structure Cfg (A M c n : Std.Usize) (mu : Nat) : Prop where
  posA : 0 < A.val
  posM : 0 < M.val
  ltA : A.val < 65536
  ltM : M.val < 65536
  sum : c.val + M.val ≤ 65536
  chunk : IsChunk A.val c.val mu
  mult : formal.environment.model.schedule.next_multiple_of M c = .ok n
  whole : ∃ P, n.val = P * c.val
  le : M.val ≤ n.val

theorem Cfg.c_le {A M c n : Std.Usize} {mu : Nat} (h : Cfg A M c n mu) : c.val ≤ n.val := by
  obtain ⟨P, hP⟩ := h.whole
  have := h.posM
  have := h.le
  rw [hP] at *
  rcases Nat.eq_zero_or_pos P with h0 | h0
  · rw [h0] at this
    omega
  · exact Nat.le_mul_of_pos_left _ h0

theorem Cfg.A_le {A M c n : Std.Usize} {mu : Nat} (h : Cfg A M c n mu) : A.val ≤ n.val :=
  Nat.le_trans h.chunk.2.1 h.c_le

theorem Cfg.n_pos {A M c n : Std.Usize} {mu : Nat} (h : Cfg A M c n mu) : 0 < n.val := by
  have := h.posM
  have := h.le
  omega

/-- A chunk that starts below `m ≤ N * c` at a multiple of `c` ends within `N * c`. -/
theorem chunk_end (q c m N : Nat) (h1 : q * c < m) (h2 : m ≤ N * c) : q * c + c ≤ N * c := by
  have : q < N := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le h1 h2)
  exact shard_end q N c this

/-- The transforms of a chunk that starts below `M` use points of the field. -/
theorem Cfg.points {A M c n : Std.Usize} {mu : Nat} (h : Cfg A M c n mu) (q : Nat)
    (hq : q * c.val < M.val) : q * c.val + c.val + c.val ≤ 65536 := by
  obtain ⟨h1, _, _, h4⟩ := h.chunk
  have hs := h.sum
  have hN : 2 ^ (16 - mu) * c.val = 65536 := by
    rw [h1, ← pow_add, Nat.sub_add_cancel h4]
    rfl
  have e1 := chunk_end q c.val (65536 - c.val) (2 ^ (16 - mu) - 1) (by omega)
    (by rw [Nat.sub_mul, hN]; omega)
  rw [Nat.sub_mul, hN] at e1
  omega

theorem high_cfg (O R : Std.Usize)
    (h : formal.environment.model.schedule.high_supports O R = .ok true) :
    ∃ c n mu, formal.environment.model.schedule.high_encoder_work_count O R = .ok n ∧
      Cfg R O c n mu := by
  obtain ⟨b, e, hb⟩ := exists_of_spec (high_encode.high_supports.spec O R)
  rw [h, Result.ok.injEq] at e
  obtain ⟨mu, c, hc⟩ := hb e.symm
  have h16 := hc.mu_le
  obtain ⟨n, e1, P, hP, hP1, hP2⟩ := exists_of_spec (high_encode.high_encoder_work_count.spec O R c mu hc)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  have hch : IsChunk R.val c.val mu := ⟨h3, h4, h5, h16⟩
  have := hch.pos
  refine ⟨c, n, mu, e1, h2, h1, ?_, by omega, h6, hch, ?_, ⟨P, hP⟩, by omega⟩
  · omega
  · unfold formal.environment.model.schedule.high_encoder_work_count at e1
    rw [model_pow_ok R c mu hch] at e1
    simp only [Std.bind_ok] at e1
    exact e1

theorem low_cfg (O R : Std.Usize)
    (h : formal.environment.model.schedule.low_supports O R = .ok true) :
    ∃ c n mu, formal.environment.model.schedule.low_encoder_work_count O R = .ok n ∧
      Cfg O R c n mu := by
  obtain ⟨b, e, hb⟩ := exists_of_spec (low_encode.low_supports.spec O R)
  rw [h, Result.ok.injEq] at e
  obtain ⟨c, h1, h2, h3, h4⟩ := hb e.symm
  have hle := low.le_np2 O.val
  obtain ⟨k1, k2, k3⟩ := high_encode.clog_round O.val (by omega)
  have hch : IsChunk O.val c.val (Nat.clog 2 O.val) := ⟨h3, by omega, k2, k3⟩
  have := hch.pos
  obtain ⟨n, e1, P, hP, hP1, hP2⟩ := exists_of_spec
    (low_encode.low_encoder_work_count.spec O R c h3 (by omega))
  refine ⟨c, n, _, e1, h1, h2, ?_, by omega, h4, hch, ?_, ⟨P, hP⟩, by omega⟩
  · omega
  · unfold formal.environment.model.schedule.low_encoder_work_count at e1
    rw [model_pow_ok O c _ hch] at e1
    simp only [Std.bind_ok] at e1
    exact e1

end
end
end commonware_cryptography.reed_solomon.production
