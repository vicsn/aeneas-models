import CommonwareCryptographyBlake3.Kernel4Round
import CommonwareCryptographyBlake3.Kernel4Model

/-! # The compression of four blocks at once is the compression of the model, in each lane

Checked; nothing here is trusted. -/

set_option maxHeartbeats 2000000

namespace Blake3.Kernel4Compress
open Aeneas Aeneas.Std Result WP
open commonware_cryptography_blake3
open Kernel4Ops Kernel4Round

/-- The kernel is seven rounds with the schedules that repeated permutation gives, and the
feed-forward. -/
theorem unroll (cv : Array Reg 8#usize) (iv : Array Reg 4#usize) (m : Array U32 64#usize)
    (a b c d : Reg) :
    simd.compress_4x_u32x4_mem SI () cv iv m a b c d = (do
      let t0 ← Array.index_usize cv 0#usize
      let t1 ← Array.index_usize cv 1#usize
      let t2 ← Array.index_usize cv 2#usize
      let t3 ← Array.index_usize cv 3#usize
      let t4 ← Array.index_usize cv 4#usize
      let t5 ← Array.index_usize cv 5#usize
      let t6 ← Array.index_usize cv 6#usize
      let t7 ← Array.index_usize cv 7#usize
      let t8 ← Array.index_usize iv 0#usize
      let t9 ← Array.index_usize iv 1#usize
      let t10 ← Array.index_usize iv 2#usize
      let t11 ← Array.index_usize iv 3#usize
      let V ← round4 0#usize 1#usize 2#usize 3#usize 4#usize 5#usize 6#usize 7#usize 8#usize 9#usize 10#usize 11#usize 12#usize 13#usize 14#usize 15#usize
        (Array.make 16#usize [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, a, b, c, d]) m
      let V ← round4 2#usize 6#usize 3#usize 10#usize 7#usize 0#usize 4#usize 13#usize 1#usize 11#usize 12#usize 5#usize 9#usize 14#usize 15#usize 8#usize V m
      let V ← round4 3#usize 4#usize 10#usize 12#usize 13#usize 2#usize 7#usize 14#usize 6#usize 5#usize 9#usize 0#usize 11#usize 15#usize 8#usize 1#usize V m
      let V ← round4 10#usize 7#usize 12#usize 9#usize 14#usize 3#usize 13#usize 15#usize 4#usize 0#usize 11#usize 2#usize 5#usize 8#usize 1#usize 6#usize V m
      let V ← round4 12#usize 13#usize 9#usize 11#usize 15#usize 10#usize 14#usize 8#usize 7#usize 2#usize 5#usize 3#usize 0#usize 1#usize 6#usize 4#usize V m
      let V ← round4 9#usize 14#usize 11#usize 5#usize 8#usize 12#usize 15#usize 1#usize 13#usize 3#usize 0#usize 10#usize 2#usize 6#usize 4#usize 7#usize V m
      let V ← round4 11#usize 15#usize 5#usize 0#usize 1#usize 9#usize 8#usize 6#usize 14#usize 10#usize 2#usize 12#usize 3#usize 4#usize 7#usize 13#usize V m
      simd.compress_4x_u32x4_mem_loop SI { start := 0#usize, «end» := 8#usize } () cv V) := by
  unfold simd.compress_4x_u32x4_mem round4
  simp only [Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]

theorem next {m : Array U32 64#usize} {l : Nat} {s s' : List Usize} {mm mm' : Array U32 16#usize}
    (h : Msg m l s mm) (hp : ∀ j < 16, mm'.val[j]! = mm.val[Kernel4Model.perm[j]!]!)
    (hs : ∀ j < 16, s'[j]! = s[Kernel4Model.perm[j]!]! ∧ Kernel4Model.perm[j]! < 16) :
    Msg m l s' mm' := by
  intro j hj
  rw [hp j hj, h _ (hs j hj).2, (hs j hj).1]

/-- One round of the kernel after the first is one turn of the loop of the model. -/
theorem turn (hr : RotateRight) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 : Usize)
    (hs : ∀ i < 16, ([s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] : List Usize)[i]!.val < 16)
    (s : List Usize) (hp : ∀ j < 16, ([s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] : List Usize)[j]! = s[Kernel4Model.perm[j]!]! ∧ Kernel4Model.perm[j]! < 16)
    (V : Array Reg 16#usize) (m : Array U32 64#usize) :
    ∃ V', round4 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 V m = ok V' ∧ ∀ l < 4, ∀ v mm (i : I32),
      0 ≤ i.val → i.val < 7 → Lane V l v → Msg m l s mm → ∃ v' mm' i', i'.val = i.val + 1 ∧
        formal.environment.model.compress_loop mm v i =
          formal.environment.model.compress_loop mm' v' i' ∧
        Lane V' l v' ∧ Msg m l [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] mm' := by
  obtain ⟨V', h, L⟩ := round hr s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 hs V m
  refine ⟨V', h, fun l hl v mm i h0 h7 hv hm => ?_⟩
  obtain ⟨mm', e, he⟩ := Kernel4Model.permute mm
  have hm' := next hm he hp
  obtain ⟨v', f, hv'⟩ := L l hl v mm' hv hm'
  obtain ⟨i', hi, hstep⟩ := Kernel4Model.step mm v i h0 h7
  exact ⟨v', mm', i', hi, by rw [hstep, e, Aeneas.Std.bind_ok, f, Aeneas.Std.bind_ok], hv', hm'⟩

/-- Every lane of the kernel is a compression of the model. -/
theorem compress4 (hr : RotateRight) (CV : Array Reg 8#usize) (iv : Array Reg 4#usize)
    (m : Array U32 64#usize) (a b c d : Reg)
    (hiv : ∀ i < 4, ∀ l < 4, iv.val[i]!.val[l]! = formal.environment.model.IV.val[i]!) :
    ∃ CV', simd.compress_4x_u32x4_mem SI () CV iv m a b c d = ok CV' ∧
      ∀ l < 4, ∀ (cv : Key) (s : Slice U8) (ctr hi : U64) (f : U32), Lane CV l cv →
        s.val.length = 64 → (∀ w < 16, m.val[w * 4 + l]! = le4 s.val (4 * w)) →
        a.val[l]! = UScalar.cast .U32 ctr → ctr >>> 32#i32 = ok hi →
        b.val[l]! = UScalar.cast .U32 hi → c.val[l]! = 64#u32 → d.val[l]! = f →
        ∃ cv', formal.environment.model.compress cv s ctr f = ok cv' ∧ Lane CV' l cv' := by
  obtain ⟨V1, e1, L1⟩ := round hr 0#usize 1#usize 2#usize 3#usize 4#usize 5#usize 6#usize 7#usize 8#usize 9#usize 10#usize 11#usize 12#usize 13#usize 14#usize 15#usize (by decide)
    (Array.make 16#usize [CV.val[0]!, CV.val[1]!, CV.val[2]!, CV.val[3]!, CV.val[4]!, CV.val[5]!, CV.val[6]!, CV.val[7]!, iv.val[0]!, iv.val[1]!, iv.val[2]!, iv.val[3]!, a, b, c, d]) m
  obtain ⟨V2, e2, L2⟩ := turn hr 2#usize 6#usize 3#usize 10#usize 7#usize 0#usize 4#usize 13#usize 1#usize 11#usize 12#usize 5#usize 9#usize 14#usize 15#usize 8#usize (by decide)
    [0#usize, 1#usize, 2#usize, 3#usize, 4#usize, 5#usize, 6#usize, 7#usize, 8#usize, 9#usize, 10#usize, 11#usize, 12#usize, 13#usize, 14#usize, 15#usize] (by decide) V1 m
  obtain ⟨V3, e3, L3⟩ := turn hr 3#usize 4#usize 10#usize 12#usize 13#usize 2#usize 7#usize 14#usize 6#usize 5#usize 9#usize 0#usize 11#usize 15#usize 8#usize 1#usize (by decide)
    [2#usize, 6#usize, 3#usize, 10#usize, 7#usize, 0#usize, 4#usize, 13#usize, 1#usize, 11#usize, 12#usize, 5#usize, 9#usize, 14#usize, 15#usize, 8#usize] (by decide) V2 m
  obtain ⟨V4, e4, L4⟩ := turn hr 10#usize 7#usize 12#usize 9#usize 14#usize 3#usize 13#usize 15#usize 4#usize 0#usize 11#usize 2#usize 5#usize 8#usize 1#usize 6#usize (by decide)
    [3#usize, 4#usize, 10#usize, 12#usize, 13#usize, 2#usize, 7#usize, 14#usize, 6#usize, 5#usize, 9#usize, 0#usize, 11#usize, 15#usize, 8#usize, 1#usize] (by decide) V3 m
  obtain ⟨V5, e5, L5⟩ := turn hr 12#usize 13#usize 9#usize 11#usize 15#usize 10#usize 14#usize 8#usize 7#usize 2#usize 5#usize 3#usize 0#usize 1#usize 6#usize 4#usize (by decide)
    [10#usize, 7#usize, 12#usize, 9#usize, 14#usize, 3#usize, 13#usize, 15#usize, 4#usize, 0#usize, 11#usize, 2#usize, 5#usize, 8#usize, 1#usize, 6#usize] (by decide) V4 m
  obtain ⟨V6, e6, L6⟩ := turn hr 9#usize 14#usize 11#usize 5#usize 8#usize 12#usize 15#usize 1#usize 13#usize 3#usize 0#usize 10#usize 2#usize 6#usize 4#usize 7#usize (by decide)
    [12#usize, 13#usize, 9#usize, 11#usize, 15#usize, 10#usize, 14#usize, 8#usize, 7#usize, 2#usize, 5#usize, 3#usize, 0#usize, 1#usize, 6#usize, 4#usize] (by decide) V5 m
  obtain ⟨V7, e7, L7⟩ := turn hr 11#usize 15#usize 5#usize 0#usize 1#usize 9#usize 8#usize 6#usize 14#usize 10#usize 2#usize 12#usize 3#usize 4#usize 7#usize 13#usize (by decide)
    [9#usize, 14#usize, 11#usize, 5#usize, 8#usize, 12#usize, 15#usize, 1#usize, 13#usize, 3#usize, 0#usize, 10#usize, 2#usize, 6#usize, 4#usize, 7#usize] (by decide) V6 m
  obtain ⟨CV', e8, L8⟩ := final V7 8 0#usize CV rfl (by decide)
  have ix : ∀ (i : Usize) (k : Nat), i.val = k → k < 8 → Array.index_usize CV i = ok CV.val[k]! :=
    fun i k h hk => h ▸ index_eq CV i (by rw [h]; exact hk)
  have iy : ∀ (i : Usize) (k : Nat), i.val = k → k < 4 → Array.index_usize iv i = ok iv.val[k]! :=
    fun i k h hk => h ▸ index_eq iv i (by rw [h]; exact hk)
  refine ⟨CV', ?_, ?_⟩
  · rw [unroll, ix 0#usize 0 rfl (by decide), Aeneas.Std.bind_ok, ix 1#usize 1 rfl (by decide), Aeneas.Std.bind_ok, ix 2#usize 2 rfl (by decide), Aeneas.Std.bind_ok, ix 3#usize 3 rfl (by decide), Aeneas.Std.bind_ok, ix 4#usize 4 rfl (by decide), Aeneas.Std.bind_ok, ix 5#usize 5 rfl (by decide), Aeneas.Std.bind_ok, ix 6#usize 6 rfl (by decide), Aeneas.Std.bind_ok, ix 7#usize 7 rfl (by decide), Aeneas.Std.bind_ok,
      iy 0#usize 0 rfl (by decide), Aeneas.Std.bind_ok, iy 1#usize 1 rfl (by decide), Aeneas.Std.bind_ok, iy 2#usize 2 rfl (by decide), Aeneas.Std.bind_ok, iy 3#usize 3 rfl (by decide), Aeneas.Std.bind_ok,
      e1, Aeneas.Std.bind_ok, e2, Aeneas.Std.bind_ok, e3, Aeneas.Std.bind_ok, e4, Aeneas.Std.bind_ok, e5, Aeneas.Std.bind_ok, e6, Aeneas.Std.bind_ok, e7, Aeneas.Std.bind_ok, e8]
  · intro l hl cv s ctr hi f hcv hs hm ha hhi hb hc hd
    obtain ⟨mm, w1, w2⟩ := Kernel4Model.words s hs
    have jx : ∀ (i : Usize) (k : Nat), i.val = k → k < 8 → Array.index_usize cv i = ok cv.val[k]! :=
      fun i k h hk => h ▸ index_eq cv i (by rw [h]; exact hk)
    have jy : ∀ (i : Usize) (k : Nat), i.val = k → k < 8 →
        Array.index_usize formal.environment.model.IV i = ok formal.environment.model.IV.val[k]! :=
      fun i k h hk => h ▸ index_eq _ i (by rw [h]; exact hk)
    have hlen : UScalar.cast .U32 (Slice.len s) = 64#u32 := by
      apply UScalar.eq_of_val_eq
      have : (Slice.len s).val = 64 := by simpa using hs
      rw [UScalar.cast_val_eq, this]; rfl
    obtain ⟨v1, f1, K1⟩ := L1 l hl (Array.make 16#usize [cv.val[0]!, cv.val[1]!, cv.val[2]!, cv.val[3]!, cv.val[4]!, cv.val[5]!, cv.val[6]!, cv.val[7]!,
      formal.environment.model.IV.val[0]!, formal.environment.model.IV.val[1]!, formal.environment.model.IV.val[2]!, formal.environment.model.IV.val[3]!,
      UScalar.cast .U32 ctr, UScalar.cast .U32 hi, 64#u32, f]) mm (by
        intro i hi
        have hi : i < 16 := hi
        interval_cases i
        · exact hcv 0 (by decide)
        · exact hcv 1 (by decide)
        · exact hcv 2 (by decide)
        · exact hcv 3 (by decide)
        · exact hcv 4 (by decide)
        · exact hcv 5 (by decide)
        · exact hcv 6 (by decide)
        · exact hcv 7 (by decide)
        · exact hiv 0 (by decide) l hl
        · exact hiv 1 (by decide) l hl
        · exact hiv 2 (by decide) l hl
        · exact hiv 3 (by decide) l hl
        · exact ha
        · exact hb
        · exact hc
        · exact hd) (by
        intro i hi
        rw [w2 i hi, ← hm i hi]
        interval_cases i <;> rfl)
    obtain ⟨v2, m2, i2, j2, f2, K2, M2⟩ := L2 l hl v1 mm 1#i32 (by decide) (by decide) K1 (by
        intro i hi
        rw [w2 i hi, ← hm i hi]
        interval_cases i <;> rfl)
    have j2 : i2.val = 2 := j2
    obtain ⟨v3, m3, i3, j3, f3, K3, M3⟩ := L3 l hl v2 m2 i2 (by omega) (by omega) K2 M2
    obtain ⟨v4, m4, i4, j4, f4, K4, M4⟩ := L4 l hl v3 m3 i3 (by omega) (by omega) K3 M3
    obtain ⟨v5, m5, i5, j5, f5, K5, M5⟩ := L5 l hl v4 m4 i4 (by omega) (by omega) K4 M4
    obtain ⟨v6, m6, i6, j6, f6, K6, M6⟩ := L6 l hl v5 m5 i5 (by omega) (by omega) K5 M5
    obtain ⟨v7, m7, i7, j7, f7, K7, M7⟩ := L7 l hl v6 m6 i6 (by omega) (by omega) K6 M6
    have f8 := Kernel4Model.stop m7 v7 i7 (by omega)
    have jv : ∀ (i : Usize) (k : Nat), i.val = k → k < 16 → Array.index_usize v7 i = ok v7.val[k]! :=
      fun i k h hk => h ▸ index_eq v7 i (by rw [h]; exact hk)
    refine ⟨Array.make 8#usize [v7.val[0]! ^^^ v7.val[8]!, v7.val[1]! ^^^ v7.val[9]!, v7.val[2]! ^^^ v7.val[10]!, v7.val[3]! ^^^ v7.val[11]!, v7.val[4]! ^^^ v7.val[12]!, v7.val[5]! ^^^ v7.val[13]!, v7.val[6]! ^^^ v7.val[14]!, v7.val[7]! ^^^ v7.val[15]!], ?_, ?_⟩
    · unfold formal.environment.model.compress
      rw [w1, Aeneas.Std.bind_ok, jx 0#usize 0 rfl (by decide), Aeneas.Std.bind_ok, jx 1#usize 1 rfl (by decide), Aeneas.Std.bind_ok, jx 2#usize 2 rfl (by decide), Aeneas.Std.bind_ok, jx 3#usize 3 rfl (by decide), Aeneas.Std.bind_ok, jx 4#usize 4 rfl (by decide), Aeneas.Std.bind_ok, jx 5#usize 5 rfl (by decide), Aeneas.Std.bind_ok, jx 6#usize 6 rfl (by decide), Aeneas.Std.bind_ok, jx 7#usize 7 rfl (by decide), Aeneas.Std.bind_ok,
        jy 0#usize 0 rfl (by decide), Aeneas.Std.bind_ok, jy 1#usize 1 rfl (by decide), Aeneas.Std.bind_ok, jy 2#usize 2 rfl (by decide), Aeneas.Std.bind_ok, jy 3#usize 3 rfl (by decide), Aeneas.Std.bind_ok]
      simp only [lift, Aeneas.Std.bind_ok]
      rw [hhi, Aeneas.Std.bind_ok, hlen, f1, Aeneas.Std.bind_ok, f2, f3, f4, f5, f6, f7, f8, Aeneas.Std.bind_ok]
      simp only [jv 0#usize 0 rfl (by decide), jv 1#usize 1 rfl (by decide), jv 2#usize 2 rfl (by decide), jv 3#usize 3 rfl (by decide), jv 4#usize 4 rfl (by decide), jv 5#usize 5 rfl (by decide), jv 6#usize 6 rfl (by decide), jv 7#usize 7 rfl (by decide), jv 8#usize 8 rfl (by decide), jv 9#usize 9 rfl (by decide), jv 10#usize 10 rfl (by decide), jv 11#usize 11 rfl (by decide), jv 12#usize 12 rfl (by decide), jv 13#usize 13 rfl (by decide), jv 14#usize 14 rfl (by decide), jv 15#usize 15 rfl (by decide), Aeneas.Std.bind_ok]
    · intro j hj
      have hj : j < 8 := hj
      rw [L8 j hj l hl, ite_eq_right (by show ¬ j < 0; omega), K7 j (by show j < 16; omega),
        K7 (j + 8) (by show j + 8 < 16; omega)]
      interval_cases j <;> rfl

end Blake3.Kernel4Compress
