module
public import CommonwareCryptography.ReedSolomon.Production.Tables
public import CommonwareCryptography.ReedSolomon.Chunk

/-! # Multiplication

The claims `mul_is_polynomial_mul` and `scalar_mul_is_elementwise` of
`cryptography/src/reed_solomon/formal/claims.rs`: production's `mul` on its public tables, and
`Scalar`'s `Engine::mul` on slices of chunks (`scalar_mul.spec`). Checked; nothing here is
trusted. -/

namespace commonware_cryptography.reed_solomon.production
open Aeneas Aeneas.Std LawfulCheck
open commonware_cryptography.reed_solomon.bits commonware_cryptography.reed_solomon.reference
open commonware_cryptography.reed_solomon.tables commonware_cryptography.reed_solomon.field
open commonware_cryptography.reed_solomon.scalar commonware_cryptography.reed_solomon.chunk
open commonware_cryptography.reed_solomon.skew
open engine.engine_scalar.Scalar.Insts
@[expose] public section

theorem mul_is_polynomial_mul_true (input : formal.claims.inputs.MulIsPolynomialMul) :
    formal.claims.mul_is_polynomial_mul input = RustM.ok true := by
  obtain ⟨a, log_m⟩ := input
  apply ok_true
  unfold formal.claims.mul_is_polynomial_mul
  simp only []
  step with get_exp_log.spec as ⟨tables, tables_post⟩
  step*
  simp only [decide_eq_true_eq]
  apply UScalar.eq_of_val_eq
  have hi : i.val = log_m.val := by rw [i_post]; simp
  rw [i1_post, product_post, toPoly_fmul, i4_post, i2_post, i3_post, m_post, get_eq, hi,
    tables_post.exp_pw _ (u16_lt _), pmul_pw _ _ (toPoly_lt _)]

/-- Byte `k` of a slice, as a number. -/
def bget (s : Slice Std.U8) (k : Nat) : Nat := (s.val[k]!).val

theorem bget_index (s : Slice Std.U8) (i : Std.Usize) (h : i.val < s.val.length) :
    (s.val[i.val]).val = bget s i.val := by
  simp [bget, List.getElem?_eq_getElem h]

theorem bget_set (s : Slice Std.U8) (i : Std.Usize) (x : Std.U8) (k : Nat)
    (hi : i.val < s.val.length) : bget (s.set i x) k = if k = i.val then x.val else bget s k := by
  unfold bget
  by_cases h : k = i.val
  · subst h; simp [hi]
  · simp [h]

theorem u8_from_eq (x : Std.U8) :
    core.convert.num.FromUsizeU8.from x = UScalar.cast .Usize x := rfl

/-- The two halves of a chunk hold the elements below `i` multiplied and the others as in `x0`. -/
def Halves (x0 : Chunk) (n i : Nat) (lo hi : Slice Std.U8) : Prop :=
  lo.val.length = 32 ∧ hi.val.length = 32 ∧
  (∀ k < i, bget lo k + 256 * bget hi k = fmul (elem x0 k) n) ∧
  ∀ k, i ≤ k → k < 32 → bget lo k = byte x0 k ∧ bget hi k = byte x0 (k + 32)

theorem scalar_mul_loop0_loop0.spec (tb : Slice Std.U8 → Chunk)
    (sb : Slice Std.U8 × Slice Std.U8 → Slice Std.U8)
    (hback : ∀ lo hi : Slice Std.U8, lo.val.length = 32 → hi.val.length = 32 →
      (tb (sb (lo, hi))).val = lo.val ++ hi.val)
    (iter : core.ops.range.Range Std.Usize) (lut : Lut) (lo hi : Slice Std.U8) (x0 : Chunk)
    (n : Nat) (hl : LutSpec lut n) (he : iter.end.val = 32) (hle : iter.start.val ≤ 32)
    (hinv : Halves x0 n iter.start.val lo hi) :
    Commonware_cryptographyReed_solomonEngineEngine.mul_loop0_loop0 tb sb iter lut lo hi ⦃ r =>
      ∀ k < 32, elem r k = fmul (elem x0 k) n ⦄ := by
  unfold Commonware_cryptographyReed_solomonEngineEngine.mul_loop0_loop0
  obtain ⟨l1, l2, hdone, htodo⟩ := hinv
  step as ⟨o, iter1, ho, hend⟩
  by_cases hlt' : iter.start.val < iter.end.val
  · simp only [hlt', ite_true] at ho
    obtain ⟨rfl, h1⟩ := ho
    have hlt : iter.start.val < 32 := by omega
    generalize hie : iter.start = i at *
    simp only []
    step as ⟨b0, hb0⟩
    step as ⟨b1, hb1⟩
    obtain ⟨prod, hp, hprod⟩ := exists_of_spec (mul16.spec lut b0 b1 n hl)
    have hprod' : prod.val = fmul (elem x0 i.val) n := by
      rw [hprod, hb0, hb1, bget_index _ _ (by omega), bget_index _ _ (by omega),
        (htodo i.val (Nat.le_refl _) hlt).1, (htodo i.val (Nat.le_refl _) hlt).2]
      rfl
    have hrec : Std.bind (formal.environment.model.tables.mul16 lut b0 b1) (fun prod => do
        let i15 ← lift (UScalar.cast .U8 prod)
        let x_lo1 ← Slice.update lo i i15
        let i16 ← prod >>> 8#i32
        let i17 ← lift (UScalar.cast .U8 i16)
        let x_hi1 ← Slice.update hi i i17
        Commonware_cryptographyReed_solomonEngineEngine.mul_loop0_loop0 tb sb iter1 lut x_lo1
          x_hi1) ⦃ r => ∀ k < 32, elem r k = fmul (elem x0 k) n ⦄ := by
      rw [hp, bind_ok]
      step as ⟨i15, h15⟩
      step as ⟨lo1, hlo1⟩
      step as ⟨i16, h16⟩
      step as ⟨i17, h17⟩
      step as ⟨hi1, hhi1⟩
      obtain ⟨b5, b8⟩ := split_bytes prod i15 i17 i16 h15 h16 h17
      refine scalar_mul_loop0_loop0.spec tb sb hback iter1 lut lo1 hi1 x0 n hl (by rw [hend, he])
        (by omega) ⟨by rw [hlo1]; simpa using l1, by rw [hhi1]; simpa using l2, ?_, ?_⟩
      · intro k hk
        rw [hlo1, hhi1, bget_set _ _ _ _ (by omega), bget_set _ _ _ _ (by omega)]
        by_cases hki : k = i.val
        · simp only [hki, ite_true]
          rw [b5, b8, ← hprod']
          omega
        · simp only [hki, ite_false]
          exact hdone k (by omega)
      · intro k hk1 hk2
        rw [hlo1, hhi1, bget_set _ _ _ _ (by omega), bget_set _ _ _ _ (by omega)]
        simp only [show ¬ k = i.val by omega, ite_false]
        exact htodo k (by omega) hk2
    have m0 : (0#usize : Std.Usize) < 4#usize := by decide
    have m1 : (1#usize : Std.Usize) < 4#usize := by decide
    have m2 : (2#usize : Std.Usize) < 4#usize := by decide
    have m3 : (3#usize : Std.Usize) < 4#usize := by decide
    simpa only [formal.environment.model.tables.mul16, Std.bind_assoc, massert, m0, m1, m2, m3,
      ite_true, bind_ok, u8_from_eq, lift] using hrec
  · simp only [hlt', ite_false] at ho
    obtain ⟨rfl, _⟩ := ho
    simp only [WP.spec_ok]
    have hv := hback lo hi l1 l2
    intro k hk
    have e1 : (lo.val ++ hi.val)[k]! = lo.val[k]! := by
      rw [getElem!_pos _ k (by simp; omega), getElem!_pos lo.val k (by omega),
        List.getElem_append_left (by omega)]
    have e2 : (lo.val ++ hi.val)[k + 32]! = hi.val[k]! := by
      rw [getElem!_pos _ (k + 32) (by simp; omega), getElem!_pos hi.val k (by omega),
        List.getElem_append_right (by omega)]
      congr 1
      omega
    rw [← hdone k (by omega)]
    unfold elem byte bget
    rw [hv, e1, e2]
termination_by 32 - iter.start.val
decreasing_by all_goals (simp_all; omega)

/-- Every element of `r` is the element of `x0` times the element with logarithm `n`. -/
abbrev MulChunk (x0 : Chunk) (n : Nat) (r : Chunk) : Prop :=
  ∀ k < 32, elem r k = fmul (elem x0 k) n

theorem scalar_mul_loop0.spec (a : Slice Chunk) (lut : Lut) (n : Nat) (hl : LutSpec lut n)
    (it : IterMut Chunk) (back : IterMut Chunk → IterMut Chunk)
    (h : Writes a (fun j x => MulChunk a.val[j]! n x) it back) :
    Commonware_cryptographyReed_solomonEngineEngine.mul_loop0 it back lut ⦃ r =>
      Filled a (fun j x => MulChunk a.val[j]! n x) r.slice ⦄ := by
  unfold Commonware_cryptographyReed_solomonEngineEngine.mul_loop0
  step with next_mut.spec h as ⟨o, it1, nb, ho⟩
  cases o with
  | none =>
    obtain ⟨h1, rfl, h3⟩ := ho
    simp only [WP.spec_ok, h3]
    exact h.done h1
  | some x =>
    obtain ⟨h1, hx, h3, h4⟩ := ho
    simp only [engine.SHARD_CHUNK_BYTES, lift, Array.to_slice_mut, bind_ok]
    have hxl : x.val.length = 64 := x.property
    step as ⟨i, hi⟩
    have hi32 : i.val = 32 := by simpa using hi
    step as ⟨lo, hi', sb, p1, p2, p3, p4, psb⟩
    simp only [Slice.length, to_slice_val] at p1 p2 p3 p4 psb
    have l1 : lo.val.length = 32 := by rw [p1, hi32]
    have l2 : hi'.val.length = 32 := by rw [p2, hxl, hi32]
    step with scalar_mul_loop0_loop0.spec (Array.from_slice x) sb (by
        intro u v hu hv
        have := (psb u v (by rw [hu, hi32]) (by rw [hv, hxl, hi32])).1
        rw [from_slice_val _ _ (by rw [this]; simp [hu, hv]), this])
      { start := 0#usize, «end» := i } lut lo hi' x n hl hi32 (by simp)
      ⟨l1, l2, fun k hk => absurd hk (Nat.not_lt_zero k), fun k _ hk => by
        unfold bget byte
        rw [p3, p4, hi32]
        constructor
        · rw [getElem!_pos _ k (by simp; omega), getElem!_pos x.val k (by omega),
            List.getElem_take]
        · rw [getElem!_pos _ k (by simp; omega), getElem!_pos x.val (k + 32) (by omega),
            List.getElem_drop]
          congr 2
          omega⟩ as ⟨y, hy⟩
    exact scalar_mul_loop0.spec a lut n hl it1 _ (h4 y (by rw [← hx]; exact hy))
termination_by a.val.length - it.i
decreasing_by omega

/-- `Engine::mul` of `Scalar` on chunks: every element of every chunk is multiplied. -/
theorem scalar_mul.spec (s : engine.engine_scalar.Scalar) (log_m : Std.U16) (lut : Lut)
    (hs : Array.index_usize s.mul16 (UScalar.cast .Usize log_m) = .ok lut)
    (hl : LutSpec lut log_m.val) (x : Slice Chunk) :
    Commonware_cryptographyReed_solomonEngineEngine.mul s x log_m ⦃ r =>
      r.val.length = x.val.length ∧
      ∀ c < x.val.length, ∀ k < 32, elem r.val[c]! k = fmul (elem x.val[c]! k) log_m.val ⦄ := by
  unfold Commonware_cryptographyReed_solomonEngineEngine.mul
  simp only [lift, bind_ok, hs, core.slice.Slice.iter_mut]
  step with scalar_mul_loop0.spec x lut log_m.val hl _ _ (Writes.init _ _) as ⟨b, hb⟩
  exact ⟨hb.1, hb.2⟩

theorem scalar_mul_is_elementwise_true (input : formal.claims.inputs.ScalarMulIsElementwise) :
    formal.claims.scalar_mul_is_elementwise input = RustM.ok true := by
  obtain ⟨chunks, log_m, c, i⟩ := input
  apply ok_true
  unfold formal.claims.scalar_mul_is_elementwise
  obtain ⟨t, skew, mul16, T⟩ := prod_tables
  obtain ⟨lut, _, hlut, _, hspec⟩ := T.lut log_m
  simp only [engine.SHARD_CHUNK_BYTES]
  split
  · simp
  · rename_i hc
    have hc' : c.val < chunks.val.length := by scalar_tac
    step as ⟨i1, hi1⟩
    have h32 : i1.val = 32 := by simpa using hi1
    split
    · simp
    · rename_i hi
      have hi' : i.val < 32 := by scalar_tac
      have hclone : alloc.vec.CloneVec.clone (core.clone.CloneArray 64#usize core.clone.CloneU8)
          chunks = .ok chunks :=
        clone.vec_clone_eq _ (fun a => clone_array_eq _ (fun _ => rfl) a) chunks
      simp only [T.exp_log, T.scalar_new, hclone, bind_ok, alloc.vec.Vec.deref_mut, lift]
      step with scalar_mul.spec { mul16, skew } log_m lut hlut hspec chunks.slice as ⟨r, hr1, hr2⟩
      have hrl : c.val < ({ slice := r } : alloc.vec.Vec Chunk).length := by
        show c.val < r.val.length
        rw [hr1]
        exact hc'
      step as ⟨a, ha⟩
      step as ⟨e1, he1⟩
      step as ⟨a1, ha1⟩
      step as ⟨e2, he2⟩
      step with mul.spec e2 log_m t.exp t.log T.table as ⟨e3, he3⟩
      simp only [decide_eq_true_eq]
      apply UScalar.eq_of_val_eq
      have h := hr2 c.val hc' i.val hi'
      rw [getElem!_pos r.val c.val (by rw [hr1]; exact hc'),
        getElem!_pos chunks.slice.val c.val hc'] at h
      rw [he1, he3, he2, ha, ha1]
      exact h

end
end commonware_cryptography.reed_solomon.production
