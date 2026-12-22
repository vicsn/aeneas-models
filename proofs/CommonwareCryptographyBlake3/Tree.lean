import CommonwareCryptographyBlake3.Spec

/-! # The tree of the model

The recursive definition of BLAKE3 returns on every input whose chunk counters fit in 64 bits. It is
a leaf up to one chunk, and otherwise splits at the largest power of two of chunks strictly below
the length. Checked; nothing here is trusted. -/

namespace Blake3.Tree
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
open commonware_cryptography_blake3

theorem eq_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem usize_eq {a b : Usize} (h : a.val = b.val) : a = b := UScalar.eq_of_val_eq h

theorem u64_le (x : U64) : x.val ≤ U64.max := by scalar_tac

theorem sl_len_le {α : Type _} (s : Slice α) : s.val.length ≤ Usize.max := s.property

/-- The loop stops at the only power of two of chunks that is below `n` and at least half of it. -/
theorem left_len_loop (n : Usize) (k : Nat) (h1 : 2 ^ k * 1024 < n.val)
    (h2 : n.val ≤ 2 ^ k * 1024 + 2 ^ k * 1024) :
    ∀ (d j : Nat) (left : Usize), j + d = k → left.val = 2 ^ j * 1024 →
    ∃ r : Usize, formal.environment.model.left_len_loop n left = ok r ∧ r.val = 2 ^ k * 1024 := by
  intro d
  induction d with
  | zero =>
    intro j left hj hl
    obtain rfl : j = k := by omega
    rw [formal.environment.model.left_len_loop.eq_1]
    obtain ⟨i, hi, hv⟩ := eq_of_spec (Usize.sub_spec (x := n) (y := left) (by omega))
    refine ⟨left, ?_, hl⟩
    rw [hi]
    simp only [bind_tc_ok, bind_ok]
    rw [ite_eq_right]
    scalar_tac
  | succ d ih =>
    intro j left hj hl
    have hp : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hp' : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ ..
    have hn := n.hBounds
    rw [formal.environment.model.left_len_loop.eq_1]
    obtain ⟨i, hi, hv⟩ := eq_of_spec (Usize.sub_spec (x := n) (y := left) (by omega))
    obtain ⟨m, hm, hmv⟩ := eq_of_spec (Usize.mul_spec (x := left) (y := 2#usize) (by scalar_tac))
    rw [hi]
    simp only [bind_tc_ok, bind_ok]
    rw [ite_eq_left (by scalar_tac), hm]
    simp only [bind_tc_ok, bind_ok]
    exact ih (j + 1) m (by omega) (by rw [hmv, hl, hp']; simp; omega)

theorem left_len (n : Usize) (k : Nat) (h1 : 2 ^ k * 1024 < n.val)
    (h2 : n.val ≤ 2 ^ k * 1024 + 2 ^ k * 1024) :
    ∃ r : Usize, formal.environment.model.left_len n = ok r ∧ r.val = 2 ^ k * 1024 := by
  unfold formal.environment.model.left_len
  exact left_len_loop n k h1 h2 k 0 _ (by omega) (by simp [global_simps])

theorem exists_split (n : Nat) (h : 1024 < n) :
    ∃ k, 2 ^ k * 1024 < n ∧ n ≤ 2 ^ k * 1024 + 2 ^ k * 1024 := by
  refine ⟨Nat.log2 ((n - 1) / 1024), ?_, ?_⟩
  · have := Nat.log2_self_le (n := (n - 1) / 1024) (by omega)
    omega
  · have := Nat.lt_log2_self (n := (n - 1) / 1024)
    rw [Nat.pow_succ] at this
    omega

theorem leaf (key : Key) (s : Slice U8) (ctr : U64) (flags root : U32) (h : s.val.length ≤ 1024) :
    formal.environment.model.tree key s ctr flags root =
      formal.environment.model.chunk key s ctr flags root := by
  rw [formal.environment.model.tree.eq_1]
  rw [ite_eq_left (by simp [global_simps]; scalar_tac)]

theorem step (key : Key) (s : Slice U8) (l r : List U8) (ctr ctr' : U64) (flags root : U32) (k : Nat)
    (hs : s.val = l ++ r) (hl : l.length = 2 ^ k * 1024) (hr : 0 < r.length)
    (hr' : r.length ≤ 2 ^ k * 1024) (hc : ctr'.val = ctr.val + 2 ^ k) :
    formal.environment.model.tree key s ctr flags root = (do
      let x ← formal.environment.model.tree key (sl l) ctr flags 0#u32
      let y ← formal.environment.model.tree key (sl r) ctr' flags 0#u32
      formal.environment.model.parent key x y flags root) := by
  have hk : 0 < 2 ^ k := Nat.pow_pos (by omega)
  have hsl := sl_len_le s
  have hlen : s.val.length = l.length + r.length := by simp [hs]
  have hlv : (Slice.len s).val = s.val.length := by simp
  obtain ⟨left, hle, hlev⟩ := left_len (Slice.len s) k (by omega) (by omega)
  rw [formal.environment.model.tree.eq_1]
  rw [ite_eq_right (by simp only [global_simps]; scalar_tac)]
  simp only [hle, bind_tc_ok, bind_ok, Slice.index_SliceIndexRangeToUsizeSliceInst]
  have e1 : core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := left } s = ok (sl l) := by
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index
    rw [ite_eq_left (by simp only [UScalar.le_equiv]; simp; omega)]
    congr 1
    apply Slice.ext
    rw [sl_val _ (by omega)]
    simp [List.slice, hs, hlev, ← hl]
  have e2 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) s
      { start := left } = ok (sl r) := by
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index]
    rw [ite_eq_left (by simp; omega)]
    congr 1
    apply Slice.ext
    rw [sl_val _ (by omega)]
    simp [hs, hlev, ← hl]
  have hq : left.val / 1024 = 2 ^ k := by omega
  obtain ⟨i2, h2, h2v⟩ := eq_of_spec (Usize.div_spec left (y := formal.environment.model.CHUNK)
    (by simp [global_simps]))
  have h2v' : i2.val = 2 ^ k := by rw [h2v, ← hq]; simp [global_simps]
  have hcast : (UScalar.cast .U64 i2).val = 2 ^ k := by
    rw [UScalar.cast_val_eq, h2v']
    apply Nat.mod_eq_of_lt
    have := ctr'.hBounds
    omega
  obtain ⟨i4, h4, h4v⟩ := eq_of_spec (U64.add_spec (x := ctr) (y := UScalar.cast .U64 i2)
    (by rw [hcast, ← hc]; exact u64_le _))
  obtain rfl : i4 = ctr' := UScalar.eq_of_val_eq (by rw [h4v, hcast, hc])
  simp only [e1, e2, h2, lift, h4, bind_tc_ok, bind_ok]

theorem returns (hch : ChunkSpec) (hp : ParentSpec) (key : Key) (flags : U32) :
    ∀ (n : Nat) (s : Slice U8) (ctr : U64) (root : U32), s.val.length = n →
    ctr.val + n / 1024 + 1 ≤ U64.max →
    ∃ v, formal.environment.model.tree key s ctr flags root = ok v := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s ctr root hn hc
    by_cases h : n ≤ 1024
    · exact ⟨_, by rw [leaf _ _ _ _ _ (by omega), hch.total _ _ _ _ _ (by omega)]⟩
    · obtain ⟨k, h1, h2⟩ := exists_split n (by omega)
      have hk : 0 < 2 ^ k := Nat.pow_pos (by omega)
      have hsl := sl_len_le s
      have hc' : ctr.val + 2 ^ k < 2 ^ 64 := by scalar_tac
      have hl : (s.val.take (2 ^ k * 1024)).length = 2 ^ k * 1024 := by simp; omega
      have hr : (s.val.drop (2 ^ k * 1024)).length = n - 2 ^ k * 1024 := by simp; omega
      let ctr' : U64 := U64.ofNat (ctr.val + 2 ^ k) (by scalar_tac)
      have hcv : ctr'.val = ctr.val + 2 ^ k := by simp [ctr']
      obtain ⟨x, hx⟩ := ih (2 ^ k * 1024) h1 (sl (s.val.take (2 ^ k * 1024))) ctr 0#u32
        (by rw [sl_val _ (by omega), hl]) (by omega)
      obtain ⟨y, hy⟩ := ih (n - 2 ^ k * 1024) (by omega) (sl (s.val.drop (2 ^ k * 1024))) ctr' 0#u32
        (by rw [sl_val _ (by omega), hr]) (by omega)
      rw [step key s _ _ ctr ctr' flags root k (List.take_append_drop (2 ^ k * 1024) s.val).symm hl
        (by omega) (by omega) hcv, hx, hy]
      exact ⟨_, by simp only [bind_tc_ok, bind_ok]; exact hp.total ..⟩

end Blake3.Tree

namespace Blake3
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
open commonware_cryptography_blake3

theorem treeSpec (hch : ChunkSpec) (hp : ParentSpec) : TreeSpec where
  total key s ctr flags root h := by
    have := eq_ok_valOf (Tree.returns hch hp key flags _ s ctr root rfl h)
    simpa [treeV] using this
  leaf key l ctr flags root h := by
    have hl : (sl l).val.length ≤ 1024 := by rw [sl_val _ (by scalar_tac)]; exact h
    simp only [treeV, chunkV, Tree.leaf key (sl l) ctr flags root hl]
  node key l r ctr ctr' flags root k hl hr hr' hm hc hb := by
    have hs := sl_val _ hm
    have hlen : (l ++ r).length = l.length + r.length := by simp
    obtain ⟨x, hx⟩ := Tree.returns hch hp key flags _ (sl l) ctr 0#u32 rfl
      (by rw [sl_val _ (by omega)]; omega)
    obtain ⟨y, hy⟩ := Tree.returns hch hp key flags _ (sl r) ctr' 0#u32 rfl
      (by rw [sl_val _ (by omega)]; omega)
    unfold treeV
    rw [Tree.step key _ l r ctr ctr' flags root k hs hl hr hr' hc, hx, hy]
    simp only [bind_tc_ok, bind_ok, hp.total, valOf_ok]

end Blake3
