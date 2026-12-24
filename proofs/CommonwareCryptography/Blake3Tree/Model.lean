import CommonwareCryptography.Blake3Tree.Compress

/-! # The tree of the model

The recursive definition of BLAKE3 returns on every input whose chunk counters fit in 64 bits, and
above one chunk it splits at the largest power of two of chunks strictly below the length. Checked;
nothing here is trusted. -/

namespace Blake3Tree.TreeModel
open Aeneas Aeneas.Std Result
open commonware_cryptography commonware_cryptography.blake3.tree.formal.environment

theorem u64_le (x : U64) : x.val ≤ U64.max := by scalar_tac

theorem sl_len_le {α : Type _} (s : Slice α) : s.val.length ≤ Usize.max := s.property

/-- The loop stops at the only power of two of chunks that is below `n` and at least half of it. -/
theorem left_len_loop (n : Usize) (k : Nat) (h1 : 2 ^ k * 1024 < n.val)
    (h2 : n.val ≤ 2 ^ k * 1024 + 2 ^ k * 1024) :
    ∀ (d j : Nat) (left : Usize), j + d = k → left.val = 2 ^ j * 1024 →
    ∃ r : Usize, model.left_len_loop n left = ok r ∧ r.val = 2 ^ k * 1024 := by
  intro d
  induction d with
  | zero =>
    intro j left hj hl
    obtain rfl : j = k := by omega
    rw [model.left_len_loop.eq_1]
    obtain ⟨i, hi, hv⟩ := of_spec (Usize.sub_spec (x := n) (y := left) (by omega))
    refine ⟨left, ?_, hl⟩
    rw [hi]
    simp only [bind_ok]
    rw [ite_eq_right]
    scalar_tac
  | succ d ih =>
    intro j left hj hl
    have hp : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hp' : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ ..
    have hn := n.hBounds
    rw [model.left_len_loop.eq_1]
    obtain ⟨i, hi, hv⟩ := of_spec (Usize.sub_spec (x := n) (y := left) (by omega))
    obtain ⟨m, hm, hmv⟩ := of_spec (Usize.mul_spec (x := left) (y := 2#usize) (by scalar_tac))
    rw [hi]
    simp only [bind_ok]
    rw [ite_eq_left (by scalar_tac), hm]
    simp only [bind_ok]
    exact ih (j + 1) m (by omega) (by rw [hmv, hl, hp']; simp; omega)

theorem left_len (n : Usize) (k : Nat) (h1 : 2 ^ k * 1024 < n.val)
    (h2 : n.val ≤ 2 ^ k * 1024 + 2 ^ k * 1024) :
    ∃ r : Usize, model.left_len n = ok r ∧ r.val = 2 ^ k * 1024 := by
  unfold model.left_len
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
    model.tree key s ctr flags root = model.chunk key s ctr flags root := by
  rw [model.tree.eq_1]
  rw [ite_eq_left (by simp [global_simps]; scalar_tac)]

theorem step (key : Key) (s : Slice U8) (l r : List U8) (ctr ctr' : U64) (flags root : U32) (k : Nat)
    (hs : s.val = l ++ r) (hl : l.length = 2 ^ k * 1024) (hr : 0 < r.length)
    (hr' : r.length ≤ 2 ^ k * 1024) (hc : ctr'.val = ctr.val + 2 ^ k) :
    model.tree key s ctr flags root = (do
      let x ← model.tree key (sl l) ctr flags 0#u32
      let y ← model.tree key (sl r) ctr' flags 0#u32
      model.parent key x y flags root) := by
  have hk : 0 < 2 ^ k := Nat.pow_pos (by omega)
  have hsl := sl_len_le s
  have hlen : s.val.length = l.length + r.length := by simp [hs]
  have hlv : (Slice.len s).val = s.val.length := by simp
  obtain ⟨left, hle, hlev⟩ := left_len (Slice.len s) k (by omega) (by omega)
  rw [model.tree.eq_1]
  rw [ite_eq_right (by simp only [global_simps]; scalar_tac)]
  simp only [hle, bind_ok, Slice.index_SliceIndexRangeToUsizeSliceInst]
  have e1 : core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := left } s = ok (sl l) := by
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index
    rw [ite_eq_left (by simp; omega)]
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
  obtain ⟨i2, h2, h2v⟩ := of_spec (Usize.div_spec left (y := model.CHUNK) (by simp [global_simps]))
  have h2v' : i2.val = 2 ^ k := by rw [h2v, ← hq]; simp [global_simps]
  have hcast : (UScalar.cast .U64 i2).val = 2 ^ k := by
    rw [UScalar.cast_val_eq, h2v']
    apply Nat.mod_eq_of_lt
    have := ctr'.hBounds
    omega
  obtain ⟨i4, h4, h4v⟩ := of_spec (U64.add_spec (x := ctr) (y := UScalar.cast .U64 i2)
    (by rw [hcast, ← hc]; exact u64_le _))
  obtain rfl : i4 = ctr' := UScalar.eq_of_val_eq (by rw [h4v, hcast, hc])
  simp only [e1, e2, h2, lift, h4, bind_ok]

theorem returns (key : Key) (flags : U32) :
    ∀ (n : Nat) (s : Slice U8) (ctr : U64) (root : U32), s.val.length = n →
    ctr.val + n / 1024 + 1 ≤ U64.max →
    ∃ v, model.tree key s ctr flags root = ok v := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s ctr root hn hc
    by_cases h : n ≤ 1024
    · rw [leaf _ _ _ _ _ (by omega)]
      exact TreeCompress.chunk_total ..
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
      simp only [bind_ok]
      exact TreeCompress.parent_total ..

/-! ## The values that the specification names -/

theorem ctr_val (a : Nat) (h : a ≤ U64.max) : (⟨BitVec.ofNat _ a⟩ : U64).val = a := by
  have h' : a < 2 ^ 64 := by scalar_tac
  show (BitVec.ofNat 64 a).toNat = a
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h'

theorem usize_u64 : Usize.max ≤ U64.max := by
  have := Usize.bounds_eq; scalar_tac

/-- The tree of the model on a slice whose first chunk is number `a`. -/
theorem tree_eq (s : Slice U8) (c : U64) (a : Nat) (root : U32) (hc : c.val = a)
    (h : a + s.val.length / 1024 + 1 ≤ U64.max) :
    model.tree model.IV s c 0#u32 root = ok (treeV s.val a root) := by
  obtain rfl : c = ⟨BitVec.ofNat _ a⟩ := UScalar.eq_of_val_eq (by rw [ctr_val a (by omega), hc])
  have := eq_ok_valOf (returns model.IV 0#u32 _ s ⟨BitVec.ofNat _ a⟩ root rfl
    (by rw [ctr_val a (by omega)]; exact h))
  simpa [treeV] using this

theorem parent_eq (l r : Cv) (root : U32) :
    model.parent model.IV l r 0#u32 root = ok (parentV l r root) :=
  eq_ok_valOf (TreeCompress.parent_total ..)

theorem node (l r : List U8) (a k : Nat) (root : U32) (hl : l.length = 2 ^ k * 1024)
    (hr : 0 < r.length) (hr' : r.length ≤ 2 ^ k * 1024) (hm : (l ++ r).length ≤ Usize.max)
    (hc : a + (l ++ r).length / 1024 + 1 ≤ U64.max) :
    treeV (l ++ r) a root = parentV (treeV l a 0#u32) (treeV r (a + 2 ^ k) 0#u32) root := by
  have hs := sl_val _ hm
  have hlen : (l ++ r).length = l.length + r.length := by simp
  have hk : 2 ^ k ≤ (l ++ r).length / 1024 := by omega
  have e := step model.IV (sl (l ++ r)) l r ⟨BitVec.ofNat _ a⟩ ⟨BitVec.ofNat _ (a + 2 ^ k)⟩ 0#u32
    root k hs hl hr hr' (by rw [ctr_val _ (by omega), ctr_val _ (by omega)])
  rw [tree_eq _ _ a root (ctr_val _ (by omega)) (by rw [hs]; exact hc),
    tree_eq _ _ a _ (ctr_val _ (by omega)) (by rw [sl_val _ (by omega)]; omega),
    tree_eq _ _ (a + 2 ^ k) _ (ctr_val _ (by omega)) (by rw [sl_val _ (by omega)]; omega)] at e
  simp only [bind_ok, parent_eq, Result.ok.injEq] at e
  rw [hs, sl_val _ (by omega), sl_val _ (by omega)] at e
  exact e

end Blake3Tree.TreeModel

namespace Blake3Tree
open Aeneas Aeneas.Std

theorem hashTotal : HashTotal := by
  intro s
  unfold commonware_cryptography.blake3.tree.formal.environment.model.hash
  have h1 := TreeModel.sl_len_le s
  have h2 := TreeModel.usize_u64
  have h3 : 1024 ≤ U64.max := by scalar_tac
  rw [TreeModel.tree_eq s 0#u64 0 _ (by simp) (by omega)]
  simp [hashV, global_simps]

end Blake3Tree
