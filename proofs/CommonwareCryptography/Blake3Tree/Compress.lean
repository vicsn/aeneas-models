import CommonwareCryptography.Blake3Tree.Spec

/-! # The leaves and inner nodes of the model return

The compression function of the model returns on every block of at most 64 bytes, and so do the
functions that hash a chunk and merge two chaining values. The proofs about splitting trees need no
more of them. Checked; nothing here is trusted. -/

namespace Blake3Tree.TreeCompress
open Aeneas Aeneas.Std Result WP
open commonware_cryptography commonware_cryptography.blake3.tree.formal.environment

theorem exists_ok {α : Type _} {x : Result α} (h : x ⦃ _ => True ⦄) : ∃ v, x = ok v := by
  obtain ⟨v, h, _⟩ := of_spec h; exact ⟨v, h⟩

@[local step]
theorem g_spec (v : Array U32 16#usize) (a b c d : Usize) (x y : U32) (ha : a.val < 16)
    (hb : b.val < 16) (hc : c.val < 16) (hd : d.val < 16) :
    model.g v a b c d x y ⦃ _ => True ⦄ := by
  unfold model.g; step*

@[local step]
theorem round_spec (v m : Array U32 16#usize) : model.round v m ⦃ _ => True ⦄ := by
  unfold model.round; step*

theorem perm_lt (i : Nat) (h : i < model.PERMUTATION.val.length) :
    (model.PERMUTATION.val[i]).val < 16 := by
  have h2 : ∀ x ∈ model.PERMUTATION.val, x.val < 16 := by
    unfold model.PERMUTATION
    simp [Array.make]
  exact h2 _ (List.getElem_mem h)

theorem permute_loop (m : Array U32 16#usize) (n : Nat) : ∀ (next : Array U32 16#usize) (i : Usize),
    16 - i.val = n → model.permute_loop m next i ⦃ _ => True ⦄ := by
  induction n with
  | zero =>
    intro next i h
    rw [model.permute_loop, ite_eq_right (by scalar_tac)]; simp
  | succ n ih =>
    intro next i h
    rw [model.permute_loop, ite_eq_left (by scalar_tac)]
    apply spec_bind (Array.index_usize_spec model.PERMUTATION i (by simp; scalar_tac))
    intro j hj
    have hj' : j.val < 16 := by rw [hj]; exact perm_lt _ _
    step*
    all_goals scalar_tac

@[local step]
theorem permute_spec (m : Array U32 16#usize) : model.permute m ⦃ _ => True ⦄ :=
  permute_loop m _ _ _ rfl

theorem words_loop0 (s : Slice U8) (hs : s.val.length ≤ 64) (n : Nat) : 
    ∀ (b : Array U8 64#usize) (i : Usize),
    s.val.length - i.val = n → model.words_loop0 s b i ⦃ _ => True ⦄ := by
  induction n with
  | zero =>
    intro b i h
    rw [model.words_loop0]
    rw [ite_eq_right (by scalar_tac)]; simp
  | succ n ih =>
    intro b i h
    rw [model.words_loop0]
    rw [ite_eq_left (by scalar_tac)]
    step*
    all_goals scalar_tac

theorem words_loop1 (b : Array U8 64#usize) (n : Nat) : ∀ (w : Array U32 16#usize) (i : Usize),
    16 - i.val = n → model.words_loop1 b w i ⦃ _ => True ⦄ := by
  induction n with
  | zero =>
    intro w i h
    rw [model.words_loop1, ite_eq_right (by scalar_tac)]; simp
  | succ n ih =>
    intro w i h
    rw [model.words_loop1, ite_eq_left (by scalar_tac)]
    step*
    all_goals scalar_tac

@[local step]
theorem words_spec (s : Slice U8) (hs : s.val.length ≤ 64) : model.words s ⦃ _ => True ⦄ := by
  unfold model.words
  exact spec_bind (words_loop0 s hs _ _ _ rfl) fun b _ => words_loop1 b _ _ _ rfl

theorem compress_loop (n : Nat) : ∀ (m v : Array U32 16#usize) (i : I32), 0 ≤ i.val →
    (7 - i.val).toNat = n → model.compress_loop m v i ⦃ _ => True ⦄ := by
  induction n with
  | zero =>
    intro m v i h0 h
    rw [model.compress_loop, ite_eq_right (by scalar_tac)]; simp
  | succ n ih =>
    intro m v i h0 h
    rw [model.compress_loop, ite_eq_left (by scalar_tac)]
    step*
    all_goals scalar_tac

@[local step]
theorem compress_loop_spec (m v : Array U32 16#usize) :
    model.compress_loop m v 1#i32 ⦃ _ => True ⦄ := compress_loop _ _ _ _ (by simp) rfl

@[local step]
theorem compress_spec (cv : Key) (s : Slice U8) (ctr : U64) (flags : U32)
    (hs : s.val.length ≤ 64) : model.compress cv s ctr flags ⦃ _ => True ⦄ := by
  unfold model.compress; step*

theorem cv_loop (cv : Key) (n : Nat) : ∀ (b : Cv) (i : Usize), 8 - i.val = n →
    model.cv_bytes_loop cv b i ⦃ _ => True ⦄ := by
  induction n with
  | zero =>
    intro b i h
    rw [model.cv_bytes_loop, ite_eq_right (by scalar_tac)]; simp
  | succ n ih =>
    intro b i h
    rw [model.cv_bytes_loop, ite_eq_left (by scalar_tac)]
    step*
    all_goals scalar_tac

@[local step]
theorem cv_bytes_spec (cv : Key) : model.cv_bytes cv ⦃ _ => True ⦄ := cv_loop cv _ _ _ rfl

theorem parent_loop (l r : Cv) (n : Nat) : ∀ (b : Array U8 64#usize) (i : Usize), 32 - i.val = n →
    model.parent_loop l r b i ⦃ _ => True ⦄ := by
  induction n with
  | zero =>
    intro b i h
    rw [model.parent_loop, ite_eq_right (by scalar_tac)]; simp
  | succ n ih =>
    intro b i h
    rw [model.parent_loop, ite_eq_left (by scalar_tac)]
    step*
    all_goals scalar_tac

theorem chunk_loop (s : Slice U8) (ctr : U64) (flags : U32) (n : Nat) :
    ∀ (cv : Key) (i : Usize) (start : U32), i.val ≤ s.val.length → s.val.length - i.val ≤ n →
      model.chunk_loop s ctr flags cv i start ⦃ (_, i', _) =>
        i'.val ≤ s.val.length ∧ s.val.length - i'.val ≤ 64 ⦄ := by
  induction n with
  | zero =>
    intro cv i start hi hn
    rw [model.chunk_loop]
    step as ⟨d, hd⟩
    rw [ite_eq_right (by simp only [global_simps]; scalar_tac)]
    simp only [spec_ok]
    exact ⟨hi, by omega⟩
  | succ n ih =>
    intro cv i start hi hn
    rw [model.chunk_loop]
    step as ⟨d, hd⟩
    split
    · rename_i h
      have h64 : 64 < s.val.length - i.val := by simp only [global_simps] at h; scalar_tac
      step as ⟨i2, hi2⟩
      have hi2' : i2.val = i.val + 64 := by simp only [global_simps] at hi2; scalar_tac
      step as ⟨b, hb⟩
      have hbl : b.val.length ≤ 64 := by simp [hb, List.slice, hi2']
      step*
      all_goals omega
    · rename_i h
      simp only [spec_ok]
      exact ⟨hi, by simp only [global_simps] at h; scalar_tac⟩

/-- A leaf of the model returns. -/
theorem chunk_total (key : Key) (s : Slice U8) (ctr : U64) (flags root : U32) :
    ∃ v, model.chunk key s ctr flags root = ok v := by
  apply exists_ok
  unfold model.chunk
  apply spec_bind (chunk_loop s ctr flags _ key 0#usize _ (by simp) (Nat.le_refl _))
  rintro ⟨cv', i', start'⟩ ⟨h1, h2⟩
  simp only [uncurry_apply_pair] at *
  step as ⟨t, ht⟩
  have : t.val.length ≤ 64 := by simp [ht]; omega
  step*

/-- An inner node of the model returns. -/
theorem parent_total (key : Key) (l r : Cv) (flags root : U32) :
    ∃ v, model.parent key l r flags root = ok v := by
  apply exists_ok
  unfold model.parent
  apply spec_bind (parent_loop l r _ _ 0#usize rfl)
  intro b _
  step*

end Blake3Tree.TreeCompress
