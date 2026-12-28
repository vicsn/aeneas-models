module
public import CommonwareCryptography.ReedSolomon.Production.ExpLog
public import CommonwareCryptography.ReedSolomon.Fwht
public import CommonwareCryptography.Gen.FunsExternal

/-! # Production's Walsh kernels and polynomial evaluation

`get_log_walsh` and `initialize_short_log_walsh n` return the kernels that the model's
`new_log_walsh` returns, and `eval_poly` and `eval_poly_short` are the model's `convolve` with
production's kernels. `get_short_log_walsh` reads `KERNELS`, a static array of cells which start
empty (`kernels_empty`). Checked; nothing here is trusted. -/

namespace commonware_cryptography.reed_solomon.production
open Aeneas Aeneas.Std LawfulCheck
open commonware_cryptography.reed_solomon.reference
open commonware_cryptography.reed_solomon.tables commonware_cryptography.reed_solomon.field
open commonware_cryptography.reed_solomon.fwht
@[expose] public section

theorem slice_ext {a b : Slice Std.U16} (hl : a.val.length = b.val.length)
    (h : ∀ j < a.val.length, a.val[j]! = b.val[j]!) : a = b := by
  rw [Slice.eq_iff]
  apply List.ext_getElem hl
  intro j h1 h2
  have := h j h1
  rwa [getElem!_pos a.val j h1, getElem!_pos b.val j h2] at this

theorem slice_ext_sget {a b : Slice Std.U16} (hl : a.val.length = b.val.length)
    (h : ∀ j < a.val.length, sget a j = sget b j) : a = b :=
  slice_ext hl fun j hj => UScalar.eq_of_val_eq (h j hj)

theorem slice_get_set (s : Slice Std.U16) (i : Std.Usize) (x : Std.U16) (j : Nat)
    (hi : i.val < s.val.length) :
    (s.set i x).val[j]! = if j = i.val then x else s.val[j]! := by
  apply UScalar.eq_of_val_eq
  have := sget_set s i x j hi
  unfold sget at this
  rw [this]
  split <;> rfl

/-! ## The model's kernel, entry by entry -/

theorem rotate_entries_exact (L : Nat) (k0 kernel : Slice Std.U16) (shift : Std.U32)
    (i : Std.Usize) (hL : kernel.val.length = L) (hi : i.val ≤ L)
    (hinv : ∀ j < L, kernel.val[j]! =
      if j < i.val then core.num.U16.rotate_right k0.val[j]! shift else k0.val[j]!) :
    lawful.environment.model.fwht.rotate_entries_loop kernel shift i ⦃ r =>
      r.val.length = L ∧ ∀ j < L, r.val[j]! = core.num.U16.rotate_right k0.val[j]! shift ⦄ := by
  unfold lawful.environment.model.fwht.rotate_entries_loop
  simp only []
  split
  · rename_i hlt
    have hlt' : i.val < L := by scalar_tac
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨s, hs⟩
    step as ⟨i4, hi4⟩
    refine rotate_entries_exact L k0 s shift i4 (by rw [hs, length_set, hL]) (by omega) ?_
    intro j hj
    rw [hs, slice_get_set _ _ _ _ (by omega)]
    by_cases c : j = i.val
    · have := hinv i.val hlt'
      rw [ifn (Nat.lt_irrefl _), getElem!_pos kernel.val i.val (by omega)] at this
      rw [ifp c, ifp (by omega), hi3, hi2, c]
      congr 1
    · rw [ifn c, hinv j hj]
      by_cases c2 : j < i.val
      · rw [ifp c2, ifp (by omega)]
      · rw [ifn c2, ifn (by omega)]
  · rename_i hlt
    have hlt' : L ≤ i.val := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨hL, fun j hj => ?_⟩
    rw [hinv j hj, ifp (by omega)]
termination_by L - i.val
decreasing_by scalar_decr_tac

/-- The logarithms of the first `2^k` positions, with zero at zero. -/
def LogSlice (log : Table) (k : Nat) (s : Slice Std.U16) : Prop :=
  s.val.length = 2 ^ k ∧ ∀ j < 2 ^ k, sget s j = if j = 0 then 0 else get log j

theorem LogSlice.unique {log : Table} {k : Nat} {a b : Slice Std.U16} (ha : LogSlice log k a)
    (hb : LogSlice log k b) : a = b := by
  apply slice_ext_sget (by rw [ha.1, hb.1])
  intro j hj
  rw [ha.1] at hj
  rw [ha.2 j hj, hb.2 j hj]

/-- The kernel `r` for `2^k` positions: the transform of the logarithms, rotated right by `k`
except for the whole field. -/
def KernelSpec (log : Table) (k : Nat) (r : Slice Std.U16) : Prop :=
  ∃ s t : Slice Std.U16, ∃ n : Std.Usize, ∃ shift : Std.U32, LogSlice log k s ∧ n.val = 2 ^ k ∧
    shift.val = k ∧ engine.fwht.fwht s n = .ok t ∧ t.val.length = 2 ^ k ∧
    r.val.length = 2 ^ k ∧ ∀ j < 2 ^ k, r.val[j]! =
      if k < 16 then core.num.U16.rotate_right t.val[j]! shift else t.val[j]!

theorem KernelSpec.unique {log : Table} {k : Nat} {a b : Slice Std.U16}
    (ha : KernelSpec log k a) (hb : KernelSpec log k b) : a = b := by
  obtain ⟨s, t, n, x, h1, h2, h3, h4, h5, h6, h7⟩ := ha
  obtain ⟨s', t', n', x', h1', h2', h3', h4', h5', h6', h7'⟩ := hb
  have e1 : s' = s := LogSlice.unique h1' h1
  have e2 : n' = n := UScalar.eq_of_val_eq (by rw [h2, h2'])
  have e3 : x' = x := UScalar.eq_of_val_eq (by rw [h3, h3'])
  subst e1 e2 e3
  rw [h4] at h4'
  have e4 : t = t' := by simpa using h4'
  subst e4
  apply slice_ext (by rw [h6, h6'])
  intro j hj
  rw [h6] at hj
  rw [h7 j hj, h7' j hj]

theorem logSlice_set (log : Table) (k : Nat) (s : Slice Std.U16) (hl : s.val.length = 2 ^ k)
    (h : ∀ j < 2 ^ k, sget s j = get log j) : LogSlice log k (s.set 0#usize 0#u16) := by
  refine ⟨by rw [length_set, hl], fun j hj => ?_⟩
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [sget_set _ _ _ _ (by simp; omega)]
  by_cases c : j = 0
  · rw [ifp c, ifp (by simpa using c)]
    rfl
  · rw [ifn c, ifn (by simpa using c)]
    exact h j hj

/-- `fwht` returns on `2^k` entries. -/
theorem fwht_ok (k : Nat) (hk : k ≤ 16) (s : Slice Std.U16) (hl : s.val.length = 2 ^ k)
    (n : Std.Usize) (hn : n.val ≤ 2 ^ k) :
    ∃ t, engine.fwht.fwht s n = .ok t ∧ t.val.length = 2 ^ k := by
  obtain ⟨t, h1, h2, _⟩ := exists_of_spec (transform.spec_schedule k s n hk hl hn)
  exact ⟨t, h1, h2⟩

theorem new_log_walsh_exact (k : Nat) (n : Std.Usize) (log : Table) (hk : k ≤ 16)
    (hn : n.val = 2 ^ k) :
    lawful.environment.model.fwht.new_log_walsh n log ⦃ r => KernelSpec log k r.slice ⦄ := by
  unfold lawful.environment.model.fwht.new_log_walsh
  step as ⟨kernel, hv, hlen⟩
  clear hv
  have hL : kernel.slice.val.length = 2 ^ k := by rw [← hn, ← hlen]; rfl
  simp only [alloc.vec.Vec.deref_mut, lift, bind_ok]
  unfold lawful.environment.model.fwht.fill_log_walsh
  simp only [engine.GF_BITS]
  have h1 := two_pow_le k k (Nat.le_refl _) hk
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  step with copy_logarithms_loop.spec (2 ^ k) kernel.slice log 0#usize hL h1.2 (by simp) (by simp)
    as ⟨kernel1, hl1, hk1⟩
  step as ⟨kernel2, hk2⟩
  have hs2 : LogSlice log k kernel2 := by rw [hk2]; exact logSlice_set log k kernel1 hl1 hk1
  have hlen2 : (Slice.len kernel2).val = 2 ^ k := by rw [Slice.len_val]; exact hs2.1
  obtain ⟨t, ht, hlt⟩ := fwht_ok k hk kernel2 hs2.1 (Slice.len kernel2) (by omega)
  simp only [ht, bind_ok]
  step with log2_loop.spec k 0#u32 (Slice.len t) (by rw [Slice.len_val]; exact hlt)
    (by simp; omega) as ⟨shift, hshift⟩
  have hshift' : shift.val = k := by simpa using hshift
  step as ⟨i2, hi2⟩
  have hi2' : i2.val = 16 := by
    rw [hi2, UScalar.cast_val_eq]
    rfl
  split
  · rename_i hlt'
    have hk16 : k < 16 := by scalar_tac
    step with rotate_entries_exact (2 ^ k) t t shift 0#usize hlt (by simp) (by intro j hj; simp)
      as ⟨r, hr1, hr2⟩
    exact ⟨kernel2, t, _, shift, hs2, hlen2, hshift', ht, hlt, hr1,
      fun j hj => by rw [ifp hk16]; exact hr2 j hj⟩
  · rename_i hge
    have hk16 : ¬ k < 16 := by scalar_tac
    simp only [bind_ok, WP.spec_ok]
    exact ⟨kernel2, t, _, shift, hs2, hlen2, hshift', ht, hlt, hlt,
      fun j hj => by rw [ifn hk16]⟩

/-! ## Production's kernels -/

theorem initialize_log_walsh.spec (t : engine.tables.ExpLog)
    (ht : engine.tables.get_exp_log = .ok t) :
    engine.tables.initialize_log_walsh ⦃ r => KernelSpec t.log 16 r.to_slice ⦄ := by
  unfold engine.tables.initialize_log_walsh
  simp only [ht, bind_ok, lift, Array.to_slice_mut, alloc.boxed.AsMutBox.as_mut]
  generalize Array.repeat 65536#usize 0#u16 = a
  have hl : ∀ x : Table, x.to_slice.val.length = 65536 := fun x => by simp [Array.to_slice]
  have hc : core.slice.Slice.copy_from_slice core.marker.CopyU16 a.to_slice t.log.to_slice =
      .ok t.log.to_slice := by
    unfold core.slice.Slice.copy_from_slice
    rw [if_pos]
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, Slice.len_val]
    exact (hl a).trans (hl _).symm
  simp only [uncurry]
  simp only [hc, bind_ok]
  generalize hb : Array.from_slice a t.log.to_slice = b
  have hbv : b.val = t.log.val := by rw [← hb, from_slice_val _ _ (hl _), to_slice_val]
  step as ⟨c, hc'⟩
  have hs : LogSlice t.log 16 c.to_slice := by
    have e : c.to_slice = b.to_slice.set 0#usize 0#u16 := by
      rw [Slice.eq_iff, to_slice_val, hc']
      simp [Array.to_slice]
    rw [e]
    apply logSlice_set _ _ _ (hl _)
    intro j _
    unfold sget tables.get
    rw [to_slice_val, hbv]
  obtain ⟨u, hu, hlu⟩ := fwht_ok 16 (Nat.le_refl _) c.to_slice (hl _) engine.GF_ORDER
    (by simp [engine.GF_ORDER])
  simp only [hu, bind_ok, WP.spec_ok]
  have e : (Array.from_slice c u).to_slice = u := by
    rw [Slice.eq_iff, to_slice_val, from_slice_val _ _ hlu]
  rw [e]
  exact ⟨c.to_slice, u, engine.GF_ORDER, 16#u32, hs, by simp [engine.GF_ORDER], rfl, hu, hlu, hlu,
    fun j _ => by rw [ifn (Nat.lt_irrefl _)]⟩

/-- Production's kernel for the whole field is the model's. -/
theorem get_log_walsh_eq (t : engine.tables.ExpLog) (ht : engine.tables.get_exp_log = .ok t)
    (n : Std.Usize) (hn : n.val = 65536) :
    ∃ (w : Table) (v : alloc.vec.Vec Std.U16), engine.tables.get_log_walsh = .ok w ∧
      lawful.environment.model.fwht.new_log_walsh n t.log = .ok v ∧ v.slice = w.to_slice ∧
      KernelSpec t.log 16 w.to_slice := by
  obtain ⟨w, h1, h2⟩ := exists_of_spec (initialize_log_walsh.spec t ht)
  obtain ⟨v, h3, h4⟩ := exists_of_spec (new_log_walsh_exact 16 n t.log (Nat.le_refl _) hn)
  refine ⟨w, v, ?_, h3, KernelSpec.unique h4 h2, h2⟩
  unfold engine.tables.get_log_walsh engine.tables.get_log_walsh.LOG_WALSH
  exact h1

theorem trailing_zeros_pow (k : Nat) (hk : k < 32) (n : Std.Usize) (hn : n.val = 2 ^ k) :
    core.num.Usize.trailing_zeros n ⦃ r => r.val = k ⦄ := by
  unfold core.num.Usize.trailing_zeros
  have hnb := numBits_ge
  have hf : (List.range UScalarTy.Usize.numBits).find? (fun i => n.val.testBit i) = some k := by
    rw [List.find?_range_eq_some]
    refine ⟨by rw [hn]; exact Nat.testBit_two_pow_self, ?_, ?_⟩
    · rw [List.mem_range]
      exact Nat.lt_of_lt_of_le hk hnb
    · intro j hj
      rw [hn, Nat.testBit_two_pow_of_ne (by omega)]
      rfl
  simp only [hf, Option.getD_some]
  have h := UScalar.tryMk_eq .U32 k
  cases hr : UScalar.tryMk .U32 k <;> simp_all
  omega

theorem short_log_walsh_loop.spec (a : Slice Std.U16) (n : Std.Usize) (k : Nat) (hk : k < 32)
    (hn : n.val = 2 ^ k) (shift : Std.U32) (hs : shift.val = k) (it : IterMut Std.U16)
    (back : IterMut Std.U16 → IterMut Std.U16)
    (h : Writes a (fun j x => x = core.num.U16.rotate_right a.val[j]! shift) it back) :
    engine.tables.initialize_short_log_walsh_loop it back n ⦃ r =>
      Filled a (fun j x => x = core.num.U16.rotate_right a.val[j]! shift) r.slice ⦄ := by
  unfold engine.tables.initialize_short_log_walsh_loop
  step with next_mut.spec h as ⟨o, it1, nb, ho⟩
  cases o with
  | none =>
    obtain ⟨h1, rfl, h3⟩ := ho
    simp only [WP.spec_ok, h3]
    exact h.done h1
  | some x =>
    obtain ⟨h1, rfl, h3, h4⟩ := ho
    simp only []
    step with trailing_zeros_pow k hk n hn as ⟨i, hi⟩
    have : i = shift := UScalar.eq_of_val_eq (by rw [hi, hs])
    subst this
    simp only [lift, bind_ok]
    exact short_log_walsh_loop.spec a n k hk hn i hs it1 _ (h4 _ rfl)
termination_by a.val.length - it.i
decreasing_by omega

theorem initialize_short_log_walsh.spec (t : engine.tables.ExpLog)
    (ht : engine.tables.get_exp_log = .ok t) (n : Std.Usize) (k : Nat) (hk : k < 16)
    (hn : n.val = 2 ^ k) :
    engine.tables.initialize_short_log_walsh n ⦃ r => KernelSpec t.log k r.slice ⦄ := by
  unfold engine.tables.initialize_short_log_walsh
  have h1 := two_pow_le k k (Nat.le_refl _) (Nat.le_of_lt hk)
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hl : t.log.val.length = 65536 := t.log.property
  simp only [ht, bind_ok]
  step as ⟨s, hs⟩
  have hsv : s.val.length = 2 ^ k ∧ ∀ j < 2 ^ k, sget s j = get t.log j := by
    have hsl : s.val.length = 2 ^ k := by rw [← hn]; assumption
    refine ⟨hsl, fun j hj => ?_⟩
    have hv : s.val = t.log.val.take (2 ^ k) := by
      rw [hs, to_slice_val, ← hn]
      simp [List.slice]
    unfold sget tables.get
    rw [getElem!_pos s.val j (by omega), getElem!_pos t.log.val j (by omega)]
    simp only [hv, List.getElem_take]
  step as ⟨v, hv⟩
  subst hv
  have hvl : (0#usize : Std.Usize).val < v.length := by
    have : v.length = 2 ^ k := hsv.1
    rw [this]
    exact hpos
  step as ⟨x, back, hx, hback⟩
  have hs' : LogSlice t.log k (v.slice.set 0#usize 0#u16) := logSlice_set _ _ _ hsv.1 hsv.2
  have hbv : (back 0#u16).slice = v.slice.set 0#usize 0#u16 := by
    rw [hback, Slice.eq_iff]
    exact (alloc.vec.Vec.set_val_eq v 0#usize 0#u16).trans (Slice.set_val_eq v.slice _ _).symm
  simp only [alloc.vec.Vec.deref_mut, lift, bind_ok, hbv]
  obtain ⟨u, hu, hlu⟩ := fwht_ok k (Nat.le_of_lt hk) _ hs'.1 n (by omega)
  have hu' : engine.fwht.fwht (v.slice.set 0#usize 0#u16) n ⦃ r => r = u ⦄ := by rw [hu]; simp
  step with hu' as ⟨y, hy⟩
  subst hy
  simp only [MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,
    alloc.vec.Vec.deref_mut, bind_ok]
  obtain ⟨shift, hshift⟩ : ∃ shift : Std.U32, shift.val = k :=
    ⟨UScalar.ofNatCore k (by scalar_tac), by simp⟩
  step with short_log_walsh_loop.spec y n k (by omega) hn shift hshift _ _ (Writes.init _ _)
    as ⟨b, hb⟩
  exact ⟨_, y, n, shift, hs', hn, hshift, hu, hlu, by rw [hb.1, hlu], fun j hj => by
    rw [ifp hk]
    exact hb.2 j (by rw [hlu]; exact hj)⟩

/-- The static cells of `get_short_log_walsh` start empty. -/
theorem kernels_empty :
    ∃ a, engine.tables.get_short_log_walsh.KERNELS = .ok a ∧
      ∀ i (h : i < a.val.length), a.val[i] = none := by
  refine ⟨Array.make 16#usize (List.replicate 16 none), ?_, ?_⟩
  · simp only [engine.tables.get_short_log_walsh.KERNELS, std.sync.once_lock.OnceLock.new,
      bind_ok]
    rfl
  · intro i h
    have : ∀ x ∈ (List.replicate 16 (none : Option (alloc.vec.Vec Std.U16))), x = none := by
      intro x hx
      exact List.eq_of_mem_replicate hx
    exact this _ (List.getElem_mem h)

/-- Production's kernel for `n = 2^k` positions, below the whole field, is the model's. -/
theorem get_short_log_walsh_eq (t : engine.tables.ExpLog)
    (ht : engine.tables.get_exp_log = .ok t) (n : Std.Usize) (k : Nat) (hk : k < 16)
    (hn : n.val = 2 ^ k) :
    ∃ v : alloc.vec.Vec Std.U16, engine.tables.get_short_log_walsh n = .ok v.slice ∧
      lawful.environment.model.fwht.new_log_walsh n t.log = .ok v ∧
      KernelSpec t.log k v.slice := by
  obtain ⟨w, h1, h2⟩ := exists_of_spec (initialize_short_log_walsh.spec t ht n k hk hn)
  obtain ⟨v, h3, h4⟩ := exists_of_spec (new_log_walsh_exact k n t.log (Nat.le_of_lt hk) hn)
  have e : w.slice = v.slice := KernelSpec.unique h2 h4
  refine ⟨v, ?_, h3, h4⟩
  obtain ⟨cells, hc, hempty⟩ := kernels_empty
  apply ok_of_spec
  unfold engine.tables.get_short_log_walsh
  have hp : 2 ^ k < 65536 := Nat.pow_lt_pow_right (by decide) hk
  step as ⟨b, hb⟩
  have hb' : b = true := by
    rw [hb, hn]
    simpa using pow_isPowerOfTwo k
  subst hb'
  simp only [massert, ite_true, bind_ok]
  rw [if_pos (by simp [engine.GF_ORDER]; scalar_tac)]
  simp only [bind_ok]
  step with trailing_zeros_pow k (by omega) n hn as ⟨i, hi⟩
  simp only [lift, bind_ok, hc]
  have hlt : (UScalar.cast .Usize i : Std.Usize).val < cells.val.length := by
    have : cells.val.length = 16 := cells.property
    rw [U32.cast_Usize_val_eq, hi]
    omega
  step as ⟨cell, hcell⟩
  rw [hempty _ hlt] at hcell
  subst hcell
  simp only [std.sync.once_lock.OnceLock.get_or_init,
    engine.tables.get_short_log_walsh.closure.Insts.CoreOpsFunctionFnOnceTupleVecU16.call_once,
    h1, bind_ok, WP.spec_ok]
  rw [deref_eq, e]

/-! ## Multiplying by the kernel -/

/-- `r` is `a` times `b`, entry by entry. -/
abbrev IsProd (a b : Slice Std.U16) (j : Nat) (x : Std.U16) : Prop :=
  lawful.environment.model.fwht.mul_mod a.val[j]! b.val[j]! = .ok x

theorem IsProd.unique {a b r r' : Slice Std.U16} (h : Filled a (IsProd a b) r)
    (h' : Filled a (IsProd a b) r') : r = r' := by
  apply slice_ext (by rw [h.1, h'.1])
  intro j hj
  rw [h.1] at hj
  have h1 := h.2 j hj
  have h2 := h'.2 j hj
  unfold IsProd at h1 h2
  rw [h1] at h2
  simpa using h2

theorem scale_loop_exact (L : Nat) (a data b : Slice Std.U16) (count i : Std.Usize)
    (hL : data.val.length = L) (ha : a.val.length = L) (hb : b.val.length = L)
    (hc : count.val = L) (hi : i.val ≤ L) (hdone : ∀ j < i.val, IsProd a b j data.val[j]!)
    (htodo : ∀ j, i.val ≤ j → j < L → data.val[j]! = a.val[j]!) :
    lawful.environment.model.fwht.scale_loop data b count i ⦃ r => Filled a (IsProd a b) r ⦄ := by
  unfold lawful.environment.model.fwht.scale_loop
  split
  · rename_i hlt
    have hlt' : i.val < L := by scalar_tac
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    obtain ⟨z, hz, _⟩ := exists_of_spec (mul_mod.spec x y)
    simp only [hz, bind_ok]
    step as ⟨s, hs⟩
    step as ⟨i4, hi4⟩
    refine scale_loop_exact L a s b count i4 (by rw [hs, length_set, hL]) ha hb hc (by omega) ?_ ?_
    · intro j hj
      rw [hs, slice_get_set _ _ _ _ (by omega)]
      by_cases c : j = i.val
      · rw [ifp c, c]
        unfold IsProd
        rw [← htodo i.val (Nat.le_refl _) hlt', getElem!_pos data.val i.val (by omega),
          getElem!_pos b.val i.val (by omega), ← hz, hx, hy]
      · rw [ifn c]
        exact hdone j (by omega)
    · intro j h1 h2
      rw [hs, slice_get_set _ _ _ _ (by omega), ifn (by omega)]
      exact htodo j (by omega) h2
  · rename_i hge
    have hge' : L ≤ i.val := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨by rw [hL, ha], fun j hj => hdone j (by omega)⟩
termination_by L - i.val
decreasing_by scalar_decr_tac

theorem scale_exact (a b : Slice Std.U16) (h : a.val.length = b.val.length) :
    lawful.environment.model.fwht.scale a b ⦃ r => Filled a (IsProd a b) r ⦄ := by
  unfold lawful.environment.model.fwht.scale
  have e : ¬ Slice.len a < Slice.len b := by scalar_tac
  simp only [e, ite_false, bind_ok]
  exact scale_loop_exact a.val.length a a b _ 0#usize rfl rfl h.symm
    (by rw [Slice.len_val]; exact h.symm) (by simp)
    (fun j hj => absurd hj (Nat.not_lt_zero j)) (fun _ _ _ => rfl)

theorem next_ref.spec (b : core.slice.iter.Iter Std.U16) (h : b.i < b.slice.val.length) :
    core.slice.iter.IteratorSliceIter.next b ⦃ o b1 =>
      o = some b.slice.val[b.i]! ∧ b1 = { b with i := b.i + 1 } ⦄ := by
  unfold core.slice.iter.IteratorSliceIter.next
  have h' : b.i < b.slice.len.val := by simpa using h
  simp only [h', ↓reduceDIte]
  rw [getElem!_pos b.slice.val b.i h]
  simp only [WP.spec_ok, WP.uncurry', and_true]
  rfl

theorem eval_poly_loop.spec (s w : Slice Std.U16) (hl : s.val.length = w.val.length)
    (it : IterMut Std.U16) (back : IterMut Std.U16 → IterMut Std.U16)
    (b : core.slice.iter.Iter Std.U16) (hb : b.slice = w) (hi : b.i = it.i)
    (h : Writes s (IsProd s w) it back) :
    engine.utils.eval_poly_loop it back b ⦃ r => Filled s (IsProd s w) r.slice ⦄ := by
  unfold engine.utils.eval_poly_loop
  step with next_mut.spec h as ⟨o, it1, nb, ho⟩
  cases o with
  | none =>
    obtain ⟨h1, rfl, h3⟩ := ho
    simp only [WP.spec_ok, h3]
    exact h.done h1
  | some x =>
    obtain ⟨h1, h2, h3, h4⟩ := ho
    subst hb
    simp only []
    step with next_ref.spec b (by omega) as ⟨o, b1, ho, hb1⟩
    subst ho hb1
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch_some, bind_ok]
    obtain ⟨z, hz, _⟩ := exists_of_spec (mul_mod.spec x b.slice.val[b.i]!)
    have hrec := eval_poly_loop.spec s b.slice hl it1 (fun im => back (nb im (some z)))
      { b with i := b.i + 1 } rfl (by simp only; omega)
      (h4 z (by unfold IsProd; rw [← h2, ← hi]; exact hz))
    have hgoal : Std.bind (lawful.environment.model.fwht.mul_mod x b.slice.val[b.i]!)
        (fun e => engine.utils.eval_poly_loop it1 (fun im => back (nb im (some e)))
          { b with i := b.i + 1 }) ⦃ r => Filled s (IsProd s b.slice) r.slice ⦄ := by
      rw [hz, bind_ok]
      exact hrec
    simpa only [lawful.environment.model.fwht.mul_mod, Std.bind_assoc, u32_from_eq] using hgoal
termination_by s.val.length - it.i
decreasing_by omega

theorem eval_poly_short_loop.spec (s w : Slice Std.U16) (hl : s.val.length = w.val.length)
    (it : IterMut Std.U16) (back : IterMut Std.U16 → IterMut Std.U16)
    (b : core.slice.iter.Iter Std.U16) (hb : b.slice = w) (hi : b.i = it.i)
    (h : Writes s (IsProd s w) it back) :
    engine.utils.eval_poly_short_loop it back b ⦃ r => Filled s (IsProd s w) r.slice ⦄ := by
  unfold engine.utils.eval_poly_short_loop
  step with next_mut.spec h as ⟨o, it1, nb, ho⟩
  cases o with
  | none =>
    obtain ⟨h1, rfl, h3⟩ := ho
    simp only [WP.spec_ok, h3]
    exact h.done h1
  | some x =>
    obtain ⟨h1, h2, h3, h4⟩ := ho
    subst hb
    simp only []
    step with next_ref.spec b (by omega) as ⟨o, b1, ho, hb1⟩
    subst ho hb1
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch_some, bind_ok]
    obtain ⟨z, hz, _⟩ := exists_of_spec (mul_mod.spec x b.slice.val[b.i]!)
    have hrec := eval_poly_short_loop.spec s b.slice hl it1 (fun im => back (nb im (some z)))
      { b with i := b.i + 1 } rfl (by simp only; omega)
      (h4 z (by unfold IsProd; rw [← h2, ← hi]; exact hz))
    have hgoal : Std.bind (lawful.environment.model.fwht.mul_mod x b.slice.val[b.i]!)
        (fun e => engine.utils.eval_poly_short_loop it1 (fun im => back (nb im (some e)))
          { b with i := b.i + 1 }) ⦃ r => Filled s (IsProd s b.slice) r.slice ⦄ := by
      rw [hz, bind_ok]
      exact hrec
    simpa only [lawful.environment.model.fwht.mul_mod, Std.bind_assoc, u32_from_eq] using hgoal
termination_by s.val.length - it.i
decreasing_by omega

/-! ## Polynomial evaluation -/

/-- What the model's `convolve` computes, step by step. -/
theorem convolve_steps (k : Nat) (hk : k ≤ 16) (data kernel : Slice Std.U16) (m : Std.Usize)
    (hL : data.val.length = 2 ^ k) (hK : kernel.val.length = 2 ^ k) (hm : m.val ≤ 2 ^ k) :
    ∃ d1 d2 r : Slice Std.U16, engine.fwht.fwht data m = .ok d1 ∧ d1.val.length = 2 ^ k ∧
      Filled d1 (IsProd d1 kernel) d2 ∧ d2.val.length = 2 ^ k ∧
      (∀ n : Std.Usize, n.val = 2 ^ k → engine.fwht.fwht d2 n = .ok r) ∧ r.val.length = 2 ^ k ∧
      lawful.environment.model.fwht.convolve data m kernel = .ok r := by
  obtain ⟨d1, h1, l1⟩ := fwht_ok k hk data hL m hm
  obtain ⟨d2, h2, f2⟩ := exists_of_spec (scale_exact d1 kernel (by rw [l1, hK]))
  have l2 : d2.val.length = 2 ^ k := by rw [f2.1, l1]
  have hn : (Slice.len d2).val = 2 ^ k := by rw [Slice.len_val]; exact l2
  obtain ⟨r, h3, l3⟩ := fwht_ok k hk d2 l2 (Slice.len d2) (by omega)
  refine ⟨d1, d2, r, h1, l1, f2, l2, fun n hn' => ?_, l3, ?_⟩
  · rw [show n = Slice.len d2 from UScalar.eq_of_val_eq (by rw [hn, hn'])]
    exact h3
  · unfold lawful.environment.model.fwht.convolve
    simp only [h1, h2, h3, bind_ok]

/-- Production's `eval_poly` is the model's `convolve` with the kernel of the whole field. -/
theorem eval_poly_eq (w : Table) (hw : engine.tables.get_log_walsh = .ok w) (erasures : Table)
    (m : Std.Usize) (hm : m.val ≤ 65536) :
    ∃ r : Table, engine.utils.eval_poly erasures m = .ok r ∧
      lawful.environment.model.fwht.convolve erasures.to_slice m w.to_slice =
        .ok r.to_slice := by
  have hl : ∀ x : Table, x.to_slice.val.length = 2 ^ 16 := fun x => by simp [Array.to_slice]
  have back : ∀ (x : Table) (s : Slice Std.U16), s.val.length = 2 ^ 16 →
      (Array.from_slice x s).to_slice = s := fun x s h => by
    rw [Slice.eq_iff, to_slice_val, from_slice_val _ _ h]
  obtain ⟨d1, d2, r, h1, l1, f2, l2, h3, l3, h4⟩ :=
    convolve_steps 16 (Nat.le_refl _) erasures.to_slice w.to_slice m (hl _) (hl _) hm
  refine ⟨Array.from_slice erasures r, ?_, by rw [h4, back _ _ l3]⟩
  apply ok_of_spec
  unfold engine.utils.eval_poly
  have hm' : m ≤ engine.GF_ORDER := by simp [engine.GF_ORDER]; scalar_tac
  simp only [massert, hm', ite_true, hw, bind_ok, lift, Array.to_slice_mut,
    core.slice.Slice.iter_mut, core.slice.Slice.iter]
  have h1' : engine.fwht.fwht erasures.to_slice m ⦃ r => r = d1 ⦄ := by rw [h1]; simp
  step with h1' as ⟨x, hx⟩
  simp only [hx, back _ _ l1]
  step with eval_poly_loop.spec d1 w.to_slice (by rw [l1, hl]) _ _ { slice := w.to_slice, i := 0 } rfl rfl (Writes.init _ _)
    as ⟨b, hb⟩
  rw [IsProd.unique hb f2]
  rw [back _ _ l2, h3 _ (by simp [engine.GF_ORDER])]
  simp only [bind_ok, WP.spec_ok]
  rw [Array.eq_iff, from_slice_val _ _ l3, from_slice_val _ _ l3]

/-- Production's `eval_poly_short` is the model's `convolve` with the short kernel. -/
theorem eval_poly_short_eq (k : Nat) (hk : k < 16) (data w : Slice Std.U16) (m : Std.Usize)
    (hL : data.val.length = 2 ^ k)
    (hw : engine.tables.get_short_log_walsh (Slice.len data) = .ok w)
    (hlw : w.val.length = 2 ^ k) (hm : m.val ≤ 2 ^ k) :
    ∃ r : Slice Std.U16, engine.utils.eval_poly_short data m = .ok r ∧
      lawful.environment.model.fwht.convolve data m w = .ok r ∧ r.val.length = 2 ^ k := by
  obtain ⟨d1, d2, r, h1, l1, f2, l2, h3, l3, h4⟩ :=
    convolve_steps k (Nat.le_of_lt hk) data w m hL hlw hm
  refine ⟨r, ?_, h4, l3⟩
  apply ok_of_spec
  unfold engine.utils.eval_poly_short
  have hp : 2 ^ k < 65536 := Nat.pow_lt_pow_right (by decide) hk
  have hn : (Slice.len data).val = 2 ^ k := by rw [Slice.len_val]; exact hL
  simp only []
  step as ⟨b, hb⟩
  have hb' : b = true := by
    rw [hb, hn]
    simpa using pow_isPowerOfTwo k
  subst hb'
  have g1 : Slice.len data < engine.GF_ORDER := by simp [engine.GF_ORDER]; scalar_tac
  have g2 : m ≤ Slice.len data := by scalar_tac
  simp only [massert, g1, g2, ite_true, bind_ok, hw, h1, core.slice.Slice.iter_mut,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  step with eval_poly_short_loop.spec d1 w (by rw [l1, hlw]) _ _ { slice := w, i := 0 } rfl rfl (Writes.init _ _)
    as ⟨b, hb⟩
  rw [IsProd.unique hb f2, h3 _ hn, WP.spec_ok]

end
end commonware_cryptography.reed_solomon.production
