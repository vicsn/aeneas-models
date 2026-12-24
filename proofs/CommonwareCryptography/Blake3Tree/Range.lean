import CommonwareCryptography.Blake3Tree.Model

/-! # What `hash_range` returns

The harness hashes the largest aligned subtree that fits at each offset, so its nodes tile the
range. Checked; nothing here is trusted. -/

set_option maxRecDepth 8192

namespace Blake3Tree.TreeRange
open Aeneas Aeneas.Std Result
open commonware_cryptography commonware_cryptography.blake3.tree.formal.environment

theorem tz_dvd : ∀ w x : Nat, 2 ^ Nat.trailingZeros w x ∣ x := by
  intro w
  induction w with
  | zero => intro x; simp [Nat.trailingZeros]
  | succ w ih =>
    intro x
    unfold Nat.trailingZeros
    split
    · rw [Nat.pow_succ]
      obtain ⟨c, hc⟩ := ih (x / 2)
      exact ⟨c, by rw [Nat.mul_right_comm, ← hc]; omega⟩
    · simp

theorem tz_le : ∀ w x : Nat, Nat.trailingZeros w x ≤ w := by
  intro w
  induction w with
  | zero => intro x; simp [Nat.trailingZeros]
  | succ w ih =>
    intro x
    unfold Nat.trailingZeros
    split
    · have := ih (x / 2); omega
    · omega

theorem numBits_lt : UScalarTy.Usize.numBits < 2 ^ 32 := by
  have := System.Platform.numBits_eq
  simp [UScalarTy.numBits]; omega

theorem u32_val (a : Nat) (h : a < 2 ^ 32) : (⟨BitVec.ofNat _ a⟩ : U32).val = a := by
  show (BitVec.ofNat 32 a).toNat = a
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

theorem tz_eq (a : Usize) : (core.num.Usize.trailing_zeros a).val =
    Nat.trailingZeros UScalarTy.Usize.numBits a.val := by
  have h1 := tz_le UScalarTy.Usize.numBits a.val
  have h2 := numBits_lt
  have h3 : Usize.numBits = UScalarTy.Usize.numBits := by simp [Usize.numBits]
  unfold core.num.Usize.trailing_zeros
  rw [h3]
  exact u32_val _ (by omega)

theorem log2_lt (x : Usize) (h : x.val ≠ 0) : Nat.log2 x.val < UScalarTy.Usize.numBits :=
  (Nat.log2_lt h).2 x.hBounds

theorem ilog2_eq (x : Usize) (h : x.val ≠ 0) :
    ∃ r, core.num.Usize.ilog2 x = ok r ∧ r.val = Nat.log2 x.val := by
  have h1 := log2_lt x h
  have h2 := numBits_lt
  exact ⟨_, by simp [core.num.Usize.ilog2, h], u32_val _ (by omega)⟩

theorem shl_eq (k : U32) (h : k.val < UScalarTy.Usize.numBits) :
    ∃ r : Usize, 1#usize <<< k = ok r ∧ r.val = 2 ^ k.val := by
  obtain ⟨r, hr, h1, -⟩ := of_spec (Usize.ShiftLeft_spec 1#usize k h)
  refine ⟨r, hr, ?_⟩
  rw [h1, Nat.shiftLeft_eq]
  have : 2 ^ k.val < 2 ^ UScalarTy.Usize.numBits := Nat.pow_lt_pow_right (by omega) h
  have hs : Usize.size = 2 ^ UScalarTy.Usize.numBits := by simp [Usize.size, Usize.numBits]
  simp only [hs]
  simpa using Nat.mod_eq_of_lt this

theorem append_loop (s : Slice U8) (n : Nat) : ∀ (v : alloc.vec.Vec U8) (i : Usize),
    s.val.length - i.val = n → v.val.length + n ≤ Usize.max →
    ∃ w, harness.append_loop v s i = ok w ∧ w.val = v.val ++ s.val.drop i.val := by
  induction n with
  | zero =>
    intro v i h hv
    refine ⟨v, ?_, by rw [List.drop_of_length_le (by omega)]; simp⟩
    rw [harness.append_loop]
    rw [ite_eq_right (by scalar_tac)]
  | succ n ih =>
    intro v i h hv
    have hi : i.val < s.val.length := by omega
    have := TreeModel.sl_len_le s
    obtain ⟨x, hx, hx'⟩ := of_spec (Slice.index_usize_spec s i (by simpa using hi))
    obtain ⟨v1, h1, h1'⟩ := of_spec (alloc.vec.Vec.push_spec v x (by scalar_tac))
    obtain ⟨j, hj, hj'⟩ := of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hj' : j.val = i.val + 1 := hj'
    obtain ⟨w, hw, hw'⟩ := ih v1 j (by omega) (by rw [h1']; simp; omega)
    refine ⟨w, ?_, ?_⟩
    · rw [harness.append_loop]
      rw [ite_eq_left (by scalar_tac), hx, bind_ok, h1, bind_ok, hj, bind_ok, hw]
    · rw [hw', h1', hj', hx', List.drop_eq_getElem_cons hi]
      simp

/-- A subtree through the backend: `start`, `update`, `finish`. -/
theorem subtree {β : Type} (o : U64) (s : Slice U8) (a : Nat) (ho : o.val = a * 1024)
    (ha : a + s.val.length / 1024 + 1 ≤ U64.max) (k : Cv → Result β) :
    (do
      let hasher ← Ref.start o
      let (t, back) ← Ref.HasherSelfDigestInst.update hasher s
      let hasher1 := back t
      let x ← Ref.finish hasher1
      k x) = k (treeV s.val a 0#u32) := by
  obtain ⟨w, hw, hw'⟩ := append_loop s _ (alloc.vec.Vec.new U8) 0#usize rfl
    (by have := TreeModel.sl_len_le s; simp)
  have hws : alloc.vec.Vec.deref w = s := by
    apply Slice.ext
    simpa [alloc.vec.Vec.deref] using hw'
  have hc : (UScalar.cast .U64 model.CHUNK).val = 1024 := by
    rw [UScalar.cast_val_eq]; simp [global_simps]
  obtain ⟨c, h1, h2⟩ := of_spec (U64.div_spec o (y := UScalar.cast .U64 model.CHUNK)
    (by rw [hc]; decide))
  have h2 : c.val = a := by rw [h2, hc, ho]; omega
  show Std.bind (backend.Reference.Insts.Commonware_cryptographyBlake3TreeBackend.start o) _ = _
  simp only [backend.Reference.Insts.Commonware_cryptographyBlake3TreeBackend.start,
    backend.Reference.Insts.Commonware_cryptographyHasherDigest.update,
    backend.Reference.Insts.Commonware_cryptographyBlake3TreeBackend.finish, harness.append,
    bind_ok, hw, uncurry_apply_pair, lift, h1, hws, TreeModel.tree_eq s c a _ h2 ha]

theorem loop (s : Slice U8) (len e : Usize) (hlen : len.val = s.val.length)
    (he : e.val ≤ chunks s.val) (n : Nat) : ∀ (a : Usize) (v : alloc.vec.Vec Node),
    e.val - a.val = n → a.val ≤ e.val → (e.val - a.val) * 1024 ≤ Usize.max →
    v.val.length ≤ a.val →
    ∃ (w : alloc.vec.Vec Node) (l : List Node), harness.hash_range_loop Ref s len a e v = ok w ∧
      w.val = v.val ++ l ∧ Tiles s.val a.val e.val l := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a v hn hae hov hv
    rw [harness.hash_range_loop.eq_1]
    by_cases hlt : a.val < e.val
    · rw [ite_eq_left (by scalar_tac)]
      have hs := TreeModel.sl_len_le s
      have hu := TreeModel.usize_u64
      have hck : (model.CHUNK).val = 1024 := by simp [global_simps]
      have hch : (a.val + 1) * 1024 ≤ s.val.length + 1023 := by
        have : (a.val + 1) * 1024 ≤ chunks s.val * 1024 := Nat.mul_le_mul_right _ (by omega)
        unfold chunks at this; omega
      -- the number of chunks of the node
      obtain ⟨d, hd, hd'⟩ := of_spec (Usize.sub_spec (x := e) (y := a) (by omega))
      have hd' : d.val = e.val - a.val := by omega
      obtain ⟨g, hg, hg'⟩ := ilog2_eq d (by omega)
      have hgl := log2_lt d (by omega)
      have hnb := numBits_lt
      have htz : (core.num.Usize.trailing_zeros a).val = Nat.trailingZeros UScalarTy.Usize.numBits a.val :=
        tz_eq a
      obtain ⟨k, hk⟩ : ∃ k, k = core.cmp.impls.OrdU32.min (core.num.Usize.trailing_zeros a) g := ⟨_, rfl⟩
      have hkv : k.val ≤ g.val ∧ k.val ≤ (core.num.Usize.trailing_zeros a).val := by
        rw [hk]; unfold core.cmp.impls.OrdU32.min; split <;> scalar_tac
      obtain ⟨c, hc, hc'⟩ := shl_eq k (by omega)
      have hpos : 0 < 2 ^ k.val := Nat.pow_pos (by omega)
      have hdvd : 2 ^ k.val ∣ a.val :=
        Nat.dvd_trans (Nat.pow_dvd_pow 2 (htz ▸ hkv.2)) (tz_dvd _ _)
      have hfit : 2 ^ k.val ≤ e.val - a.val := by
        have h1 : 2 ^ k.val ≤ 2 ^ Nat.log2 d.val := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 := Nat.log2_self_le (n := d.val) (by omega)
        omega
      -- its bytes
      obtain ⟨o, ho, ho'⟩ := of_spec (Usize.mul_spec (x := a) (y := model.CHUNK) (by rw [hck]; omega))
      rw [hck] at ho'
      obtain ⟨i4, h4, h4'⟩ := of_spec (Usize.sub_spec (x := len) (y := o) (by omega))
      have h4' : i4.val = s.val.length - a.val * 1024 := by omega
      obtain ⟨i5, h5, h5'⟩ := of_spec (Usize.mul_spec (x := c) (y := model.CHUNK) (by
        rw [hck, hc']
        exact Nat.le_trans (Nat.mul_le_mul_right _ hfit) hov))
      rw [hck, hc'] at h5'
      obtain ⟨b, hb⟩ : ∃ b, b = core.cmp.impls.OrdUsize.min i4 i5 := ⟨_, rfl⟩
      have hb' : b.val = min i4.val i5.val := by
        rw [hb]; unfold core.cmp.impls.OrdUsize.min; split <;> scalar_tac
      obtain ⟨i7, h7, h7'⟩ := of_spec (Usize.add_spec (x := o) (y := b) (by scalar_tac))
      have h7' : i7.val = o.val + b.val := h7'
      obtain ⟨t, ht, ht', -⟩ := of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := o, «end» := i7 } s (by scalar_tac) (by scalar_tac))
      have htv : t.val = (s.val.drop (a.val * 1024)).take (2 ^ k.val * 1024) := by
        rw [ht']
        simp only [List.slice, ho', h7']
        rw [show a.val * 1024 + b.val - a.val * 1024 = b.val by omega, hb', h4', h5']
        apply List.ext_getElem?
        intro i
        simp only [List.getElem?_take, List.getElem?_drop]
        by_cases hi : i < 2 ^ k.val * 1024
        · by_cases hi' : i < s.val.length - a.val * 1024
          · rw [ite_eq_left (by omega), ite_eq_left hi]
          · rw [ite_eq_right (by omega), ite_eq_left hi, List.getElem?_eq_none (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right hi]
      have hcast : (UScalar.cast .U64 o).val = a.val * 1024 := by
        rw [UScalar.cast_val_eq, ho']
        apply Nat.mod_eq_of_lt
        have : a.val * 1024 ≤ U64.max := by omega
        scalar_tac
      have htl : t.val.length ≤ s.val.length - a.val * 1024 := by
        rw [htv]; simp
      obtain ⟨v1, h8, h8'⟩ := of_spec (alloc.vec.Vec.push_spec v
        (c, treeV t.val a.val 0#u32) (by scalar_tac))
      obtain ⟨a1, h9, h9'⟩ := of_spec (Usize.add_spec (x := a) (y := c) (by scalar_tac))
      have h9' : a1.val = a.val + 2 ^ k.val := by rw [h9', hc']
      obtain ⟨w, l, hw, hw', hl⟩ := ih (e.val - a1.val) (by omega) a1 v1 rfl (by omega)
        (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hov) (by rw [h8']; simp; omega)
      refine ⟨w, (c, treeV t.val a.val 0#u32) :: l, ?_, by rw [hw', h8']; simp, ?_⟩
      · simp only [lift, bind_ok, hd, hg, ← hk, hc, ho, h4, h5, ← hb, h7,
          Slice.index_SliceIndexRangeUsizeSliceInst, ht]
        have hsub := subtree (UScalar.cast .U64 o) t a.val hcast (by omega) (fun x => do
          let nodes1 ← alloc.vec.Vec.push v (c, x)
          let start1 ← a + c
          harness.hash_range_loop Ref s len start1 e nodes1)
        refine hsub.trans ?_
        simp only [h8, h9, bind_ok, hw]
      · rw [htv]
        exact .cons a.val e.val k.val c l hc' hdvd (by omega) (h9' ▸ hl)
    · rw [ite_eq_right (by scalar_tac)]
      refine ⟨v, [], rfl, by simp, ?_⟩
      rw [show e.val = a.val by omega]
      exact .nil _

end Blake3Tree.TreeRange

namespace Blake3Tree
open Aeneas Aeneas.Std Result
open commonware_cryptography commonware_cryptography.blake3.tree.formal.environment

theorem hashRange : HashRange := by
  intro s r h1 h2 h3
  have hs := TreeModel.sl_len_le s
  have hck : (model.CHUNK).val = 1024 := by simp [global_simps]
  have hlen : (Slice.len s).val = s.val.length := by simp
  obtain ⟨q, hq, hq'⟩ := of_spec (Usize.div_spec (Slice.len s) (y := model.CHUNK) (by rw [hck]; decide))
  rw [hck, hlen] at hq'
  obtain ⟨c, hc, hc1, hc2⟩ := of_spec (core.num.Usize.div_ceil.spec_bounds (Slice.len s) model.CHUNK
    (by rw [hck]; decide))
  rw [hck, hlen] at hc1 hc2
  have hc' : c.val = chunks s.val := by unfold chunks; omega
  have hte : tileEnd s.val r.end.val ≤ chunks s.val := by unfold tileEnd chunks; split <;> omega
  have hte' : r.end.val ≤ tileEnd s.val r.end.val := by unfold tileEnd chunks; split <;> omega
  obtain ⟨e, he, he'⟩ : ∃ e : Usize,
      (if r.end = q then core.num.Usize.div_ceil (Slice.len s) model.CHUNK else ok r.end) = ok e ∧
        e.val = tileEnd s.val r.end.val := by
    by_cases h : r.end = q
    · exact ⟨c, by rw [ite_eq_left h, hc], by rw [hc', tileEnd, ite_eq_left (by rw [h, hq'])]⟩
    · refine ⟨r.end, by rw [ite_eq_right h], ?_⟩
      rw [tileEnd, ite_eq_right]
      intro h'
      exact h (UScalar.eq_of_val_eq (by rw [h', hq']))
  obtain ⟨w, l, hw, hw', hl⟩ := TreeRange.loop s (Slice.len s) e hlen (by omega) _ r.start
    (alloc.vec.Vec.new Node) rfl (by omega) (by
      rw [he']
      unfold tileEnd chunks at *
      split <;> rename_i h
      · rw [ite_eq_left h] at *; omega
      · omega) (by simp)
  refine ⟨w, ?_, ?_⟩
  · unfold harness.hash_range
    simp only [hq, bind_ok]
    rw [he, bind_ok]
    exact hw
  · rw [← he', hw']
    simpa using hl

end Blake3Tree
