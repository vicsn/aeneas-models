module
public import CommonwareCryptography.ReedSolomon.Production.XorWithin

/-! # The butterflies of `Scalar`

The butterflies of production on two shards, and its two layers on four shards, act on every lane
as the model's butterflies: `fft_quad_ok` and `ifft_quad_ok`. Checked; nothing here is trusted. -/

namespace commonware_cryptography.reed_solomon.production
open Aeneas Aeneas.Std LawfulCheck
@[expose] public section
noncomputable section

/-! ## The model -/

/-- `a + b * m` for the coefficient that the skew entry `l` encodes: `GF_MODULUS` is zero. -/
def bx (t : ExpLog) (a b l : Std.U16) : Std.U16 :=
  if l = engine.GF_MODULUS then a else a ^^^ mulU t b l

/-- The FFT butterfly of the model's schedule. -/
def mfbf (e : Elements) (x y : Std.Usize) (l : Std.U16) : RustM Elements :=
  if l = engine.GF_MODULUS then BInst.xor e y x else BInst.fft_butterfly e x y l

/-- The IFFT butterfly of the model's schedule. -/
def mibf (e : Elements) (x y : Std.Usize) (l : Std.U16) : RustM Elements :=
  if l = engine.GF_MODULUS then BInst.xor e y x else BInst.ifft_butterfly e x y l

theorem els_eq (t : ExpLog) (v v' : View) (k : Nat) (x : alloc.vec.Vec Std.U16) (hu : Upd v v')
    (hl : x.val.length = v.shard_count.val)
    (h : ∀ i < v.shard_count.val, x.val[i]! = laneV v' k i) :
    (Result.ok ({ data := x, exp := t.exp, log := t.log } : Elements)) = .ok (els t v' k) := by
  rw [eq_lane' x v v' k hu hl h]
  rfl

theorem mfbf_ok (t : ExpLog) (v v' : View) (k : Nat) (x y : Std.Usize) (l : Std.U16)
    (hx : x.val < v.shard_count.val) (hy : y.val < v.shard_count.val) (hxy : x.val ≠ y.val)
    (hu : Upd v v') (h : ∀ i < v.shard_count.val, laneV v' k i =
      if i = x.val then bx t (laneV v k x.val) (laneV v k y.val) l
      else if i = y.val then
        laneV v k y.val ^^^ bx t (laneV v k x.val) (laneV v k y.val) l
      else laneV v k i) :
    mfbf (els t v k) x y l = .ok (els t v' k) := by
  have hl := lane_length v k
  unfold mfbf
  unfold bx at h
  by_cases hm : l = engine.GF_MODULUS
  · simp only [hm, ite_true] at h ⊢
    show formal.environment.model.elements.Elements.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelTransformButterflies.xor
      (els t v k) y x = _
    unfold formal.environment.model.elements.Elements.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelTransformButterflies.xor
    simp only [els]
    rw [vidx_ok _ _ (by omega), vmut_ok _ _ (by omega)]
    simp only [Std.bind_ok, uncurry_apply_pair, lift]
    refine els_eq t v v' k _ hu (by rw [vset_length, hl]) (fun i hi => ?_)
    rw [vset_get _ _ _ _ (by omega), h i hi, lane_get _ _ _ hi, lane_get _ _ _ hx,
      lane_get _ _ _ hy]
    by_cases h1 : i = y.val
    · rw [ite_eq_left h1, ite_eq_right (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : i = x.val
      · rw [ite_eq_left h2, h2]
      · rw [ite_eq_right h2]
  · simp only [hm, ite_false] at h ⊢
    show formal.environment.model.elements.Elements.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelTransformButterflies.fft_butterfly
      (els t v k) x y l = _
    unfold formal.environment.model.elements.Elements.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelTransformButterflies.fft_butterfly
    simp only [els]
    rw [vidx_ok _ _ (by omega)]
    simp only [Std.bind_ok, mul_eq]
    rw [vmut_ok _ _ (by omega)]
    simp only [Std.bind_ok, uncurry_apply_pair, lift]
    rw [vidx_ok _ _ (by rw [vset_length]; omega)]
    simp only [Std.bind_ok]
    rw [vmut_ok _ _ (by rw [vset_length]; omega)]
    simp only [Std.bind_ok, uncurry_apply_pair]
    refine els_eq t v v' k _ hu (by rw [vset_length, vset_length, hl]) (fun i hi => ?_)
    rw [vset_get _ _ _ _ (by rw [vset_length]; omega), vset_get _ _ _ _ (by omega),
      vset_get _ _ _ _ (by omega), vset_get _ _ _ _ (by omega), h i hi, lane_get _ _ _ hi,
      lane_get _ _ _ hx, lane_get _ _ _ hy, ite_eq_right (Ne.symm hxy), ite_eq_left rfl]
    by_cases h1 : i = y.val
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]

theorem mibf_ok (t : ExpLog) (v v' : View) (k : Nat) (x y : Std.Usize) (l : Std.U16)
    (hx : x.val < v.shard_count.val) (hy : y.val < v.shard_count.val) (hxy : x.val ≠ y.val)
    (hu : Upd v v') (h : ∀ i < v.shard_count.val, laneV v' k i =
      if i = x.val then bx t (laneV v k x.val) (laneV v k y.val ^^^ laneV v k x.val) l
      else if i = y.val then laneV v k y.val ^^^ laneV v k x.val
      else laneV v k i) :
    mibf (els t v k) x y l = .ok (els t v' k) := by
  have hl := lane_length v k
  unfold mibf
  unfold bx at h
  by_cases hm : l = engine.GF_MODULUS
  · simp only [hm, ite_true] at h ⊢
    show formal.environment.model.elements.Elements.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelTransformButterflies.xor
      (els t v k) y x = _
    unfold formal.environment.model.elements.Elements.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelTransformButterflies.xor
    simp only [els]
    rw [vidx_ok _ _ (by omega), vmut_ok _ _ (by omega)]
    simp only [Std.bind_ok, uncurry_apply_pair, lift]
    refine els_eq t v v' k _ hu (by rw [vset_length, hl]) (fun i hi => ?_)
    rw [vset_get _ _ _ _ (by omega), h i hi, lane_get _ _ _ hi, lane_get _ _ _ hx,
      lane_get _ _ _ hy]
    by_cases h1 : i = y.val
    · rw [ite_eq_left h1, ite_eq_right (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : i = x.val
      · rw [ite_eq_left h2, h2]
      · rw [ite_eq_right h2]
  · simp only [hm, ite_false] at h ⊢
    show formal.environment.model.elements.Elements.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelTransformButterflies.ifft_butterfly
      (els t v k) x y l = _
    unfold formal.environment.model.elements.Elements.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelTransformButterflies.ifft_butterfly
    simp only [els]
    rw [vidx_ok _ _ (by omega), vmut_ok _ _ (by omega)]
    simp only [Std.bind_ok, uncurry_apply_pair, lift]
    rw [vidx_ok _ _ (by rw [vset_length]; omega)]
    simp only [Std.bind_ok, mul_eq]
    rw [vmut_ok _ _ (by rw [vset_length]; omega)]
    simp only [Std.bind_ok, uncurry_apply_pair]
    refine els_eq t v v' k _ hu (by rw [vset_length, vset_length, hl]) (fun i hi => ?_)
    rw [vset_get _ _ _ _ (by rw [vset_length]; omega), vset_get _ _ _ _ (by omega),
      vset_get _ _ _ _ (by omega), vset_get _ _ _ _ (by omega), h i hi, lane_get _ _ _ hi,
      lane_get _ _ _ hx, lane_get _ _ _ hy, ite_eq_right hxy, ite_eq_left rfl]

theorem mfft_two_layers_eq (e : Elements) (pos dist : Std.Usize) (l01 l23 l02 : Std.U16) :
    formal.environment.model.elements.Elements.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelTransformQuads.fft_quad e pos dist l01 l23 l02 = ((do
      let s1 ← pos + dist
      let s2 ← s1 + dist
      let s3 ← s2 + dist
      let e1 ← mfbf e pos s2 l02
      let e2 ← mfbf e1 s1 s3 l02
      let e3 ← mfbf e2 pos s1 l01
      mfbf e3 s2 s3 l23) : RustM Elements) := by
  show formal.environment.model.transform.fft_two_layers BInst e pos dist l01 l23 l02 = _
  unfold formal.environment.model.transform.fft_two_layers mfbf
  by_cases h : l02 = engine.GF_MODULUS <;> simp only [h, ↓reduceIte, Std.bind_assoc]

theorem mifft_two_layers_eq (e : Elements) (pos dist : Std.Usize) (l01 l23 l02 : Std.U16) :
    formal.environment.model.elements.Elements.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelTransformQuads.ifft_quad e pos dist l01 l23 l02 = ((do
      let s1 ← pos + dist
      let s2 ← s1 + dist
      let s3 ← s2 + dist
      let e1 ← mibf e pos s1 l01
      let e2 ← mibf e1 s2 s3 l23
      let e3 ← mibf e2 pos s2 l02
      mibf e3 s1 s3 l02) : RustM Elements) := by
  show formal.environment.model.transform.ifft_two_layers BInst e pos dist l01 l23 l02 = _
  unfold formal.environment.model.transform.ifft_two_layers mibf
  by_cases h : l02 = engine.GF_MODULUS <;> simp only [h, ↓reduceIte]

/-! ## Production, on two shards -/

/-- The FFT butterfly that production runs on two shards. -/
def pfbf (e : Eng) (x y : Slice Chunk) (l : Std.U16) : RustM (Slice Chunk × Slice Chunk) :=
  if l = engine.GF_MODULUS then do
    let y1 ← engine.utils.xor y x
    .ok (x, y1)
  else engine.engine_scalar.Scalar.fft_butterfly_partial e x y l

/-- The IFFT butterfly that production runs on two shards. -/
def pibf (e : Eng) (x y : Slice Chunk) (l : Std.U16) : RustM (Slice Chunk × Slice Chunk) :=
  if l = engine.GF_MODULUS then do
    let y1 ← engine.utils.xor y x
    .ok (x, y1)
  else engine.engine_scalar.Scalar.ifft_butterfly_partial e x y l

theorem pfbf_ok (e : Eng) (t : ExpLog) (he : EngineOk e t) (x y : Slice Chunk) (l : Std.U16)
    (w : Nat) (hx : x.val.length = w) (hy : y.val.length = w) :
    ∃ a b, pfbf e x y l = .ok (a, b) ∧ a.val.length = w ∧ b.val.length = w ∧
      ∀ k < 32 * w, elemAt a.val k = bx t (elemAt x.val k) (elemAt y.val k) l ∧
        elemAt b.val k = elemAt y.val k ^^^ bx t (elemAt x.val k) (elemAt y.val k) l := by
  unfold pfbf bx
  by_cases hm : l = engine.GF_MODULUS
  · simp only [hm, ite_true]
    obtain ⟨r, er, r1, r2⟩ := exists_of_spec (xor.lanes y x (by omega))
    rw [er]
    simp only [Std.bind_ok]
    exact ⟨x, r, rfl, hx, by omega, fun k hk => ⟨rfl, r2 k (by omega)⟩⟩
  · simp only [hm, ite_false]
    unfold engine.engine_scalar.Scalar.fft_butterfly_partial
    obtain ⟨a, ea, a1, a2⟩ := exists_of_spec (mul_add.lanes e t he x y l (by omega))
    obtain ⟨r, er, r1, r2⟩ := exists_of_spec (xor.lanes y a (by omega))
    rw [ea]
    simp only [Std.bind_ok]
    rw [er]
    simp only [Std.bind_ok]
    exact ⟨a, r, rfl, by omega, by omega, fun k hk => ⟨a2 k (by omega), by
      rw [r2 k (by omega), a2 k (by omega)]⟩⟩

theorem pibf_ok (e : Eng) (t : ExpLog) (he : EngineOk e t) (x y : Slice Chunk) (l : Std.U16)
    (w : Nat) (hx : x.val.length = w) (hy : y.val.length = w) :
    ∃ a b, pibf e x y l = .ok (a, b) ∧ a.val.length = w ∧ b.val.length = w ∧
      ∀ k < 32 * w,
        elemAt a.val k = bx t (elemAt x.val k) (elemAt y.val k ^^^ elemAt x.val k) l ∧
        elemAt b.val k = elemAt y.val k ^^^ elemAt x.val k := by
  unfold pibf bx
  obtain ⟨r, er, r1, r2⟩ := exists_of_spec (xor.lanes y x (by omega))
  by_cases hm : l = engine.GF_MODULUS
  · simp only [hm, ite_true]
    rw [er]
    simp only [Std.bind_ok]
    exact ⟨x, r, rfl, hx, by omega, fun k hk => ⟨rfl, r2 k (by omega)⟩⟩
  · simp only [hm, ite_false]
    unfold engine.engine_scalar.Scalar.ifft_butterfly_partial
    obtain ⟨a, ea, a1, a2⟩ := exists_of_spec (mul_add.lanes e t he x r l (by omega))
    rw [er]
    simp only [Std.bind_ok]
    rw [ea]
    simp only [Std.bind_ok]
    exact ⟨a, r, rfl, by omega, by omega, fun k hk => ⟨by
      rw [a2 k (by omega), r2 k (by omega)], r2 k (by omega)⟩⟩

/-! ## Production, on four shards -/

theorem bind_uncurry {α β γ δ : Type} (f : α → β → RustM γ) (x : α × β) (g : γ → RustM δ) :
    Std.bind (uncurry f x) g = uncurry (fun a b => Std.bind (f a b) g) x := by
  cases x
  rfl

theorem pfft_two_layers_eq (e : Eng) (v : View) (pos dist : Std.Usize) (l01 l23 l02 : Std.U16) :
    engine.engine_scalar.Scalar.fft_butterfly_two_layers e v pos dist l01 l23 l02 = ((do
      let ((s0, s1, s2, s3), back, back1) ← engine.shards.ShardsRefMut.dist4_mut v pos dist
      let (a0, a2) ← pfbf e s0 s2 l02
      let (a1, a3) ← pfbf e s1 s3 l02
      let (b0, b1) ← pfbf e a0 a1 l01
      let (b2, b3) ← pfbf e a2 a3 l23
      .ok (back (b0, b1, b2, b3), fun u => { v with data := (back1 u).data })) :
        RustM (View × (View → View))) := by
  unfold engine.engine_scalar.Scalar.fft_butterfly_two_layers pfbf
  by_cases h1 : l02 = engine.GF_MODULUS <;> by_cases h2 : l01 = engine.GF_MODULUS <;>
    by_cases h3 : l23 = engine.GF_MODULUS <;>
    simp only [h1, h2, h3, ↓reduceIte, Std.bind_assoc, Std.bind_ok, uncurry_apply_pair,
      bind_uncurry]

theorem pifft_two_layers_eq (e : Eng) (v : View) (pos dist : Std.Usize) (l01 l23 l02 : Std.U16) :
    engine.engine_scalar.Scalar.ifft_butterfly_two_layers e v pos dist l01 l23 l02 = ((do
      let ((s0, s1, s2, s3), back, back1) ← engine.shards.ShardsRefMut.dist4_mut v pos dist
      let (a0, a1) ← pibf e s0 s1 l01
      let (a2, a3) ← pibf e s2 s3 l23
      let (b0, b2) ← pibf e a0 a2 l02
      let (b1, b3) ← pibf e a1 a3 l02
      .ok (back (b0, b1, b2, b3), fun u => { v with data := (back1 u).data })) :
        RustM (View × (View → View))) := by
  unfold engine.engine_scalar.Scalar.ifft_butterfly_two_layers pibf
  by_cases h1 : l02 = engine.GF_MODULUS <;> by_cases h2 : l01 = engine.GF_MODULUS <;>
    by_cases h3 : l23 = engine.GF_MODULUS <;>
    simp only [h1, h2, h3, ↓reduceIte, Std.bind_assoc, Std.bind_ok, uncurry_apply_pair,
      bind_uncurry]

/-- `v` with four shards replaced. -/
def put4 (v : View) (p0 p1 p2 p3 : Nat) (t0 t1 t2 t3 : Slice Chunk) : View :=
  put (put (put (put v p0 t0) p1 t1) p2 t2) p3 t3

theorem put4_upd (v : View) (p0 p1 p2 p3 : Nat) (t0 t1 t2 t3 : Slice Chunk) :
    Upd v (put4 v p0 p1 p2 p3 t0 t1 t2 t3) :=
  (((put_upd _ _ _).trans (put_upd _ _ _)).trans (put_upd _ _ _)).trans (put_upd _ _ _)

/-- Four shards of the same length. -/
def Len4 (w : Nat) (t0 t1 t2 t3 : Slice Chunk) : Prop :=
  t0.val.length = w ∧ t1.val.length = w ∧ t2.val.length = w ∧ t3.val.length = w

theorem laneV_put4 (v : View) (p0 p1 p2 p3 : Nat) (t0 t1 t2 t3 : Slice Chunk) (hv : WF v)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h3 : p3 < v.shard_count.val)
    (hl : Len4 v.shard_chunk_count.val t0 t1 t2 t3) (k : Nat) (hk : k < lanes v) (i : Nat) :
    laneV (put4 v p0 p1 p2 p3 t0 t1 t2 t3) k i =
      if i = p3 then elemAt t3.val k else if i = p2 then elemAt t2.val k
      else if i = p1 then elemAt t1.val k else if i = p0 then elemAt t0.val k
      else laneV v k i := by
  obtain ⟨l0, l1, l2, l3⟩ := hl
  have w0 := (put_upd v p0 t0).wf hv
  have w1 := (put_upd _ p1 t1).wf w0
  have w2 := (put_upd _ p2 t2).wf w1
  unfold put4
  rw [laneV_put _ p3 t3 w2 h3 l3 k hk, laneV_put _ p2 t2 w1 (show p2 < v.shard_count.val by omega)
    l2 k hk, laneV_put _ p1 t1 w0 (show p1 < v.shard_count.val by omega) l1 k hk,
    laneV_put _ p0 t0 hv (by omega) l0 k hk]

theorem ifs_02 {α : Type} (i p0 p1 p2 p3 : Nat) (o1 : p0 < p1) (o2 : p1 < p2) (o3 : p2 < p3)
    (e0 e1 e2 e3 z X Y : α) :
    (if i = p3 then e3 else if i = p2 then Y else if i = p1 then e1 else if i = p0 then X else z) =
      if i = p0 then X else if i = p2 then Y else
        (if i = p3 then e3 else if i = p2 then e2 else if i = p1 then e1 else if i = p0 then e0
          else z) := by
  have n01 : ¬ p0 = p1 := by omega
  have n02 : ¬ p0 = p2 := by omega
  have n03 : ¬ p0 = p3 := by omega
  have n10 : ¬ p1 = p0 := by omega
  have n12 : ¬ p1 = p2 := by omega
  have n13 : ¬ p1 = p3 := by omega
  have n20 : ¬ p2 = p0 := by omega
  have n21 : ¬ p2 = p1 := by omega
  have n23 : ¬ p2 = p3 := by omega
  have n30 : ¬ p3 = p0 := by omega
  have n31 : ¬ p3 = p1 := by omega
  have n32 : ¬ p3 = p2 := by omega
  by_cases c0 : i = p0 <;> by_cases c1 : i = p1 <;> by_cases c2 : i = p2 <;>
    by_cases c3 : i = p3 <;>
    first | (exfalso; omega) | simp only [c0, c1, c2, c3, ite_true, ite_false,
      n01, n02, n03, n10, n12, n13, n20, n21, n23, n30, n31, n32]

theorem ifs_13 {α : Type} (i p0 p1 p2 p3 : Nat) (o1 : p0 < p1) (o2 : p1 < p2) (o3 : p2 < p3)
    (e0 e1 e2 e3 z X Y : α) :
    (if i = p3 then Y else if i = p2 then e2 else if i = p1 then X else if i = p0 then e0 else z) =
      if i = p1 then X else if i = p3 then Y else
        (if i = p3 then e3 else if i = p2 then e2 else if i = p1 then e1 else if i = p0 then e0
          else z) := by
  have n01 : ¬ p0 = p1 := by omega
  have n02 : ¬ p0 = p2 := by omega
  have n03 : ¬ p0 = p3 := by omega
  have n10 : ¬ p1 = p0 := by omega
  have n12 : ¬ p1 = p2 := by omega
  have n13 : ¬ p1 = p3 := by omega
  have n20 : ¬ p2 = p0 := by omega
  have n21 : ¬ p2 = p1 := by omega
  have n23 : ¬ p2 = p3 := by omega
  have n30 : ¬ p3 = p0 := by omega
  have n31 : ¬ p3 = p1 := by omega
  have n32 : ¬ p3 = p2 := by omega
  by_cases c0 : i = p0 <;> by_cases c1 : i = p1 <;> by_cases c2 : i = p2 <;>
    by_cases c3 : i = p3 <;>
    first | (exfalso; omega) | simp only [c0, c1, c2, c3, ite_true, ite_false,
      n01, n02, n03, n10, n12, n13, n20, n21, n23, n30, n31, n32]

theorem ifs_01 {α : Type} (i p0 p1 p2 p3 : Nat) (o1 : p0 < p1) (o2 : p1 < p2) (o3 : p2 < p3)
    (e0 e1 e2 e3 z X Y : α) :
    (if i = p3 then e3 else if i = p2 then e2 else if i = p1 then Y else if i = p0 then X else z) =
      if i = p0 then X else if i = p1 then Y else
        (if i = p3 then e3 else if i = p2 then e2 else if i = p1 then e1 else if i = p0 then e0
          else z) := by
  have n01 : ¬ p0 = p1 := by omega
  have n02 : ¬ p0 = p2 := by omega
  have n03 : ¬ p0 = p3 := by omega
  have n10 : ¬ p1 = p0 := by omega
  have n12 : ¬ p1 = p2 := by omega
  have n13 : ¬ p1 = p3 := by omega
  have n20 : ¬ p2 = p0 := by omega
  have n21 : ¬ p2 = p1 := by omega
  have n23 : ¬ p2 = p3 := by omega
  have n30 : ¬ p3 = p0 := by omega
  have n31 : ¬ p3 = p1 := by omega
  have n32 : ¬ p3 = p2 := by omega
  by_cases c0 : i = p0 <;> by_cases c1 : i = p1 <;> by_cases c2 : i = p2 <;>
    by_cases c3 : i = p3 <;>
    first | (exfalso; omega) | simp only [c0, c1, c2, c3, ite_true, ite_false,
      n01, n02, n03, n10, n12, n13, n20, n21, n23, n30, n31, n32]

theorem ifs_23 {α : Type} (i p0 p1 p2 p3 : Nat) (o1 : p0 < p1) (o2 : p1 < p2) (o3 : p2 < p3)
    (e0 e1 e2 e3 z X Y : α) :
    (if i = p3 then Y else if i = p2 then X else if i = p1 then e1 else if i = p0 then e0 else z) =
      if i = p2 then X else if i = p3 then Y else
        (if i = p3 then e3 else if i = p2 then e2 else if i = p1 then e1 else if i = p0 then e0
          else z) := by
  have n01 : ¬ p0 = p1 := by omega
  have n02 : ¬ p0 = p2 := by omega
  have n03 : ¬ p0 = p3 := by omega
  have n10 : ¬ p1 = p0 := by omega
  have n12 : ¬ p1 = p2 := by omega
  have n13 : ¬ p1 = p3 := by omega
  have n20 : ¬ p2 = p0 := by omega
  have n21 : ¬ p2 = p1 := by omega
  have n23 : ¬ p2 = p3 := by omega
  have n30 : ¬ p3 = p0 := by omega
  have n31 : ¬ p3 = p1 := by omega
  have n32 : ¬ p3 = p2 := by omega
  by_cases c0 : i = p0 <;> by_cases c1 : i = p1 <;> by_cases c2 : i = p2 <;>
    by_cases c3 : i = p3 <;>
    first | (exfalso; omega) | simp only [c0, c1, c2, c3, ite_true, ite_false,
      n01, n02, n03, n10, n12, n13, n20, n21, n23, n30, n31, n32]

theorem put4_at (v : View) (p0 p1 p2 p3 : Nat) (t0 t1 t2 t3 : Slice Chunk) (hv : WF v)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h3 : p3 < v.shard_count.val)
    (hl : Len4 v.shard_chunk_count.val t0 t1 t2 t3) (k : Nat) (hk : k < lanes v) :
    laneV (put4 v p0 p1 p2 p3 t0 t1 t2 t3) k p0 = elemAt t0.val k ∧
    laneV (put4 v p0 p1 p2 p3 t0 t1 t2 t3) k p1 = elemAt t1.val k ∧
    laneV (put4 v p0 p1 p2 p3 t0 t1 t2 t3) k p2 = elemAt t2.val k ∧
    laneV (put4 v p0 p1 p2 p3 t0 t1 t2 t3) k p3 = elemAt t3.val k := by
  simp only [laneV_put4 v p0 p1 p2 p3 t0 t1 t2 t3 hv h01 h12 h23 h3 hl k hk]
  have n (a b : Nat) (h : a < b) : a ≠ b := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ite_eq_right (n _ _ (by omega)), ite_eq_right (n _ _ (by omega)), ite_eq_right (n _ _ h01),
      ite_true]
  · rw [ite_eq_right (n _ _ (by omega)), ite_eq_right (n _ _ h12), ite_true]
  · rw [ite_eq_right (n _ _ h23), ite_true]
  · rw [ite_true]

theorem put4_self (v : View) (p0 p1 p2 p3 : Nat) (t0 t1 t2 t3 : Slice Chunk) (hv : WF v)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h3 : p3 < v.shard_count.val)
    (s0 : IsShard v p0 t0) (s1 : IsShard v p1 t1) (s2 : IsShard v p2 t2) (s3 : IsShard v p3 t3) :
    put4 v p0 p1 p2 p3 t0 t1 t2 t3 = v := by
  unfold put4
  rw [put_self v p0 t0 hv (by omega) s0, put_self v p1 t1 hv (by omega) s1,
    put_self v p2 t2 hv (by omega) s2, put_self v p3 t3 hv h3 s3]

/-! One butterfly on two of the four shards, for each pair that the layers combine. -/

theorem mfbf_02 (t : ExpLog) (v : View) (p0 p1 p2 p3 : Std.Usize) (l : Std.U16) (hv : WF v)
    (o : p0.val < p1.val ∧ p1.val < p2.val ∧ p2.val < p3.val ∧ p3.val < v.shard_count.val)
    (t0 t1 t2 t3 a b : Slice Chunk) (h0 : Len4 v.shard_chunk_count.val t0 t1 t2 t3)
    (ha : a.val.length = v.shard_chunk_count.val) (hb : b.val.length = v.shard_chunk_count.val)
    (k : Nat) (hk : k < lanes v)
    (r : elemAt a.val k = bx t (elemAt t0.val k) (elemAt t2.val k) l ∧
      elemAt b.val k = elemAt t2.val k ^^^ bx t (elemAt t0.val k) (elemAt t2.val k) l) :
    mfbf (els t (put4 v p0.val p1.val p2.val p3.val t0 t1 t2 t3) k) p0 p2 l =
      .ok (els t (put4 v p0.val p1.val p2.val p3.val a t1 b t3) k) := by
  obtain ⟨o1, o2, o3, o4⟩ := o
  have h1 : Len4 v.shard_chunk_count.val a t1 b t3 := by
    obtain ⟨l0, l1, l2, l3⟩ := h0
    exact ⟨ha, l1, hb, l3⟩
  obtain ⟨A0, A1, A2, A3⟩ := put4_at v _ _ _ _ t0 t1 t2 t3 hv o1 o2 o3 o4 h0 k hk
  have L0 := laneV_put4 v _ _ _ _ t0 t1 t2 t3 hv o1 o2 o3 o4 h0 k hk
  have L1 := laneV_put4 v _ _ _ _ a t1 b t3 hv o1 o2 o3 o4 h1 k hk
  apply mfbf_ok t _ _ k p0 p2 l (by show _ < v.shard_count.val; omega)
    (by show _ < v.shard_count.val; omega) (by omega)
    ((put4_upd _ _ _ _ _ _ _ _ _).symm.trans (put4_upd _ _ _ _ _ _ _ _ _))
  intro i _
  rw [A0, A2, ← r.2, ← r.1, L0, L1]
  exact ifs_02 i _ _ _ _ o1 o2 o3 _ _ _ _ _ _ _

theorem mfbf_13 (t : ExpLog) (v : View) (p0 p1 p2 p3 : Std.Usize) (l : Std.U16) (hv : WF v)
    (o : p0.val < p1.val ∧ p1.val < p2.val ∧ p2.val < p3.val ∧ p3.val < v.shard_count.val)
    (t0 t1 t2 t3 a b : Slice Chunk) (h0 : Len4 v.shard_chunk_count.val t0 t1 t2 t3)
    (ha : a.val.length = v.shard_chunk_count.val) (hb : b.val.length = v.shard_chunk_count.val)
    (k : Nat) (hk : k < lanes v)
    (r : elemAt a.val k = bx t (elemAt t1.val k) (elemAt t3.val k) l ∧
      elemAt b.val k = elemAt t3.val k ^^^ bx t (elemAt t1.val k) (elemAt t3.val k) l) :
    mfbf (els t (put4 v p0.val p1.val p2.val p3.val t0 t1 t2 t3) k) p1 p3 l =
      .ok (els t (put4 v p0.val p1.val p2.val p3.val t0 a t2 b) k) := by
  obtain ⟨o1, o2, o3, o4⟩ := o
  have h1 : Len4 v.shard_chunk_count.val t0 a t2 b := by
    obtain ⟨l0, l1, l2, l3⟩ := h0
    exact ⟨l0, ha, l2, hb⟩
  obtain ⟨A0, A1, A2, A3⟩ := put4_at v _ _ _ _ t0 t1 t2 t3 hv o1 o2 o3 o4 h0 k hk
  have L0 := laneV_put4 v _ _ _ _ t0 t1 t2 t3 hv o1 o2 o3 o4 h0 k hk
  have L1 := laneV_put4 v _ _ _ _ t0 a t2 b hv o1 o2 o3 o4 h1 k hk
  apply mfbf_ok t _ _ k p1 p3 l (by show _ < v.shard_count.val; omega)
    (by show _ < v.shard_count.val; omega) (by omega)
    ((put4_upd _ _ _ _ _ _ _ _ _).symm.trans (put4_upd _ _ _ _ _ _ _ _ _))
  intro i _
  rw [A1, A3, ← r.2, ← r.1, L0, L1]
  exact ifs_13 i _ _ _ _ o1 o2 o3 _ _ _ _ _ _ _

theorem mfbf_01 (t : ExpLog) (v : View) (p0 p1 p2 p3 : Std.Usize) (l : Std.U16) (hv : WF v)
    (o : p0.val < p1.val ∧ p1.val < p2.val ∧ p2.val < p3.val ∧ p3.val < v.shard_count.val)
    (t0 t1 t2 t3 a b : Slice Chunk) (h0 : Len4 v.shard_chunk_count.val t0 t1 t2 t3)
    (ha : a.val.length = v.shard_chunk_count.val) (hb : b.val.length = v.shard_chunk_count.val)
    (k : Nat) (hk : k < lanes v)
    (r : elemAt a.val k = bx t (elemAt t0.val k) (elemAt t1.val k) l ∧
      elemAt b.val k = elemAt t1.val k ^^^ bx t (elemAt t0.val k) (elemAt t1.val k) l) :
    mfbf (els t (put4 v p0.val p1.val p2.val p3.val t0 t1 t2 t3) k) p0 p1 l =
      .ok (els t (put4 v p0.val p1.val p2.val p3.val a b t2 t3) k) := by
  obtain ⟨o1, o2, o3, o4⟩ := o
  have h1 : Len4 v.shard_chunk_count.val a b t2 t3 := by
    obtain ⟨l0, l1, l2, l3⟩ := h0
    exact ⟨ha, hb, l2, l3⟩
  obtain ⟨A0, A1, A2, A3⟩ := put4_at v _ _ _ _ t0 t1 t2 t3 hv o1 o2 o3 o4 h0 k hk
  have L0 := laneV_put4 v _ _ _ _ t0 t1 t2 t3 hv o1 o2 o3 o4 h0 k hk
  have L1 := laneV_put4 v _ _ _ _ a b t2 t3 hv o1 o2 o3 o4 h1 k hk
  apply mfbf_ok t _ _ k p0 p1 l (by show _ < v.shard_count.val; omega)
    (by show _ < v.shard_count.val; omega) (by omega)
    ((put4_upd _ _ _ _ _ _ _ _ _).symm.trans (put4_upd _ _ _ _ _ _ _ _ _))
  intro i _
  rw [A0, A1, ← r.2, ← r.1, L0, L1]
  exact ifs_01 i _ _ _ _ o1 o2 o3 _ _ _ _ _ _ _

theorem mfbf_23 (t : ExpLog) (v : View) (p0 p1 p2 p3 : Std.Usize) (l : Std.U16) (hv : WF v)
    (o : p0.val < p1.val ∧ p1.val < p2.val ∧ p2.val < p3.val ∧ p3.val < v.shard_count.val)
    (t0 t1 t2 t3 a b : Slice Chunk) (h0 : Len4 v.shard_chunk_count.val t0 t1 t2 t3)
    (ha : a.val.length = v.shard_chunk_count.val) (hb : b.val.length = v.shard_chunk_count.val)
    (k : Nat) (hk : k < lanes v)
    (r : elemAt a.val k = bx t (elemAt t2.val k) (elemAt t3.val k) l ∧
      elemAt b.val k = elemAt t3.val k ^^^ bx t (elemAt t2.val k) (elemAt t3.val k) l) :
    mfbf (els t (put4 v p0.val p1.val p2.val p3.val t0 t1 t2 t3) k) p2 p3 l =
      .ok (els t (put4 v p0.val p1.val p2.val p3.val t0 t1 a b) k) := by
  obtain ⟨o1, o2, o3, o4⟩ := o
  have h1 : Len4 v.shard_chunk_count.val t0 t1 a b := by
    obtain ⟨l0, l1, l2, l3⟩ := h0
    exact ⟨l0, l1, ha, hb⟩
  obtain ⟨A0, A1, A2, A3⟩ := put4_at v _ _ _ _ t0 t1 t2 t3 hv o1 o2 o3 o4 h0 k hk
  have L0 := laneV_put4 v _ _ _ _ t0 t1 t2 t3 hv o1 o2 o3 o4 h0 k hk
  have L1 := laneV_put4 v _ _ _ _ t0 t1 a b hv o1 o2 o3 o4 h1 k hk
  apply mfbf_ok t _ _ k p2 p3 l (by show _ < v.shard_count.val; omega)
    (by show _ < v.shard_count.val; omega) (by omega)
    ((put4_upd _ _ _ _ _ _ _ _ _).symm.trans (put4_upd _ _ _ _ _ _ _ _ _))
  intro i _
  rw [A2, A3, ← r.2, ← r.1, L0, L1]
  exact ifs_23 i _ _ _ _ o1 o2 o3 _ _ _ _ _ _ _

theorem mibf_02 (t : ExpLog) (v : View) (p0 p1 p2 p3 : Std.Usize) (l : Std.U16) (hv : WF v)
    (o : p0.val < p1.val ∧ p1.val < p2.val ∧ p2.val < p3.val ∧ p3.val < v.shard_count.val)
    (t0 t1 t2 t3 a b : Slice Chunk) (h0 : Len4 v.shard_chunk_count.val t0 t1 t2 t3)
    (ha : a.val.length = v.shard_chunk_count.val) (hb : b.val.length = v.shard_chunk_count.val)
    (k : Nat) (hk : k < lanes v)
    (r : elemAt a.val k = bx t (elemAt t0.val k) (elemAt t2.val k ^^^ elemAt t0.val k) l ∧
      elemAt b.val k = elemAt t2.val k ^^^ elemAt t0.val k) :
    mibf (els t (put4 v p0.val p1.val p2.val p3.val t0 t1 t2 t3) k) p0 p2 l =
      .ok (els t (put4 v p0.val p1.val p2.val p3.val a t1 b t3) k) := by
  obtain ⟨o1, o2, o3, o4⟩ := o
  have h1 : Len4 v.shard_chunk_count.val a t1 b t3 := by
    obtain ⟨l0, l1, l2, l3⟩ := h0
    exact ⟨ha, l1, hb, l3⟩
  obtain ⟨A0, A1, A2, A3⟩ := put4_at v _ _ _ _ t0 t1 t2 t3 hv o1 o2 o3 o4 h0 k hk
  have L0 := laneV_put4 v _ _ _ _ t0 t1 t2 t3 hv o1 o2 o3 o4 h0 k hk
  have L1 := laneV_put4 v _ _ _ _ a t1 b t3 hv o1 o2 o3 o4 h1 k hk
  apply mibf_ok t _ _ k p0 p2 l (by show _ < v.shard_count.val; omega)
    (by show _ < v.shard_count.val; omega) (by omega)
    ((put4_upd _ _ _ _ _ _ _ _ _).symm.trans (put4_upd _ _ _ _ _ _ _ _ _))
  intro i _
  rw [A0, A2, ← r.1, ← r.2, L0, L1]
  exact ifs_02 i _ _ _ _ o1 o2 o3 _ _ _ _ _ _ _

theorem mibf_13 (t : ExpLog) (v : View) (p0 p1 p2 p3 : Std.Usize) (l : Std.U16) (hv : WF v)
    (o : p0.val < p1.val ∧ p1.val < p2.val ∧ p2.val < p3.val ∧ p3.val < v.shard_count.val)
    (t0 t1 t2 t3 a b : Slice Chunk) (h0 : Len4 v.shard_chunk_count.val t0 t1 t2 t3)
    (ha : a.val.length = v.shard_chunk_count.val) (hb : b.val.length = v.shard_chunk_count.val)
    (k : Nat) (hk : k < lanes v)
    (r : elemAt a.val k = bx t (elemAt t1.val k) (elemAt t3.val k ^^^ elemAt t1.val k) l ∧
      elemAt b.val k = elemAt t3.val k ^^^ elemAt t1.val k) :
    mibf (els t (put4 v p0.val p1.val p2.val p3.val t0 t1 t2 t3) k) p1 p3 l =
      .ok (els t (put4 v p0.val p1.val p2.val p3.val t0 a t2 b) k) := by
  obtain ⟨o1, o2, o3, o4⟩ := o
  have h1 : Len4 v.shard_chunk_count.val t0 a t2 b := by
    obtain ⟨l0, l1, l2, l3⟩ := h0
    exact ⟨l0, ha, l2, hb⟩
  obtain ⟨A0, A1, A2, A3⟩ := put4_at v _ _ _ _ t0 t1 t2 t3 hv o1 o2 o3 o4 h0 k hk
  have L0 := laneV_put4 v _ _ _ _ t0 t1 t2 t3 hv o1 o2 o3 o4 h0 k hk
  have L1 := laneV_put4 v _ _ _ _ t0 a t2 b hv o1 o2 o3 o4 h1 k hk
  apply mibf_ok t _ _ k p1 p3 l (by show _ < v.shard_count.val; omega)
    (by show _ < v.shard_count.val; omega) (by omega)
    ((put4_upd _ _ _ _ _ _ _ _ _).symm.trans (put4_upd _ _ _ _ _ _ _ _ _))
  intro i _
  rw [A1, A3, ← r.1, ← r.2, L0, L1]
  exact ifs_13 i _ _ _ _ o1 o2 o3 _ _ _ _ _ _ _

theorem mibf_01 (t : ExpLog) (v : View) (p0 p1 p2 p3 : Std.Usize) (l : Std.U16) (hv : WF v)
    (o : p0.val < p1.val ∧ p1.val < p2.val ∧ p2.val < p3.val ∧ p3.val < v.shard_count.val)
    (t0 t1 t2 t3 a b : Slice Chunk) (h0 : Len4 v.shard_chunk_count.val t0 t1 t2 t3)
    (ha : a.val.length = v.shard_chunk_count.val) (hb : b.val.length = v.shard_chunk_count.val)
    (k : Nat) (hk : k < lanes v)
    (r : elemAt a.val k = bx t (elemAt t0.val k) (elemAt t1.val k ^^^ elemAt t0.val k) l ∧
      elemAt b.val k = elemAt t1.val k ^^^ elemAt t0.val k) :
    mibf (els t (put4 v p0.val p1.val p2.val p3.val t0 t1 t2 t3) k) p0 p1 l =
      .ok (els t (put4 v p0.val p1.val p2.val p3.val a b t2 t3) k) := by
  obtain ⟨o1, o2, o3, o4⟩ := o
  have h1 : Len4 v.shard_chunk_count.val a b t2 t3 := by
    obtain ⟨l0, l1, l2, l3⟩ := h0
    exact ⟨ha, hb, l2, l3⟩
  obtain ⟨A0, A1, A2, A3⟩ := put4_at v _ _ _ _ t0 t1 t2 t3 hv o1 o2 o3 o4 h0 k hk
  have L0 := laneV_put4 v _ _ _ _ t0 t1 t2 t3 hv o1 o2 o3 o4 h0 k hk
  have L1 := laneV_put4 v _ _ _ _ a b t2 t3 hv o1 o2 o3 o4 h1 k hk
  apply mibf_ok t _ _ k p0 p1 l (by show _ < v.shard_count.val; omega)
    (by show _ < v.shard_count.val; omega) (by omega)
    ((put4_upd _ _ _ _ _ _ _ _ _).symm.trans (put4_upd _ _ _ _ _ _ _ _ _))
  intro i _
  rw [A0, A1, ← r.1, ← r.2, L0, L1]
  exact ifs_01 i _ _ _ _ o1 o2 o3 _ _ _ _ _ _ _

theorem mibf_23 (t : ExpLog) (v : View) (p0 p1 p2 p3 : Std.Usize) (l : Std.U16) (hv : WF v)
    (o : p0.val < p1.val ∧ p1.val < p2.val ∧ p2.val < p3.val ∧ p3.val < v.shard_count.val)
    (t0 t1 t2 t3 a b : Slice Chunk) (h0 : Len4 v.shard_chunk_count.val t0 t1 t2 t3)
    (ha : a.val.length = v.shard_chunk_count.val) (hb : b.val.length = v.shard_chunk_count.val)
    (k : Nat) (hk : k < lanes v)
    (r : elemAt a.val k = bx t (elemAt t2.val k) (elemAt t3.val k ^^^ elemAt t2.val k) l ∧
      elemAt b.val k = elemAt t3.val k ^^^ elemAt t2.val k) :
    mibf (els t (put4 v p0.val p1.val p2.val p3.val t0 t1 t2 t3) k) p2 p3 l =
      .ok (els t (put4 v p0.val p1.val p2.val p3.val t0 t1 a b) k) := by
  obtain ⟨o1, o2, o3, o4⟩ := o
  have h1 : Len4 v.shard_chunk_count.val t0 t1 a b := by
    obtain ⟨l0, l1, l2, l3⟩ := h0
    exact ⟨l0, l1, ha, hb⟩
  obtain ⟨A0, A1, A2, A3⟩ := put4_at v _ _ _ _ t0 t1 t2 t3 hv o1 o2 o3 o4 h0 k hk
  have L0 := laneV_put4 v _ _ _ _ t0 t1 t2 t3 hv o1 o2 o3 o4 h0 k hk
  have L1 := laneV_put4 v _ _ _ _ t0 t1 a b hv o1 o2 o3 o4 h1 k hk
  apply mibf_ok t _ _ k p2 p3 l (by show _ < v.shard_count.val; omega)
    (by show _ < v.shard_count.val; omega) (by omega)
    ((put4_upd _ _ _ _ _ _ _ _ _).symm.trans (put4_upd _ _ _ _ _ _ _ _ _))
  intro i _
  rw [A2, A3, ← r.1, ← r.2, L0, L1]
  exact ifs_23 i _ _ _ _ o1 o2 o3 _ _ _ _ _ _ _

/-- Two FFT layers on four shards. -/
theorem fft_quad_ok (e : Eng) (t : ExpLog) (he : EngineOk e t) (v : View) (pos dist : Std.Usize)
    (l01 l23 l02 : Std.U16) (hv : WF v) (hd : 0 < dist.val)
    (hi : pos.val + 3 * dist.val < v.shard_count.val) :
    ∃ v' back, engine.engine_scalar.Scalar.fft_butterfly_two_layers e v pos dist l01 l23 l02 =
        .ok (v', back) ∧ Upd v v' ∧ Back v back ∧ ∀ k < lanes v,
      formal.environment.model.elements.Elements.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelTransformQuads.fft_quad (els t v k) pos dist l01 l23 l02 = .ok (els t v' k) := by
  have hn := v.shard_count.hBounds
  obtain ⟨p1, hp1, hp1v⟩ := add_ok pos dist (by scalar_tac)
  obtain ⟨p2, hp2, hp2v⟩ := add_ok p1 dist (by scalar_tac)
  obtain ⟨p3, hp3, hp3v⟩ := add_ok p2 dist (by scalar_tac)
  have q2 : pos.val + 2 * dist.val = p2.val := by omega
  have q3 : pos.val + 3 * dist.val = p3.val := by omega
  have o : pos.val < p1.val ∧ p1.val < p2.val ∧ p2.val < p3.val ∧ p3.val < v.shard_count.val := by
    omega
  obtain ⟨s0, s1, s2, s3, back, back1, e0, i0, i1, i2, i3, hb, hb1⟩ := dist4_ok v pos dist hv hd hi
  rw [← hp1v] at i1 hb
  rw [q2] at i2 hb
  rw [q3] at i3 hb
  obtain ⟨a0, a2, f1, la0, la2, r1⟩ := pfbf_ok e t he s0 s2 l02 _ i0.1 i2.1
  obtain ⟨a1, a3, f2, la1, la3, r2⟩ := pfbf_ok e t he s1 s3 l02 _ i1.1 i3.1
  obtain ⟨b0, b1, f3, lb0, lb1, r3⟩ := pfbf_ok e t he a0 a1 l01 _ la0 la1
  obtain ⟨b2, b3, f4, lb2, lb3, r4⟩ := pfbf_ok e t he a2 a3 l23 _ la2 la3
  refine ⟨put4 v pos.val p1.val p2.val p3.val b0 b1 b2 b3, fun u => { v with data := u.data },
    ?_, put4_upd _ _ _ _ _ _ _ _ _, fun _ => rfl, fun k hk => ?_⟩
  · rw [pfft_two_layers_eq, e0]
    simp only [Std.bind_ok, uncurry_apply_pair, f1, f2, f3, f4, hb1.data]
    rw [hb b0 b1 b2 b3 lb0 lb1 lb2 lb3]
    rfl
  · have hs := put4_self v pos.val p1.val p2.val p3.val s0 s1 s2 s3 hv o.1 o.2.1 o.2.2.1 o.2.2.2
      i0 i1 i2 i3
    have g1 := mfbf_02 t v pos p1 p2 p3 l02 hv o s0 s1 s2 s3 a0 a2
      ⟨i0.1, i1.1, i2.1, i3.1⟩ la0 la2 k hk (r1 k hk)
    rw [hs] at g1
    have g2 := mfbf_13 t v pos p1 p2 p3 l02 hv o a0 s1 a2 s3 a1 a3
      ⟨la0, i1.1, la2, i3.1⟩ la1 la3 k hk (r2 k hk)
    have g3 := mfbf_01 t v pos p1 p2 p3 l01 hv o a0 a1 a2 a3 b0 b1
      ⟨la0, la1, la2, la3⟩ lb0 lb1 k hk (r3 k hk)
    have g4 := mfbf_23 t v pos p1 p2 p3 l23 hv o b0 b1 a2 a3 b2 b3
      ⟨lb0, lb1, la2, la3⟩ lb2 lb3 k hk (r4 k hk)
    rw [mfft_two_layers_eq]
    simp only [hp1, hp2, hp3, Std.bind_ok, g1, g2, g3, g4]

/-- Two IFFT layers on four shards. -/
theorem ifft_quad_ok (e : Eng) (t : ExpLog) (he : EngineOk e t) (v : View) (pos dist : Std.Usize)
    (l01 l23 l02 : Std.U16) (hv : WF v) (hd : 0 < dist.val)
    (hi : pos.val + 3 * dist.val < v.shard_count.val) :
    ∃ v' back, engine.engine_scalar.Scalar.ifft_butterfly_two_layers e v pos dist l01 l23 l02 =
        .ok (v', back) ∧ Upd v v' ∧ Back v back ∧ ∀ k < lanes v,
      formal.environment.model.elements.Elements.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelTransformQuads.ifft_quad (els t v k) pos dist l01 l23 l02 = .ok (els t v' k) := by
  have hn := v.shard_count.hBounds
  obtain ⟨p1, hp1, hp1v⟩ := add_ok pos dist (by scalar_tac)
  obtain ⟨p2, hp2, hp2v⟩ := add_ok p1 dist (by scalar_tac)
  obtain ⟨p3, hp3, hp3v⟩ := add_ok p2 dist (by scalar_tac)
  have q2 : pos.val + 2 * dist.val = p2.val := by omega
  have q3 : pos.val + 3 * dist.val = p3.val := by omega
  have o : pos.val < p1.val ∧ p1.val < p2.val ∧ p2.val < p3.val ∧ p3.val < v.shard_count.val := by
    omega
  obtain ⟨s0, s1, s2, s3, back, back1, e0, i0, i1, i2, i3, hb, hb1⟩ := dist4_ok v pos dist hv hd hi
  rw [← hp1v] at i1 hb
  rw [q2] at i2 hb
  rw [q3] at i3 hb
  obtain ⟨a0, a1, f1, la0, la1, r1⟩ := pibf_ok e t he s0 s1 l01 _ i0.1 i1.1
  obtain ⟨a2, a3, f2, la2, la3, r2⟩ := pibf_ok e t he s2 s3 l23 _ i2.1 i3.1
  obtain ⟨b0, b2, f3, lb0, lb2, r3⟩ := pibf_ok e t he a0 a2 l02 _ la0 la2
  obtain ⟨b1, b3, f4, lb1, lb3, r4⟩ := pibf_ok e t he a1 a3 l02 _ la1 la3
  refine ⟨put4 v pos.val p1.val p2.val p3.val b0 b1 b2 b3, fun u => { v with data := u.data },
    ?_, put4_upd _ _ _ _ _ _ _ _ _, fun _ => rfl, fun k hk => ?_⟩
  · rw [pifft_two_layers_eq, e0]
    simp only [Std.bind_ok, uncurry_apply_pair, f1, f2, f3, f4, hb1.data]
    rw [hb b0 b1 b2 b3 lb0 lb1 lb2 lb3]
    rfl
  · have hs := put4_self v pos.val p1.val p2.val p3.val s0 s1 s2 s3 hv o.1 o.2.1 o.2.2.1 o.2.2.2
      i0 i1 i2 i3
    have g1 := mibf_01 t v pos p1 p2 p3 l01 hv o s0 s1 s2 s3 a0 a1
      ⟨i0.1, i1.1, i2.1, i3.1⟩ la0 la1 k hk (r1 k hk)
    rw [hs] at g1
    have g2 := mibf_23 t v pos p1 p2 p3 l23 hv o a0 a1 s2 s3 a2 a3
      ⟨la0, la1, i2.1, i3.1⟩ la2 la3 k hk (r2 k hk)
    have g3 := mibf_02 t v pos p1 p2 p3 l02 hv o a0 a1 a2 a3 b0 b2
      ⟨la0, la1, la2, la3⟩ lb0 lb2 k hk (r3 k hk)
    have g4 := mibf_13 t v pos p1 p2 p3 l02 hv o b0 a1 b2 a3 b1 b3
      ⟨lb0, la1, lb2, la3⟩ lb1 lb3 k hk (r4 k hk)
    rw [mifft_two_layers_eq]
    simp only [hp1, hp2, hp3, Std.bind_ok, g1, g2, g3, g4]

end
end
end commonware_cryptography.reed_solomon.production
