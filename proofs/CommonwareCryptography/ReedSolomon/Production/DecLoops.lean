module
public import CommonwareCryptography.ReedSolomon.Production.DecBits

/-! # The loops of the decoders

Production's decoders scale the received shards and reveal the missing ones in loops, of which the
extraction has one copy for each use. `ScaleLoop` and `RevealLoop` say that a loop does to every
lane what the model's `scale_received` and `reveal_missing` do. `scaleLoop_of` and
`revealLoop_of` prove them from the unfolding of the loop, and `chain_ok` puts the steps of a
decode together. Checked; nothing here is trusted. -/

namespace commonware_cryptography.reed_solomon.production
open Aeneas Aeneas.Std LawfulCheck
@[expose] public section
noncomputable section

abbrev Data := Slice Chunk
abbrev URange := core.ops.range.Range Std.Usize

/-- The model's flags as `Received`. -/
abbrev RInst := low.RInst

abbrev mScale := @formal.environment.model.schedule.scale_received_loop Work MFlags WInst RInst
abbrev mReveal := @formal.environment.model.schedule.reveal_missing_loop Work MFlags WInst RInst

/-! ## Single steps -/

theorem mul_step (e : Eng) (t : ExpLog) (sk : SkewT) (he : EngineOk e t) (v : View)
    (i : Std.Usize) (l : Std.U16) (hv : WF v) (hi : i.val < v.shard_count.val) :
    ∃ s back back1 s1, indexMut v i = .ok (s, back, back1) ∧ Back v back1 ∧
      SInst.mul e s l = .ok s1 ∧ Upd v (back s1) ∧
      Refines t sk v (back s1) (fun x => WInst.mul x i l) := by
  obtain ⟨⟨s, back, back1⟩, e1, h⟩ := exists_of_spec (index_mut_mul.lanes e t sk he v i l hv hi)
  simp only [WP.uncurry'_pair] at h
  obtain ⟨s1, e2, h2, h3⟩ := exists_of_spec h.2
  exact ⟨s, back, back1, s1, e1, h.1, e2, h2, h3⟩

theorem clear_step (t : ExpLog) (sk : SkewT) (v : View)
    (i : Std.Usize) (hv : WF v) (hi : i.val < v.shard_count.val) :
    ∃ s back back1 s1, indexMut v i = .ok (s, back, back1) ∧ Back v back1 ∧
      core.slice.Slice.fill CloneChunk s zeroChunk = .ok s1 ∧ Upd v (back s1) ∧
      Refines t sk v (back s1) (fun x => WInst.clear x i) := by
  obtain ⟨⟨s, back, back1⟩, e1, h⟩ := exists_of_spec (index_mut_clear.lanes t sk v i hv hi)
  simp only [WP.uncurry'_pair] at h
  obtain ⟨s1, e2, h2, h3⟩ := exists_of_spec h.2
  exact ⟨s, back, back1, s1, e1, h.1, e2, h2, h3⟩

theorem slice16_index_ok (s : Slice Std.U16) (i : Std.Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = .ok s.val[i.val]! := by
  obtain ⟨x, e, hx⟩ := exists_of_spec (Slice.index_usize_spec s i h)
  rw [e, hx, getElem!_pos s.val i.val h]

theorem neg_log_ok (x : Std.U16) : ∃ y : Std.U16, (engine.GF_MODULUS - x : RustM Std.U16) = .ok y ∧
    y.val = 65535 - x.val := by
  have hx : x.val ≤ 65535 := by scalar_tac
  have hm : (engine.GF_MODULUS : Std.U16).val = 65535 := by simp [engine.GF_MODULUS]
  obtain ⟨z, h1, h2⟩ := exists_of_spec (U16.sub_spec (x := engine.GF_MODULUS) (y := x) (by omega))
  exact ⟨z, h1, by omega⟩

/-! ## The loop that scales the received shards -/

/-- What a pass over `it` returns: the new view, with the data it gives back. -/
def ScaleLoop (t : ExpLog) (sk : SkewT) (fl : Bits) (er : Slice Std.U16)
    (F : URange → (View → Data) → View →
      RustM (Std.Usize × Std.Usize × Data × (Data → Data))) : Prop :=
  ∀ (v : View) (it : URange) (back : View → Data), WF v → it.end.val ≤ v.shard_count.val →
    it.end.val ≤ er.val.length →
    ∃ v' bk, F it back v = .ok (v'.shard_count, v'.shard_chunk_count, v'.data, bk) ∧ Upd v v' ∧
      (∀ s, bk s = back { v with data := s }) ∧
      Refines t sk v v' (fun x => mScale x er (flagsOf fl) it.end it.start)

/-- The body of the loop, as extracted. -/
def scaleBody (e : Eng) (fl : Bits) (er : Slice Std.U16)
    (F : URange → (View → Data) → View →
      RustM (Std.Usize × Std.Usize × Data × (Data → Data)))
    (iter : URange) (back : View → Data) (work : View) :
    RustM (Std.Usize × Std.Usize × Data × (Data → Data)) := do
  let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    .ok (work.shard_count, work.shard_chunk_count, work.data,
      fun s => back { work with data := s })
  | some i =>
    let b ← bitIndex fl i
    if b
    then
      let (s, index_mut_back, index_mut_back1) ← indexMut work i
      let i1 ← Slice.index_usize er i
      let s1 ← SInst.mul e s i1
      let work1 := index_mut_back s1
      F iter1 (fun (srm : View) => back { work with data := (index_mut_back1 srm).data }) work1
    else
      let (s, index_mut_back, index_mut_back1) ← indexMut work i
      let a := Array.repeat 64#usize 0#u8
      let s1 ← core.slice.Slice.fill CloneChunk s a
      let work1 := index_mut_back s1
      F iter1 (fun (srm : View) => back { work with data := (index_mut_back1 srm).data }) work1

theorem mScale_stop (x : Work) (er : Slice Std.U16) (f : MFlags) (stop i : Std.Usize)
    (h : stop.val ≤ i.val) : mScale x er f stop i = .ok x := by
  unfold mScale formal.environment.model.schedule.scale_received_loop
  rw [ite_eq_right (show ¬ i < stop by scalar_tac)]

theorem mScale_step (x x1 : Work) (er : Slice Std.U16) (fl : Bits) (stop i i1 : Std.Usize)
    (h : i.val < stop.val) (h1 : i1.val = i.val + 1) (hl : i.val < er.val.length)
    (hx : (if bit fl i.val then WInst.mul x i er.val[i.val]! else WInst.clear x i) = .ok x1) :
    mScale x er (flagsOf fl) stop i = mScale x1 er (flagsOf fl) stop i1 := by
  conv_lhs => unfold mScale formal.environment.model.schedule.scale_received_loop
  rw [ite_eq_left (show i < stop by scalar_tac)]
  obtain ⟨s', g, gv⟩ := add_ok i 1#usize (by scalar_tac)
  have : s' = i1 := UScalar.eq_of_val_eq (by rw [gv, h1]; rfl)
  subst this
  refine bind_eq (flags_received fl i) ?_
  refine bind_eq (x := x1) ?_ ?_
  · cases hb : bit fl i.val
    · rw [hb] at hx
      exact hx
    · rw [hb] at hx
      simp only [ite_true] at hx ⊢
      exact bind_eq (slice16_index_ok er i hl) hx
  · exact bind_eq g rfl

theorem scaleLoop_of (e : Eng) (t : ExpLog) (sk : SkewT) (he : EngineOk e t) (fl : Bits)
    (er : Slice Std.U16) (F) (hF : ∀ it back v, F it back v = scaleBody e fl er F it back v) :
    ScaleLoop t sk fl er F := by
  intro v it back hv hs hl
  generalize hn : it.end.val - it.start.val = n
  induction n generalizing v it back with
  | zero =>
    refine ⟨v, fun s => back { v with data := s }, ?_, Upd.refl v, fun _ => rfl, fun k hk => ?_⟩
    · rw [hF]
      exact bind_eq (range_next_none it (by omega)) rfl
    · exact mScale_stop _ _ _ _ _ (by omega)
  | succ n ih =>
    have hlt : it.start.val < it.end.val := by omega
    obtain ⟨s, hsv, hnext⟩ := range_next_some it hlt
    cases hb : bit fl it.start.val with
    | true =>
      obtain ⟨d, bk, bk1, d1, e1, b1, e2, u1, r1⟩ := mul_step e t sk he v it.start
        (er.val[it.start.val]!) hv (by omega)
      obtain ⟨v2, bk2, e3, u2, b2, r2⟩ := ih (bk d1) { start := s, «end» := it.end }
        (fun srm => back { v with data := (bk1 srm).data }) (u1.wf hv)
        (by rw [u1.1]; exact hs) hl (by dsimp only; omega)
      refine ⟨v2, bk2, ?_, u1.trans u2, fun x => ?_, fun k hk => ?_⟩
      · rw [hF]
        refine bind_eq hnext ?_
        refine bind_eq (bit_index_ok fl it.start) ?_
        rw [hb]
        refine bind_eq e1 ?_
        refine bind_eq (slice16_index_ok er it.start (by omega)) ?_
        exact bind_eq e2 e3
      · rw [b2, b1.data]
      · show mScale _ _ _ _ _ = _
        rw [mScale_step _ (work t sk (bk d1) k) er fl _ _ s hlt hsv (by omega)
          (by rw [hb]; exact r1 k hk)]
        exact r2 k (by rw [u1.lanes]; exact hk)
    | false =>
      obtain ⟨d, bk, bk1, d1, e1, b1, e2, u1, r1⟩ := clear_step t sk v it.start hv (by omega)
      obtain ⟨v2, bk2, e3, u2, b2, r2⟩ := ih (bk d1) { start := s, «end» := it.end }
        (fun srm => back { v with data := (bk1 srm).data }) (u1.wf hv)
        (by rw [u1.1]; exact hs) hl (by dsimp only; omega)
      refine ⟨v2, bk2, ?_, u1.trans u2, fun x => ?_, fun k hk => ?_⟩
      · rw [hF]
        refine bind_eq hnext ?_
        refine bind_eq (bit_index_ok fl it.start) ?_
        rw [hb]
        refine bind_eq e1 ?_
        exact bind_eq e2 e3
      · rw [b2, b1.data]
      · show mScale _ _ _ _ _ = _
        rw [mScale_step _ (work t sk (bk d1) k) er fl _ _ s hlt hsv (by omega)
          (by rw [hb]; exact r1 k hk)]
        exact r2 k (by rw [u1.lanes]; exact hk)

/-! ## The loop that reveals the missing shards -/

/-- As `ScaleLoop`, for the loops that reveal. The extraction of the last loop returns the data
only, so `ret` says what the loop returns. -/
def RevealLoop (t : ExpLog) (sk : SkewT) (fl : Bits) (er : Slice Std.U16) {α : Type}
    (ret : View → (Data → Data) → α)
    (F : URange → (View → Data) → View → RustM α) : Prop :=
  ∀ (v : View) (it : URange) (back : View → Data), WF v → it.end.val ≤ v.shard_count.val →
    it.end.val ≤ er.val.length →
    ∃ v' bk, F it back v = .ok (ret v' bk) ∧ Upd v v' ∧
      (∀ s, bk s = back { v with data := s }) ∧
      Refines t sk v v' (fun x => mReveal x er (flagsOf fl) it.end it.start)

/-- The body of the loop, as extracted. -/
def revealBody (e : Eng) (fl : Bits) (er : Slice Std.U16) {α : Type}
    (ret : View → (Data → Data) → α) (F : URange → (View → Data) → View → RustM α)
    (iter : URange) (back : View → Data) (work : View) : RustM α := do
  let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => .ok (ret work (fun s => back { work with data := s }))
  | some i =>
    let b ← bitIndex fl i
    if b
    then
      F iter1 (fun (srm : View) =>
        let ⟨ _, _, s ⟩ := srm
        back { work with data := s }) work
    else
      let (s, index_mut_back, index_mut_back1) ← indexMut work i
      let i1 ← Slice.index_usize er i
      let i2 ← engine.GF_MODULUS - i1
      let s1 ← SInst.mul e s i2
      let work1 := index_mut_back s1
      F iter1 (fun (srm : View) => back { work with data := (index_mut_back1 srm).data }) work1

theorem mReveal_stop (x : Work) (er : Slice Std.U16) (f : MFlags) (stop i : Std.Usize)
    (h : stop.val ≤ i.val) : mReveal x er f stop i = .ok x := by
  unfold mReveal formal.environment.model.schedule.reveal_missing_loop
  rw [ite_eq_right (show ¬ i < stop by scalar_tac)]

theorem mReveal_step (x x1 : Work) (er : Slice Std.U16) (fl : Bits) (stop i i1 : Std.Usize)
    (l : Std.U16) (h : i.val < stop.val) (h1 : i1.val = i.val + 1) (hl : i.val < er.val.length)
    (hn : (engine.GF_MODULUS - er.val[i.val]! : RustM Std.U16) = .ok l)
    (hx : (if bit fl i.val then .ok x else WInst.mul x i l) = .ok x1) :
    mReveal x er (flagsOf fl) stop i = mReveal x1 er (flagsOf fl) stop i1 := by
  conv_lhs => unfold mReveal formal.environment.model.schedule.reveal_missing_loop
  rw [ite_eq_left (show i < stop by scalar_tac)]
  obtain ⟨s', g, gv⟩ := add_ok i 1#usize (by scalar_tac)
  have : s' = i1 := UScalar.eq_of_val_eq (by rw [gv, h1]; rfl)
  subst this
  refine bind_eq (flags_received fl i) ?_
  refine bind_eq (x := x1) ?_ ?_
  · cases hb : bit fl i.val
    · rw [hb] at hx
      exact bind_eq (slice16_index_ok er i hl) (bind_eq hn hx)
    · rw [hb] at hx
      exact hx
  · exact bind_eq g rfl

theorem revealLoop_of (e : Eng) (t : ExpLog) (sk : SkewT) (he : EngineOk e t) (fl : Bits)
    (er : Slice Std.U16) {α : Type} (ret : View → (Data → Data) → α) (F)
    (hF : ∀ it back v, F it back v = revealBody e fl er ret F it back v) :
    RevealLoop t sk fl er ret F := by
  intro v it back hv hs hl
  generalize hn : it.end.val - it.start.val = n
  induction n generalizing v it back with
  | zero =>
    refine ⟨v, fun s => back { v with data := s }, ?_, Upd.refl v, fun _ => rfl, fun k hk => ?_⟩
    · rw [hF]
      exact bind_eq (range_next_none it (by omega)) rfl
    · exact mReveal_stop _ _ _ _ _ (by omega)
  | succ n ih =>
    have hlt : it.start.val < it.end.val := by omega
    obtain ⟨s, hsv, hnext⟩ := range_next_some it hlt
    obtain ⟨l, hl1, -⟩ := neg_log_ok (er.val[it.start.val]!)
    cases hb : bit fl it.start.val with
    | true =>
      obtain ⟨v2, bk2, e3, u2, b2, r2⟩ := ih v { start := s, «end» := it.end }
        (fun srm => back { v with data := srm.data }) hv hs hl (by dsimp only; omega)
      refine ⟨v2, bk2, ?_, u2, fun x => ?_, fun k hk => ?_⟩
      · rw [hF]
        refine bind_eq hnext ?_
        refine bind_eq (bit_index_ok fl it.start) ?_
        rw [hb]
        exact e3
      · rw [b2]
      · show mReveal _ _ _ _ _ = _
        rw [mReveal_step _ (work t sk v k) er fl _ _ s l hlt hsv (by omega) hl1
          (by rw [hb]; rfl)]
        exact r2 k hk
    | false =>
      obtain ⟨d, bk, bk1, d1, e1, b1, e2, u1, r1⟩ := mul_step e t sk he v it.start l hv (by omega)
      obtain ⟨v2, bk2, e3, u2, b2, r2⟩ := ih (bk d1) { start := s, «end» := it.end }
        (fun srm => back { v with data := (bk1 srm).data }) (u1.wf hv)
        (by rw [u1.1]; exact hs) hl (by dsimp only; omega)
      refine ⟨v2, bk2, ?_, u1.trans u2, fun x => ?_, fun k hk => ?_⟩
      · rw [hF]
        refine bind_eq hnext ?_
        refine bind_eq (bit_index_ok fl it.start) ?_
        rw [hb]
        refine bind_eq e1 ?_
        refine bind_eq (slice16_index_ok er it.start (by omega)) ?_
        refine bind_eq hl1 ?_
        exact bind_eq e2 e3
      · rw [b2, b1.data]
      · show mReveal _ _ _ _ _ = _
        rw [mReveal_step _ (work t sk (bk d1) k) er fl _ _ s l hlt hsv (by omega) hl1
          (by rw [hb]; exact r1 k hk)]
        exact r2 k (by rw [u1.lanes]; exact hk)

/-! ## The loops of the extraction -/

/-- What the loops return that are not the last. -/
abbrev ret4 (v : View) (bk : Data → Data) : Std.Usize × Std.Usize × Data × (Data → Data) :=
  (v.shard_count, v.shard_chunk_count, v.data, bk)

abbrev ret2 (v : View) (bk : Data → Data) : Data × (Data → Data) := (v.data, bk)

section
variable (e : Eng) (t : ExpLog) (sk : SkewT) (he : EngineOk e t) (fl : Bits) (er : Slice Std.U16)
include he
open rate.rate_high rate.rate_low

theorem high_loop0 : ScaleLoop t sk fl er
    (fun it back v => HighRateDecoder.decode_impl_loop0 SInst it back e v fl er) :=
  scaleLoop_of e t sk he fl er _ (fun it back v => by
    conv_lhs => unfold HighRateDecoder.decode_impl_loop0
    rfl)

theorem high_loop1 : ScaleLoop t sk fl er
    (fun it back v => HighRateDecoder.decode_impl_loop1 SInst it back e v fl er) :=
  scaleLoop_of e t sk he fl er _ (fun it back v => by
    conv_lhs => unfold HighRateDecoder.decode_impl_loop1
    rfl)

theorem high_loop2 : RevealLoop t sk fl er ret4
    (fun it back v => HighRateDecoder.decode_impl_loop2 SInst it back e v fl er) :=
  revealLoop_of e t sk he fl er _ _ (fun it back v => by
    conv_lhs => unfold HighRateDecoder.decode_impl_loop2
    rfl)

theorem high_loop3 : RevealLoop t sk fl er ret2
    (fun it back v => HighRateDecoder.decode_impl_loop3 SInst it back e v fl er) :=
  revealLoop_of e t sk he fl er _ _ (fun it back v => by
    conv_lhs => unfold HighRateDecoder.decode_impl_loop3
    rfl)

theorem low_loop0 : ScaleLoop t sk fl er
    (fun it back v => LowRateDecoder.decode_impl_loop0 SInst it back e fl v er) :=
  scaleLoop_of e t sk he fl er _ (fun it back v => by
    conv_lhs => unfold LowRateDecoder.decode_impl_loop0
    rfl)

theorem low_loop1 : ScaleLoop t sk fl er
    (fun it back v => LowRateDecoder.decode_impl_loop1 SInst it back e fl v er) :=
  scaleLoop_of e t sk he fl er _ (fun it back v => by
    conv_lhs => unfold LowRateDecoder.decode_impl_loop1
    rfl)

theorem low_loop2 : RevealLoop t sk fl er ret4
    (fun it back v => LowRateDecoder.decode_impl_loop2 SInst it back e fl v er) :=
  revealLoop_of e t sk he fl er _ _ (fun it back v => by
    conv_lhs => unfold LowRateDecoder.decode_impl_loop2
    rfl)

theorem low_loop3 : RevealLoop t sk fl er ret2
    (fun it back v => LowRateDecoder.decode_impl_loop3 SInst it back e fl v er) :=
  revealLoop_of e t sk he fl er _ _ (fun it back v => by
    conv_lhs => unfold LowRateDecoder.decode_impl_loop3
    rfl)

theorem low_loop4 : ScaleLoop t sk fl er
    (fun it back v => LowRateDecoder.decode_impl_loop4 SInst it back e fl v er) :=
  scaleLoop_of e t sk he fl er _ (fun it back v => by
    conv_lhs => unfold LowRateDecoder.decode_impl_loop4
    rfl)

theorem low_loop5 : ScaleLoop t sk fl er
    (fun it back v => LowRateDecoder.decode_impl_loop5 SInst it back e fl v er) :=
  scaleLoop_of e t sk he fl er _ (fun it back v => by
    conv_lhs => unfold LowRateDecoder.decode_impl_loop5
    rfl)

theorem low_loop6 : RevealLoop t sk fl er ret4
    (fun it back v => LowRateDecoder.decode_impl_loop6 SInst it back e fl v er) :=
  revealLoop_of e t sk he fl er _ _ (fun it back v => by
    conv_lhs => unfold LowRateDecoder.decode_impl_loop6
    rfl)

theorem low_loop7 : RevealLoop t sk fl er ret2
    (fun it back v => LowRateDecoder.decode_impl_loop7 SInst it back e fl v er) :=
  revealLoop_of e t sk he fl er _ _ (fun it back v => by
    conv_lhs => unfold LowRateDecoder.decode_impl_loop7
    rfl)

end

end
end
end commonware_cryptography.reed_solomon.production
