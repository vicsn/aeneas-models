module
public import CommonwareCryptography.ReedSolomon.Production.Chunks

/-! # Production's views of shards

What the functions of `ShardsRefMut` return and what their backward functions write, as writes of
whole shards (`put`) and as lanes. Checked; nothing here is trusted. -/

namespace commonware_cryptography.reed_solomon.production
open Aeneas Aeneas.Std LawfulCheck
@[expose] public section
noncomputable section

/-! ## Entries of lists -/

theorem get_setSlice {α : Type} [Inhabited α] (l s : List α) (p q : Nat)
    (h : p + s.length ≤ l.length) :
    (l.setSlice! p s)[q]! = if p ≤ q ∧ q < p + s.length then s[q - p]! else l[q]! := by
  by_cases hq : p ≤ q ∧ q < p + s.length
  · rw [ite_eq_left hq, List.getElem!_setSlice!_middle _ _ _ _ (by omega)]
  · rw [ite_eq_right hq, List.getElem!_setSlice!_same _ _ _ _ (by omega)]

theorem get_congr {α : Type} [Inhabited α] (l : List α) {a b : Nat} (h : a = b) : l[a]! = l[b]! := by
  rw [h]

theorem get_append {α : Type} [Inhabited α] (a b : List α) (q : Nat) :
    (a ++ b)[q]! = if q < a.length then a[q]! else b[q - a.length]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append]
  split <;> rfl

theorem get_drop {α : Type} [Inhabited α] (l : List α) (p q : Nat) :
    (l.drop p)[q]! = l[p + q]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]

theorem get_take {α : Type} [Inhabited α] (l : List α) (m q : Nat) :
    (l.take m)[q]! = if q < m then l[q]! else default := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take]
  split <;> rfl

theorem list_ext! {α : Type} [Inhabited α] (a b : List α) (hl : a.length = b.length)
    (h : ∀ q < a.length, a[q]! = b[q]!) : a = b := by
  apply List.ext_getElem hl
  intro i h1 h2
  rw [← getElem!_pos a i h1, ← getElem!_pos b i h2]
  exact h i h1

/-! ## Writing a shard -/

/-- Entry `i` of lane `k` of a view. -/
def laneV (v : View) (k i : Nat) : Std.U16 := laneAt v.data.val v.shard_chunk_count.val k i

/-- `v` with shard `i` replaced by `s`. -/
def put (v : View) (i : Nat) (s : Slice Chunk) : View :=
  { v with data := .from (v.data.val.setSlice! (i * v.shard_chunk_count.val) s.val) (by simp) }

theorem put_data (v : View) (i : Nat) (s : Slice Chunk) :
    (put v i s).data.val = v.data.val.setSlice! (i * v.shard_chunk_count.val) s.val := by
  unfold put
  rw [Slice.from_val]

theorem put_upd (v : View) (i : Nat) (s : Slice Chunk) : Upd v (put v i s) :=
  ⟨rfl, rfl, by rw [put_data, List.length_setSlice!]⟩

/-- The end of shard `i`. -/
theorem shard_end (i n w : Nat) (h : i < n) : i * w + w ≤ n * w := by
  have := Nat.mul_le_mul_right w (show i + 1 ≤ n from h)
  rwa [Nat.add_mul, Nat.one_mul] at this

/-- Different shards do not overlap. -/
theorem shard_lt (i j w : Nat) (h : i < j) : i * w + w ≤ j * w := shard_end i j w h

theorem div_lt_lanes {v : View} {k : Nat} (hk : k < lanes v) :
    k / 32 < v.shard_chunk_count.val := by
  unfold lanes at hk
  omega

/-- The lanes of a written shard. -/
theorem laneV_put (v : View) (i : Nat) (s : Slice Chunk) (hv : WF v) (hi : i < v.shard_count.val)
    (hs : s.val.length = v.shard_chunk_count.val) (k : Nat) (hk : k < lanes v) (j : Nat) :
    laneV (put v i s) k j = if j = i then elemAt s.val k else laneV v k j := by
  have hc := div_lt_lanes hk
  have he := shard_end i _ v.shard_chunk_count.val hi
  unfold WF at hv
  unfold laneV laneAt elemAt
  rw [put_data, show (put v i s).shard_chunk_count = v.shard_chunk_count from rfl,
    get_setSlice _ _ _ _ (by rw [hs, hv]; exact he), hs]
  by_cases hj : j = i
  · subst hj
    rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · rw [ite_eq_right hj, ite_eq_right]
    rcases Nat.lt_or_gt_of_ne hj with h | h
    · have := shard_lt j i v.shard_chunk_count.val h
      omega
    · have := shard_lt i j v.shard_chunk_count.val h
      omega

theorem lane_get (v : View) (k i : Nat) (h : i < v.shard_count.val) :
    (lane v k).val[i]! = laneV v k i := lane_getElem! v k i h

theorem lane_put (v : View) (i : Std.Usize) (s : Slice Chunk) (hv : WF v)
    (hi : i.val < v.shard_count.val) (hs : s.val.length = v.shard_chunk_count.val) (k : Nat)
    (hk : k < lanes v) : lane (put v i.val s) k = (lane v k).set i (elemAt s.val k) := by
  symm
  apply eq_lane
  · rw [alloc.vec.Vec.set_val_eq, List.length_set, lane_length]
    rfl
  · intro j hj
    show _ = laneV (put v i.val s) k j
    have hj' : j < v.shard_count.val := hj
    rw [laneV_put v _ s hv hi hs k hk, alloc.vec.Vec.set_val_eq,
      getElem!_pos _ j (by rw [List.length_set, lane_length]; exact hj'), List.getElem_set]
    by_cases h : j = i.val
    · rw [ite_eq_left h.symm, ite_eq_left h]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, ← lane_get v k j hj', getElem!_pos]

/-- `s` holds shard `i` of `v`. -/
def IsShard (v : View) (i : Nat) (s : Slice Chunk) : Prop :=
  s.val.length = v.shard_chunk_count.val ∧
    ∀ c < v.shard_chunk_count.val, s.val[c]! = v.data.val[i * v.shard_chunk_count.val + c]!

theorem IsShard.elem {v : View} {i : Nat} {s : Slice Chunk} (h : IsShard v i s) (k : Nat)
    (hk : k < lanes v) : elemAt s.val k = laneV v k i := by
  unfold elemAt laneV laneAt
  rw [h.2 _ (div_lt_lanes hk)]

/-- Writing a shard back where it was changes nothing. -/
theorem put_self (v : View) (i : Nat) (s : Slice Chunk) (hv : WF v) (hi : i < v.shard_count.val)
    (h : IsShard v i s) : put v i s = v := by
  have he := shard_end i _ v.shard_chunk_count.val hi
  have hd : (put v i s).data = v.data := by
    apply Slice.ext
    apply list_ext! _ _ (put_upd v i s).2.2
    intro q hq
    rw [put_data, get_setSlice _ _ _ _ (by rw [h.1, hv]; exact he), h.1]
    by_cases hc : i * v.shard_chunk_count.val ≤ q ∧
        q < i * v.shard_chunk_count.val + v.shard_chunk_count.val
    · rw [ite_eq_left hc, h.2 _ (by omega), Nat.add_sub_cancel' hc.1]
    · rw [ite_eq_right hc]
  rw [← (put_upd v i s).eq, hd]

/-! ## Construction -/

theorem slice_all {α : Type} (l : List α) (m : Nat) (h : l.length = m) : l.slice 0 m = l := by
  rw [List.slice_zero_j, ← h, List.take_length]

theorem setSlice_all {α : Type} [Inhabited α] (l s : List α) (h : s.length = l.length) :
    l.setSlice! 0 s = s := by
  apply list_ext! _ _ (by rw [List.length_setSlice!, h])
  intro q hq
  rw [List.length_setSlice!] at hq
  rw [get_setSlice _ _ _ _ (by omega), ite_eq_left (by omega), Nat.sub_zero]

/-- `ShardsRefMut::new` on exactly the chunks of its shards. The second component gives back the
data of the view. -/
theorem new.lanes (n w : Std.Usize) (d : Slice Chunk) (h : d.val.length = n.val * w.val) :
    engine.shards.ShardsRefMut.new n w d ⦃ v back =>
      v = { shard_count := n, shard_chunk_count := w, data := d } ∧ WF v ∧
      ∀ u : View, u.data.val.length = d.val.length → back u = u.data ⦄ := by
  unfold engine.shards.ShardsRefMut.new
  have hd := d.property
  step as ⟨o, ho⟩
  obtain ⟨c, hc, hcv⟩ : ∃ c : Std.Usize, o = some c ∧ c.val = n.val * w.val := by
    cases o with
    | none => simp at ho; scalar_tac
    | some c => simp at ho; exact ⟨c, rfl, by scalar_tac⟩
  subst hc
  have hge : Slice.len d ≥ c := by scalar_tac
  simp only [Result.ofOption, core.option.Option.expect, Std.bind_ok, hge, massert, ite_true]
  obtain ⟨⟨s, back⟩, e, h1, h2, h3⟩ := exists_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := c } d
      (by show c.val ≤ d.val.length; omega))
  rw [e]
  simp only [Std.bind_ok, uncurry_apply_pair, WP.spec_ok]
  have hs : s = d := by
    apply Slice.ext
    rw [h1]
    exact slice_all _ _ (by dsimp only; omega)
  subst hs
  refine ⟨rfl, h, fun u hu => ?_⟩
  apply Slice.ext
  rw [h3, setSlice_all _ _ hu]

theorem len_eq (v : View) : engine.shards.ShardsRefMut.len v = .ok v.shard_count := rfl

/-! ## Borrowing shards -/

theorem get_slice {α : Type} [Inhabited α] (l : List α) (a b q : Nat) (h : b ≤ l.length)
    (hq : a + q < b) : (l.slice a b)[q]! = l[a + q]! :=
  List.getElem!_slice a b q l ⟨h, hq⟩

theorem slice_len {α : Type} (l : List α) (a b : Nat) (h : b ≤ l.length) :
    (l.slice a b).length = b - a := by
  rw [List.slice_length]
  omega

theorem range_index_mut (d : Slice Chunk) (a b : Std.Usize) (h1 : a.val ≤ b.val)
    (h2 : b.val ≤ d.val.length) : ∃ s back,
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Chunk) d
      { start := a, «end» := b } = .ok (s, back) ∧ s.val = d.val.slice a.val b.val ∧
      ∀ s' : Slice Chunk, (back s').val = d.val.setSlice! a.val s'.val := by
  obtain ⟨⟨s, back⟩, e, q1, q2, q3⟩ := exists_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      { start := a, «end» := b } d h1 h2)
  exact ⟨s, back, e, q1, fun s' => by rw [q3, Slice.setSlice!_val]⟩

theorem rangeTo_index_mut (d : Slice Chunk) (b : Std.Usize) (h2 : b.val ≤ d.val.length) :
    ∃ s back,
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice Chunk) d
      { «end» := b } = .ok (s, back) ∧ s.val = d.val.take b.val ∧
      ∀ s' : Slice Chunk, (back s').val = d.val.setSlice! 0 s'.val := by
  obtain ⟨⟨s, back⟩, e, q1, q2, q3⟩ := exists_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b } d h2)
  exact ⟨s, back, e, by rw [q1, List.slice_zero_j], q3⟩

theorem rangeFrom_index_mut (d : Slice Chunk) (a : Std.Usize) (h2 : a.val ≤ d.val.length) :
    ∃ s back,
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice Chunk) d
      { start := a } = .ok (s, back) ∧ s.val = d.val.drop a.val ∧
      ∀ s' : Slice Chunk, (back s').val = d.val.setSlice! a.val s'.val := by
  obtain ⟨⟨s, back⟩, e, q1, q2, q3⟩ := exists_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := a } d h2)
  exact ⟨s, back, e, q1, q3⟩

theorem split_at_mut_ok (d : Slice Chunk) (m : Std.Usize) (h : m.val ≤ d.val.length) :
    ∃ a b back, core.slice.Slice.split_at_mut d m = .ok ((a, b), back) ∧
      a.val = d.val.take m.val ∧ b.val = d.val.drop m.val ∧
      ∀ a' b' : Slice Chunk, a'.val.length = m.val → b'.val.length = d.val.length - m.val →
        (back (a', b')).val = a'.val ++ b'.val := by
  obtain ⟨⟨⟨a, b⟩, back⟩, e, h1, h2, h3, h4, h5⟩ := exists_of_spec
    (core.slice.Slice.split_at_mut.spec d m h)
  exact ⟨a, b, back, e, h3, h4, fun a' b' p q => (h5 a' b' p q).1⟩

theorem massert_ok (p : Prop) [Decidable p] (h : p) : massert p = .ok () := by
  unfold massert
  rw [ite_eq_left h]

/-- `&mut view[i]`, as a write of a whole shard. -/
theorem index_mut_ok (v : View) (i : Std.Usize) (hv : WF v) (hi : i.val < v.shard_count.val) :
    ∃ s back back1, indexMut v i = .ok (s, back, back1) ∧ IsShard v i.val s ∧
      (∀ s', back s' = put v i.val s') ∧ Back v back1 := by
  have hd := v.data.property
  have he := shard_end _ _ v.shard_chunk_count.val hi
  rw [← hv] at he
  show ∃ s back back1,
    engine.shards.ShardsRefMut.Insts.CoreOpsIndexIndexMutUsizeSliceArrayU864.index_mut v i =
      .ok (s, back, back1) ∧ _
  unfold engine.shards.ShardsRefMut.Insts.CoreOpsIndexIndexMutUsizeSliceArrayU864.index_mut
  rw [massert_ok _ (show i < v.shard_count from hi)]
  obtain ⟨a, ha, hav⟩ := mul_ok i v.shard_chunk_count (by omega)
  obtain ⟨i1, hi1, hi1v⟩ := add_ok i 1#usize (by scalar_tac)
  have e1 : i1.val * v.shard_chunk_count.val =
      i.val * v.shard_chunk_count.val + v.shard_chunk_count.val := by
    rw [hi1v, Nat.add_mul]
    simp
  obtain ⟨b, hb, hbv⟩ := mul_ok i1 v.shard_chunk_count (by omega)
  simp only [Std.bind_ok, ha, hi1, hb]
  obtain ⟨s, back, e, q1, q2⟩ := range_index_mut v.data a b (by omega) (by omega)
  rw [e]
  simp only [Std.bind_ok, uncurry_apply_pair]
  refine ⟨s, _, _, rfl, ⟨by rw [q1, slice_len _ _ _ (by omega)]; omega, fun c hc => ?_⟩,
    fun s' => ?_, fun u => rfl⟩
  · rw [q1, get_slice _ _ _ _ (by omega) (by omega), hav]
  · have : back s' = (put v i.val s').data := by
      apply Slice.ext
      rw [q2, put_data, hav]
    rw [this]
    rfl

/-- The write of two shards through `dist2_mut`. -/
theorem dist2_list {α : Type} [Inhabited α] (d t0 t1 : List α) (P D w : Nat) (hw : w ≤ D)
    (h0 : t0.length = w) (h1 : t1.length = w) (hl : P + D + w ≤ d.length) :
    d.setSlice! P ((((d.drop P).take D).setSlice! 0 t0) ++ (((d.drop P).drop D).setSlice! 0 t1)) =
      (d.setSlice! P t0).setSlice! (P + D) t1 := by
  apply list_ext! _ _ (by simp only [List.length_setSlice!])
  intro q hq
  simp only [List.length_setSlice!] at hq
  simp (disch := (try simp only [List.length_setSlice!, List.length_append, List.length_take,
    List.length_drop]); omega) only [get_setSlice, get_append, get_drop, get_take,
    List.length_setSlice!, List.length_append, List.length_take, List.length_drop, h0, h1]
  have m1 : min D (d.length - P) = D := by omega
  simp only [m1]
  split_ifs <;> first | omega | rfl | exact get_congr _ (by omega)

theorem dist2_ok (v : View) (pos dist : Std.Usize) (hv : WF v) (hd0 : 0 < dist.val)
    (hi : pos.val + dist.val < v.shard_count.val) :
    ∃ s0 s1 back back1,
      engine.shards.ShardsRefMut.dist2_mut v pos dist = .ok ((s0, s1), back, back1) ∧
      IsShard v pos.val s0 ∧ IsShard v (pos.val + dist.val) s1 ∧
      (∀ t0 t1 : Slice Chunk, t0.val.length = v.shard_chunk_count.val →
        t1.val.length = v.shard_chunk_count.val →
        back (t0, t1) = put (put v pos.val t0) (pos.val + dist.val) t1) ∧ Back v back1 := by
  have hd := v.data.property
  have he := shard_end _ _ v.shard_chunk_count.val hi
  have hw := shard_end 0 _ v.shard_chunk_count.val hd0
  rw [← hv, Nat.add_mul] at he
  rw [Nat.zero_mul, Nat.zero_add] at hw
  unfold engine.shards.ShardsRefMut.dist2_mut
  obtain ⟨i, hi1, hi1v⟩ := sub_ok v.shard_count pos (by omega)
  rw [massert_ok _ (by scalar_tac), massert_ok _ (by scalar_tac), hi1]
  simp only [Std.bind_ok]
  rw [massert_ok _ (by scalar_tac)]
  obtain ⟨p, hp, hpv⟩ := mul_ok pos v.shard_chunk_count (by omega)
  obtain ⟨m, hm, hmv⟩ := mul_ok dist v.shard_chunk_count (by omega)
  simp only [Std.bind_ok, hp, hm]
  obtain ⟨s, bk0, e0, v0, b0⟩ := rangeFrom_index_mut v.data p (by omega)
  rw [e0]
  simp only [Std.bind_ok, uncurry_apply_pair]
  have ls : s.val.length = v.data.val.length - p.val := by rw [v0, List.length_drop]
  obtain ⟨a, b, bk, e, va, vb, hb⟩ := split_at_mut_ok s m (by omega)
  rw [e]
  simp only [Std.bind_ok, uncurry_apply_pair]
  have la : a.val.length = m.val := by rw [va, List.length_take]; omega
  have lb : b.val.length = s.val.length - m.val := by rw [vb, List.length_drop]
  obtain ⟨s1, bk1, e1, v1, b1⟩ := rangeTo_index_mut a v.shard_chunk_count (by omega)
  obtain ⟨s2, bk2, e2, v2, b2⟩ := rangeTo_index_mut b v.shard_chunk_count (by omega)
  rw [e1]
  simp only [Std.bind_ok, uncurry_apply_pair]
  rw [e2]
  simp only [Std.bind_ok, uncurry_apply_pair]
  refine ⟨s1, s2, _, _, rfl, ⟨by rw [v1, List.length_take]; omega, fun c hc => ?_⟩,
    ⟨by rw [v2, List.length_take]; omega, fun c hc => ?_⟩, fun t0 t1 h0 h1 => ?_, fun u => rfl⟩
  · rw [v1, va, v0, get_take, ite_eq_left hc, get_take, ite_eq_left (by omega), get_drop, hpv]
  · rw [v2, vb, v0, get_take, ite_eq_left hc, get_drop, get_drop, hpv, hmv, Nat.add_mul,
      Nat.add_assoc]
  · have : bk0 (bk (bk1 t0, bk2 t1)) =
        (put (put v pos.val t0) (pos.val + dist.val) t1).data := by
      apply Slice.ext
      rw [b0, hb _ _ (by rw [b1, List.length_setSlice!, la])
        (by rw [b2, List.length_setSlice!, lb]), b1, b2, va, vb, v0, put_data, put_data,
        dist2_list _ _ _ _ _ v.shard_chunk_count.val (by omega) h0 h1 (by omega), hpv, hmv]
      show _ = List.setSlice! _ ((pos.val + dist.val) * v.shard_chunk_count.val) _
      rw [Nat.add_mul]
    show ({ v with data := bk0 (bk (bk1 t0, bk2 t1)) } : View) = _
    rw [this]
    rfl

/-- The write of four shards through `dist4_mut`. -/
theorem dist4_list {α : Type} [Inhabited α] (d t0 t1 t2 t3 : List α) (P D w : Nat) (hw : w ≤ D)
    (h0 : t0.length = w) (h1 : t1.length = w) (h2 : t2.length = w) (h3 : t3.length = w)
    (hl : P + 3 * D + w ≤ d.length) :
    d.setSlice! P
      (((((d.drop P).take (D * 2)).take D).setSlice! 0 t0 ++
        (((d.drop P).take (D * 2)).drop D).setSlice! 0 t1) ++
      ((((d.drop P).drop (D * 2)).take D).setSlice! 0 t2 ++
        (((d.drop P).drop (D * 2)).drop D).setSlice! 0 t3)) =
      (((d.setSlice! P t0).setSlice! (P + D) t1).setSlice! (P + 2 * D) t2).setSlice!
        (P + 3 * D) t3 := by
  apply list_ext! _ _ (by simp only [List.length_setSlice!])
  intro q hq
  simp only [List.length_setSlice!] at hq
  simp (disch := (try simp only [List.length_setSlice!, List.length_append, List.length_take,
    List.length_drop]); omega) only [get_setSlice, get_append, get_drop, get_take,
    List.length_setSlice!, List.length_append, List.length_take, List.length_drop, h0, h1, h2, h3]
  have m1 : min (D * 2) (d.length - P) = D * 2 := by omega
  have m2 : min D (D * 2) = D := by omega
  have m3 : min D (d.length - P - D * 2) = D := by omega
  simp only [m1, m2, m3]
  split_ifs <;> first | omega | rfl | exact get_congr _ (by omega)

theorem dist4_ok (v : View) (pos dist : Std.Usize) (hv : WF v) (hd0 : 0 < dist.val)
    (hi : pos.val + 3 * dist.val < v.shard_count.val) :
    ∃ s0 s1 s2 s3 back back1,
      engine.shards.ShardsRefMut.dist4_mut v pos dist = .ok ((s0, s1, s2, s3), back, back1) ∧
      IsShard v pos.val s0 ∧ IsShard v (pos.val + dist.val) s1 ∧
      IsShard v (pos.val + 2 * dist.val) s2 ∧ IsShard v (pos.val + 3 * dist.val) s3 ∧
      (∀ t0 t1 t2 t3 : Slice Chunk, t0.val.length = v.shard_chunk_count.val →
        t1.val.length = v.shard_chunk_count.val → t2.val.length = v.shard_chunk_count.val →
        t3.val.length = v.shard_chunk_count.val →
        back (t0, t1, t2, t3) =
          put (put (put (put v pos.val t0) (pos.val + dist.val) t1) (pos.val + 2 * dist.val) t2)
            (pos.val + 3 * dist.val) t3) ∧ Back v back1 := by
  have hd := v.data.property
  have he := shard_end _ _ v.shard_chunk_count.val hi
  have hw := shard_end 0 _ v.shard_chunk_count.val hd0
  rw [← hv, Nat.add_mul, Nat.mul_assoc] at he
  rw [Nat.zero_mul, Nat.zero_add] at hw
  unfold engine.shards.ShardsRefMut.dist4_mut
  obtain ⟨i, hi1, hi1v⟩ := sub_ok v.shard_count 1#usize (by scalar_tac)
  have hi1v' : i.val = v.shard_count.val - 1 := hi1v
  obtain ⟨i1, hi2, hi2v⟩ := sub_ok i pos (by omega)
  obtain ⟨i2, hi3, hi3v⟩ : ∃ z : Std.Usize, (i1 / 3#usize : RustM Std.Usize) = .ok z ∧
      z.val = i1.val / 3 := by
    apply exists_of_spec
    step as ⟨z, hz⟩
    exact hz
  rw [massert_ok _ (by scalar_tac), massert_ok _ (by scalar_tac), hi1]
  simp only [Std.bind_ok, hi2, hi3]
  rw [massert_ok _ (by show dist.val ≤ i2.val; omega)]
  obtain ⟨p, hp, hpv⟩ := mul_ok pos v.shard_chunk_count (by omega)
  obtain ⟨m, hm, hmv⟩ := mul_ok dist v.shard_chunk_count (by omega)
  simp only [Std.bind_ok, hp, hm]
  obtain ⟨s, bk0, e0, v0, b0⟩ := rangeFrom_index_mut v.data p (by omega)
  rw [e0]
  simp only [Std.bind_ok, uncurry_apply_pair]
  have ls : s.val.length = v.data.val.length - p.val := by rw [v0, List.length_drop]
  obtain ⟨m2, hm2, hm2v⟩ := mul_ok m 2#usize (by show m.val * 2 ≤ _; omega)
  have hm2v' : m2.val = m.val * 2 := hm2v
  rw [hm2]
  simp only [Std.bind_ok]
  obtain ⟨ab, cd, bk, e, vab, vcd, hb⟩ := split_at_mut_ok s m2 (by omega)
  rw [e]
  simp only [Std.bind_ok, uncurry_apply_pair]
  have lab : ab.val.length = m2.val := by rw [vab, List.length_take]; omega
  have lcd : cd.val.length = s.val.length - m2.val := by rw [vcd, List.length_drop]
  obtain ⟨a, b, bk', e', va, vb, hb'⟩ := split_at_mut_ok ab m (by omega)
  rw [e']
  simp only [Std.bind_ok, uncurry_apply_pair]
  have la : a.val.length = m.val := by rw [va, List.length_take]; omega
  have lb : b.val.length = ab.val.length - m.val := by rw [vb, List.length_drop]
  obtain ⟨c, d, bk'', e'', vc, vd, hb''⟩ := split_at_mut_ok cd m (by omega)
  rw [e'']
  simp only [Std.bind_ok, uncurry_apply_pair]
  have lc : c.val.length = m.val := by rw [vc, List.length_take]; omega
  have ld : d.val.length = cd.val.length - m.val := by rw [vd, List.length_drop]
  obtain ⟨s1, bk1, e1, v1, b1⟩ := rangeTo_index_mut a v.shard_chunk_count (by omega)
  obtain ⟨s2, bk2, e2, v2, b2⟩ := rangeTo_index_mut b v.shard_chunk_count (by omega)
  obtain ⟨s3, bk3, e3, v3, b3⟩ := rangeTo_index_mut c v.shard_chunk_count (by omega)
  obtain ⟨s4, bk4, e4, v4, b4⟩ := rangeTo_index_mut d v.shard_chunk_count (by omega)
  rw [e1]
  simp only [Std.bind_ok, uncurry_apply_pair]
  rw [e2]
  simp only [Std.bind_ok, uncurry_apply_pair]
  rw [e3]
  simp only [Std.bind_ok, uncurry_apply_pair]
  rw [e4]
  simp only [Std.bind_ok, uncurry_apply_pair]
  have x2 : (pos.val + 2 * dist.val) * v.shard_chunk_count.val = p.val + 2 * m.val := by
    rw [Nat.add_mul, Nat.mul_assoc, hpv, hmv]
  have x3 : (pos.val + 3 * dist.val) * v.shard_chunk_count.val = p.val + 3 * m.val := by
    rw [Nat.add_mul, Nat.mul_assoc, hpv, hmv]
  have x1 : (pos.val + dist.val) * v.shard_chunk_count.val = p.val + m.val := by
    rw [Nat.add_mul, hpv, hmv]
  refine ⟨s1, s2, s3, s4, _, _, rfl, ⟨by rw [v1, List.length_take]; omega, fun c hc => ?_⟩,
    ⟨by rw [v2, List.length_take]; omega, fun c hc => ?_⟩,
    ⟨by rw [v3, List.length_take]; omega, fun c hc => ?_⟩,
    ⟨by rw [v4, List.length_take]; omega, fun c hc => ?_⟩,
    fun t0 t1 t2 t3 h0 h1 h2 h3 => ?_, fun u => rfl⟩
  · rw [v1, va, vab, v0, get_take, ite_eq_left hc, get_take, ite_eq_left (by omega), get_take,
      ite_eq_left (by omega), get_drop, hpv]
  · rw [v2, vb, vab, v0, get_take, ite_eq_left hc, get_drop, get_take, ite_eq_left (by omega),
      get_drop, x1, Nat.add_assoc]
  · rw [v3, vc, vcd, v0, get_take, ite_eq_left hc, get_take, ite_eq_left (by omega), get_drop,
      get_drop, x2]
    congr 1
    omega
  · rw [v4, vd, vcd, v0, get_take, ite_eq_left hc, get_drop, get_drop, get_drop, x3]
    congr 1
    omega
  · have : bk0 (bk (bk' (bk1 t0, bk2 t1), bk'' (bk3 t2, bk4 t3))) =
        (put (put (put (put v pos.val t0) (pos.val + dist.val) t1) (pos.val + 2 * dist.val) t2)
          (pos.val + 3 * dist.val) t3).data := by
      have q1 := hb' (bk1 t0) (bk2 t1) (by rw [b1, List.length_setSlice!, la])
        (by rw [b2, List.length_setSlice!, lb])
      have q2 := hb'' (bk3 t2) (bk4 t3) (by rw [b3, List.length_setSlice!, lc])
        (by rw [b4, List.length_setSlice!, ld])
      apply Slice.ext
      rw [b0, hb _ _ (by rw [q1, List.length_append, b1, b2, List.length_setSlice!,
          List.length_setSlice!]; omega)
        (by rw [q2, List.length_append, b3, b4, List.length_setSlice!, List.length_setSlice!]
            omega), q1, q2, b1, b2, b3, b4, va, vb, vc, vd, vab, vcd, v0, hm2v',
        dist4_list _ _ _ _ _ _ _ v.shard_chunk_count.val (by omega) h0 h1 h2 h3 (by omega),
        put_data, put_data, put_data, put_data]
      show _ = List.setSlice! (List.setSlice! (List.setSlice! _
        ((pos.val + dist.val) * v.shard_chunk_count.val) _)
        ((pos.val + 2 * dist.val) * v.shard_chunk_count.val) _)
        ((pos.val + 3 * dist.val) * v.shard_chunk_count.val) _
      rw [x1, x2, x3, hpv]
    show ({ v with data := bk0 (bk (bk' (bk1 t0, bk2 t1), bk'' (bk3 t2, bk4 t3))) } : View) = _
    rw [this]
    rfl

end
end
end commonware_cryptography.reed_solomon.production
