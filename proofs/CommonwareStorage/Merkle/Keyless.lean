module

public import CommonwareStorage.Merkle.Single
public import CommonwareStorage.Merkle.Surface
public import CommonwareStorage.Merkle.Frame
public import CommonwareStorage.Merkle.Verify

/-! # What a proof of a keyless operation binds

Proofs of `value_binding` and `commit_binding` in `storage/src/qmdb/formal/claims.rs`: once
production's public range verifier accepts both single-operation proofs, the roots it rebuilt are
those of `range_root` on the operations' encodings (`RangeBridge.lean`; the verifier reads only the
bytes of the elements its iterator yields, `Congr` below), which `root_digest` gives too
(`Single.lean`), so root binding (`extract_root` in `Pair.lean`) and the injectivity of the encoding
(`Frame.lean`) apply. The verifier encodes the operation into a `Vec<u8>` with `bytes`' `BufMut`,
whose `put_slice` the extraction leaves opaque: the theorems take `VecPutSlice`, that it appends the
slice, as a hypothesis, which `claim%` does not grant. Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.qmdb.formal
open commonware_cryptography.formal.environment (bytes_eq same)
open commonware_storage.merkle.proof commonware_storage.merkle.formal.environment.proof commonware_storage.qmdb.operation
open claims.terms environment.harness

open commonware_storage.merkle.formal commonware_storage.merkle.formal.environment.extract

set_option allowUnsafeReducibility true in
attribute [local reducible] merkle.location.Location

variable {F H D PT NT PHT : Type _} {AI : assumed.AF F PT NT PHT}
  {CHI : commonware_cryptography.Hasher H D}

/-! ## The range verifier reads only the bytes of the elements its iterator yields -/

section Congr

/-- What `m'` returns, `m` returns too, and `P` holds of it. -/
def Rel {α : Type _} (P : α → Prop) (m m' : Result α) : Prop := ∀ x, m' = ok x → m = ok x ∧ P x

theorem Rel.of_eq {α : Type _} {P : α → Prop} {m m' u u' : Result α} (h : m = u) (h' : m' = u')
    (r : Rel P u u') : Rel P m m' := by rw [h, h']; exact r

theorem Rel.ret {α : Type _} {P : α → Prop} {x : α} (h : P x) : Rel P (ok x) (ok x) :=
  fun y e => by simp only [ok.injEq] at e; subst e; exact ⟨rfl, h⟩

theorem Rel.refl {α : Type _} (m : Result α) : Rel (fun x => m = ok x) m m := fun _ h => ⟨h, h⟩

theorem Rel.triv {α : Type _} (m : Result α) : Rel (fun _ => True) m m := fun _ h => ⟨h, trivial⟩

theorem Rel.bind {α β : Type _} {P : α → Prop} {Q : β → Prop} {m m' : Result α}
    {f g : α → Result β} (h : Rel P m m') (k : ∀ a, P a → Rel Q (f a) (g a)) :
    Rel Q (Std.bind m f) (Std.bind m' g) := by
  intro y hy
  obtain ⟨a, h1, h2⟩ := multi_bridge.bind_eq_ok hy
  obtain ⟨h3, h4⟩ := h a h1
  rw [h3, Std.bind_ok]
  exact k a h4 y h2

variable {F H D PT NT PHT : Type} {E T4 II : Type _} {AI : assumed.AF F PT NT PHT}
  {HI : merkle.hasher.Hasher H F D PT NT PHT} (DI : commonware_cryptography.Digest D)
  (IInst : core.iter.traits.collect.IntoIterator T4 E II)
  (EInst : core.iter.traits.exact_size.ExactSizeIterator II E)
  {LB LB' : merkle.proof.LeafBytes E}

/-- `LB` and `LB'` read the same bytes of every element that an iterator in a state of `Good`
yields. -/
structure Same (I : core.iter.traits.iterator.Iterator II E) (LB LB' : merkle.proof.LeafBytes E)
    (Good : II → Prop) : Prop where
  next : ∀ it o it', Good it → I.next it = ok (o, it') → Good it'
  bytes : ∀ it e it', Good it → I.next it = ok (some e, it') →
    ∀ scr, LB.as_bytes e scr = LB'.as_bytes e scr

variable {Good : II → Prop}

theorem loop0_phantom : @merkle.proof.Proof.reconstruct_root_inner_loop0 F D H E T4 PT NT PHT II AI.FamilyInst DI HI LB IInst EInst =
    merkle.proof.Proof.reconstruct_root_inner_loop0 AI.FamilyInst DI HI LB' IInst EInst := by
  with_unfolding_all rfl

theorem loop1_loop0_phantom : @merkle.proof.Proof.reconstruct_root_inner_loop1_loop0 F D H E T4 PT NT PHT II AI.FamilyInst DI HI LB IInst EInst =
    merkle.proof.Proof.reconstruct_root_inner_loop1_loop0 AI.FamilyInst DI HI LB' IInst EInst := by
  with_unfolding_all rfl

theorem loop2_phantom : @merkle.proof.Proof.reconstruct_root_inner_loop2 F D H E T4 PT NT PHT II AI.FamilyInst DI HI LB IInst EInst =
    merkle.proof.Proof.reconstruct_root_inner_loop2 AI.FamilyInst DI HI LB' IInst EInst := by
  with_unfolding_all rfl

theorem loop3_loop0_phantom : @merkle.proof.Proof.reconstruct_root_inner_loop3_loop0 F D H E T4 PT NT PHT II AI.FamilyInst DI HI LB IInst EInst =
    merkle.proof.Proof.reconstruct_root_inner_loop3_loop0 AI.FamilyInst DI HI LB' IInst EInst := by
  with_unfolding_all rfl

theorem closure_phantom : @merkle.proof.Proof.reconstruct_root_inner.closure.Insts.CoreOpsFunctionFnOnceTupleErrorReconstructionError F D H E T4 PT NT PHT II AI.FamilyInst DI HI LB IInst EInst =
    merkle.proof.Proof.reconstruct_root_inner.closure.Insts.CoreOpsFunctionFnOnceTupleErrorReconstructionError AI.FamilyInst DI HI LB' IInst EInst := rfl

theorem push_peak_phantom : @merkle.proof.Proof.reconstruct_root_inner.closure_1.Insts.CoreOpsFunctionFnMutTupleDTuple.call_mut F D H E T4 PT NT PHT II AI.FamilyInst DI HI LB IInst EInst =
    merkle.proof.Proof.reconstruct_root_inner.closure_1.Insts.CoreOpsFunctionFnMutTupleDTuple.call_mut AI.FamilyInst DI HI LB' IInst EInst := rfl

/-- `Subtree::children` returns subtrees one lower. -/
theorem children_height {t l r : merkle.proof.Subtree F}
    (h : merkle.proof.Subtree.children AI.FamilyInst t = ok (l, r)) :
    l.height.val + 1 = t.height.val ∧ r.height.val + 1 = t.height.val := by
  unfold merkle.proof.Subtree.children at h
  obtain ⟨⟨lp, rp⟩, -, h⟩ := multi_bridge.bind_eq_ok h
  obtain ⟨c, hc, h⟩ := multi_bridge.bind_eq_ok h
  obtain ⟨i, -, h⟩ := multi_bridge.bind_eq_ok h
  obtain ⟨mid, -, h⟩ := multi_bridge.bind_eq_ok h
  simp only [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have : c.val + 1 = t.height.val := by
    have h1 := UScalar.sub_equiv t.height 1#u32
    rw [hc] at h1
    simp at h1
    omega
  exact ⟨this, this⟩

/-- `Subtree::reconstruct_digest` depends only on the bytes of the elements the iterator yields. -/
theorem reconstruct_digest_congr {I : core.iter.traits.iterator.Iterator II E}
    (same : Same I LB LB' Good) (hasher : H)
    (r : core.ops.range.Range (merkle.location.Location F)) (sibs : Slice D) :
    ∀ (n : Nat) (t : merkle.proof.Subtree F) (it : II) (c : Std.Usize)
      (col : Option (alloc.vec.Vec (merkle.position.Position F × D))) (scr : alloc.vec.Vec Std.U8),
      t.height.val = n → Good it →
      Rel (fun x => Good x.2.1)
        (merkle.proof.Subtree.reconstruct_digest AI.FamilyInst HI I LB t hasher r it sibs c col scr)
        (merkle.proof.Subtree.reconstruct_digest AI.FamilyInst HI I LB' t hasher r it sibs c col scr) := by
  intro n
  induction n with
  | zero =>
    intro t it c col scr hn good
    apply Rel.of_eq
    · rw [merkle.proof.Subtree.reconstruct_digest]
    · rw [merkle.proof.Subtree.reconstruct_digest]
    have h0 : t.height = 0#u32 := UScalar.eq_of_val_eq (by simpa using hn)
    refine Rel.bind (Rel.refl _) ?_
    intro b _
    cases b with
    | true =>
      simp only [ite_true]
      refine Rel.bind (Rel.refl _) fun o _ => Rel.bind (Rel.refl _) fun o1 _ => ?_
      cases o1 with
      | none => exact Rel.ret good
      | some d => exact Rel.bind (Rel.refl _) fun _ _ => Rel.ret good
    | false =>
      simp only [h0, ite_true, Bool.false_eq_true, ite_false]
      refine Rel.bind (Rel.refl _) ?_
      rintro ⟨o, it'⟩ hnext
      have good' := same.next _ _ _ good hnext
      cases o with
      | none =>
        simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
        exact Rel.bind (Rel.refl _) fun _ _ => Rel.ret good'
      | some e =>
        simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
        rw [same.bytes _ _ _ good hnext scr]
        refine Rel.bind (Rel.refl _) ?_
        rintro ⟨s, scr'⟩ _
        exact Rel.bind (Rel.refl _) fun _ _ => Rel.ret good'
  | succ n ih =>
    intro t it c col scr hn good
    apply Rel.of_eq
    · rw [merkle.proof.Subtree.reconstruct_digest]
    · rw [merkle.proof.Subtree.reconstruct_digest]
    have h0 : ¬ t.height = 0#u32 := fun e => by rw [e] at hn; simp at hn
    refine Rel.bind (Rel.refl _) ?_
    intro b _
    cases b with
    | true =>
      simp only [ite_true]
      refine Rel.bind (Rel.refl _) fun o _ => Rel.bind (Rel.refl _) fun o1 _ => ?_
      cases o1 with
      | none => exact Rel.ret good
      | some d => exact Rel.bind (Rel.refl _) fun _ _ => Rel.ret good
    | false =>
      simp only [h0, Bool.false_eq_true, ite_false]
      refine Rel.bind (Rel.refl _) ?_
      rintro ⟨left, right⟩ hch
      obtain ⟨hl, hr⟩ := children_height hch
      cases col with
      | none =>
        refine Rel.bind (ih left it c none scr (by omega) good) ?_
        rintro ⟨r1, it1, c1, o1, scr1⟩ good1
        cases r1 with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
          exact Rel.bind (Rel.refl _) fun _ _ => Rel.ret good1
        | Ok v1 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
          refine Rel.bind (ih right it1 c1 none scr1 (by omega) good1) ?_
          rintro ⟨r2, it2, c2, o2, scr2⟩ good2
          cases r2 with
          | Err e =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
            exact Rel.bind (Rel.refl _) fun _ _ => Rel.ret good2
          | Ok v2 =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
            exact Rel.bind (Rel.refl _) fun _ _ => Rel.ret good2
      | some cd =>
        refine Rel.bind (ih left it c (some cd) scr (by omega) good) ?_
        rintro ⟨r1, it1, c1, o1, scr1⟩ good1
        cases r1 with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
          exact Rel.bind (Rel.refl _) fun _ _ => Rel.ret good1
        | Ok v1 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
          refine Rel.bind (ih right it1 c1 _ scr1 (by omega) good1) ?_
          rintro ⟨r2, it2, c2, o2, scr2⟩ good2
          cases r2 with
          | Err e =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
            exact Rel.bind (Rel.refl _) fun _ _ => Rel.ret good2
          | Ok v2 =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
            exact Rel.bind (Rel.refl _) fun _ _ => Rel.bind (Rel.refl _) fun _ _ =>
              Rel.bind (Rel.refl _) fun _ _ => Rel.ret good2

/-- The walk over the overlapping peaks without folded leading peaks depends only on those bytes. -/
theorem loop1_congr (same : Same EInst.iteratorInst LB LB' Good) : ∀ (m : Nat)
    (iter : core.slice.iter.Iter (merkle.proof.Subtree F)) back back1 back2 back3 back4 l i hasher it
      collected l1 r v v1 v2 v3 v4 v5 s o s1 a i1 sc scr,
    iter.slice.val.length - iter.i = m → Good it →
    Rel (fun _ => True)
      (merkle.proof.Proof.reconstruct_root_inner_loop1 AI.FamilyInst DI HI LB IInst EInst back back1 iter back2 back3 back4
        l i hasher it collected l1 r v v1 v2 v3 v4 v5 s o s1 a i1 sc scr)
      (merkle.proof.Proof.reconstruct_root_inner_loop1 AI.FamilyInst DI HI LB' IInst EInst back back1 iter back2 back3 back4
        l i hasher it collected l1 r v v1 v2 v3 v4 v5 s o s1 a i1 sc scr) := by
  intro m
  induction m with
  | zero =>
    intro iter back back1 back2 back3 back4 l i hasher it collected l1 r v v1 v2 v3 v4 v5 s o s1 a i1 sc scr hm good
    obtain ⟨sl, k⟩ := iter
    apply Rel.of_eq
    · rw [merkle.proof.Proof.reconstruct_root_inner_loop1]
    · rw [merkle.proof.Proof.reconstruct_root_inner_loop1]
    simp only at hm
    simp only [range_bridge.iter_next_none sl k (by omega), Std.bind_ok, uncurry_apply_pair]
    rw [loop1_loop0_phantom (LB := LB) (LB' := LB')]
    exact Rel.triv _
  | succ m ih =>
    intro iter back back1 back2 back3 back4 l i hasher it collected l1 r v v1 v2 v3 v4 v5 s o s1 a i1 sc scr hm good
    obtain ⟨sl, k⟩ := iter
    apply Rel.of_eq
    · rw [merkle.proof.Proof.reconstruct_root_inner_loop1]
    · rw [merkle.proof.Proof.reconstruct_root_inner_loop1]
    simp only at hm
    simp only [range_bridge.iter_next_some sl k (by omega), Std.bind_ok, uncurry_apply_pair]
    cases collected with
    | none =>
      refine Rel.bind (reconstruct_digest_congr same hasher r s1 _ _ it sc none scr rfl good) ?_
      rintro ⟨r1, it1, c1, o1, scr1⟩ good1
      cases r1 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
        exact Rel.triv _
      | Ok v1 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
        refine Rel.bind (Rel.refl _) ?_
        rintro ⟨_, ⟨a1, i2⟩, cb, cb1⟩ _
        exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simp only; omega) good1
    | some cd =>
      refine Rel.bind (reconstruct_digest_congr same hasher r s1 _ _ it sc (some cd) scr rfl good) ?_
      rintro ⟨r1, it1, c1, o1, scr1⟩ good1
      cases r1 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
        exact Rel.triv _
      | Ok v1 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
        refine Rel.bind (Rel.refl _) fun _ _ => Rel.bind (Rel.refl _) ?_
        rintro ⟨_, ⟨a1, i2⟩, cb, cb1⟩ _
        exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simp only; omega) good1

/-- The walk over the overlapping peaks after folded leading peaks depends only on those bytes. -/
theorem loop3_congr (same : Same EInst.iteratorInst LB LB' Good) : ∀ (m : Nat)
    (iter : core.slice.iter.Iter (merkle.proof.Subtree F)) cb0 cb1 a0 i0 back back1 back2 back3 back4 l i hasher it
      collected l1 r v v1 v2 v3 v4 v5 s o s1 a i1 sc scr,
    iter.slice.val.length - iter.i = m → Good it →
    Rel (fun _ => True)
      (merkle.proof.Proof.reconstruct_root_inner_loop3 AI.FamilyInst DI HI LB IInst EInst cb0 cb1 a0 i0 back back1 iter back2 back3 back4
        l i hasher it collected l1 r v v1 v2 v3 v4 v5 s o s1 a i1 sc scr)
      (merkle.proof.Proof.reconstruct_root_inner_loop3 AI.FamilyInst DI HI LB' IInst EInst cb0 cb1 a0 i0 back back1 iter back2 back3 back4
        l i hasher it collected l1 r v v1 v2 v3 v4 v5 s o s1 a i1 sc scr) := by
  intro m
  induction m with
  | zero =>
    intro iter cb0 cb1 a0 i0 back back1 back2 back3 back4 l i hasher it collected l1 r v v1 v2 v3 v4 v5 s o s1 a i1 sc scr hm good
    obtain ⟨sl, k⟩ := iter
    apply Rel.of_eq
    · rw [merkle.proof.Proof.reconstruct_root_inner_loop3]
    · rw [merkle.proof.Proof.reconstruct_root_inner_loop3]
    simp only at hm
    simp only [range_bridge.iter_next_none sl k (by omega), Std.bind_ok, uncurry_apply_pair]
    rw [loop3_loop0_phantom (LB := LB) (LB' := LB')]
    exact Rel.triv _
  | succ m ih =>
    intro iter cb0 cb1 a0 i0 back back1 back2 back3 back4 l i hasher it collected l1 r v v1 v2 v3 v4 v5 s o s1 a i1 sc scr hm good
    obtain ⟨sl, k⟩ := iter
    apply Rel.of_eq
    · rw [merkle.proof.Proof.reconstruct_root_inner_loop3]
    · rw [merkle.proof.Proof.reconstruct_root_inner_loop3]
    simp only at hm
    simp only [range_bridge.iter_next_some sl k (by omega), Std.bind_ok, uncurry_apply_pair]
    cases collected with
    | none =>
      refine Rel.bind (reconstruct_digest_congr same hasher r s1 _ _ it sc none scr rfl good) ?_
      rintro ⟨r1, it1, c1, o1, scr1⟩ good1
      cases r1 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
        exact Rel.triv _
      | Ok v1 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
        refine Rel.bind (Rel.refl _) ?_
        rintro ⟨_, ⟨a1, i2⟩, cb, cb'⟩ _
        exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simp only; omega) good1
    | some cd =>
      refine Rel.bind (reconstruct_digest_congr same hasher r s1 _ _ it sc (some cd) scr rfl good) ?_
      rintro ⟨r1, it1, c1, o1, scr1⟩ good1
      cases r1 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
        exact Rel.triv _
      | Ok v1 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
        refine Rel.bind (Rel.refl _) fun _ _ => Rel.bind (Rel.refl _) ?_
        rintro ⟨_, ⟨a1, i2⟩, cb, cb'⟩ _
        exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simp only; omega) good1

/-- `Proof::reconstruct_root_inner` depends only on the bytes of the elements the iterator yields. -/
theorem reconstruct_root_inner_congr (same : Same EInst.iteratorInst LB LB' Good)
    (proof : merkle.proof.Proof F D) (hasher : H) (start : merkle.location.Location F) (elements : T4)
    (col : Option (alloc.vec.Vec (merkle.position.Position F × D))) {it : II}
    (hit : IInst.into_iter elements = ok it) (good : Good it) :
    Rel (fun _ => True)
      (merkle.proof.Proof.reconstruct_root_inner AI.FamilyInst DI HI LB IInst EInst proof hasher start elements col)
      (merkle.proof.Proof.reconstruct_root_inner AI.FamilyInst DI HI LB' IInst EInst proof hasher start elements col) := by
  unfold merkle.proof.Proof.reconstruct_root_inner
  simp only [hit, Std.bind_ok]
  rw [closure_phantom (LB := LB) (LB' := LB'), push_peak_phantom (LB := LB) (LB' := LB'),
    loop0_phantom (LB := LB) (LB' := LB'), loop2_phantom (LB := LB) (LB' := LB')]
  refine Rel.bind (Rel.refl _) fun n _ => Rel.bind (Rel.refl _) fun bagging _ => ?_
  split
  · exact Rel.triv _
  refine Rel.bind (Rel.refl _) fun b _ => ?_
  cases b with
  | false => simp only [Bool.false_eq_true, ite_false]; exact Rel.triv _
  | true =>
  simp only [ite_true]
  refine Rel.bind (Rel.refl _) fun i _ => Rel.bind (Rel.refl _) fun o _ => Rel.bind (Rel.refl _) fun r _ =>
    Rel.bind (Rel.refl _) fun cf _ => ?_
  cases cf with
  | Break e => dsimp only; exact Rel.triv _
  | Continue val =>
  refine Rel.bind (Rel.refl _) fun b1 _ => ?_
  cases b1 with
  | true => simp only [ite_true]; exact Rel.triv _
  | false =>
  simp only [Bool.false_eq_true, ite_false]
  refine Rel.bind (Rel.refl _) fun r1 _ => Rel.bind (Rel.refl _) fun r2 _ =>
    Rel.bind (Rel.refl _) fun cf1 _ => ?_
  cases cf1 with
  | Break e => dsimp only; exact Rel.triv _
  | Continue val1 =>
  refine Rel.bind (Rel.refl _) fun r3 _ => Rel.bind (Rel.refl _) fun cf2 _ => ?_
  cases cf2 with
  | Break e => dsimp only; exact Rel.triv _
  | Continue pdl =>
  refine Rel.bind (Rel.refl _) fun t _ => ?_
  cases pdl.fold_prefix with
  | none =>
    refine Rel.bind (Rel.refl _) fun i1 _ => Rel.bind (Rel.refl _) fun iter _ => Rel.bind (Rel.refl _) ?_
    rintro ⟨collected1, a, i2, back, back1, back2⟩ _
    refine Rel.bind (Rel.refl _) fun iter1 _ => ?_
    exact loop1_congr DI IInst EInst same _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl good
  | some digest =>
    refine Rel.bind (Rel.refl _) ?_
    rintro ⟨_, ⟨a, i1⟩, cb, cb1⟩ _
    refine Rel.bind (Rel.refl _) fun i2 _ => Rel.bind (Rel.refl _) fun iter _ => Rel.bind (Rel.refl _) ?_
    rintro ⟨collected1, a1, i3, back, back1, back2⟩ _
    refine Rel.bind (Rel.refl _) fun iter1 _ => ?_
    exact loop3_congr DI IInst EInst same _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl good

end Congr
/-! ## The operation's encoding, written into a `Vec<u8>`

`WriteLeaf::as_bytes` writes the operation into the verifier's scratch buffer, a `Vec<u8>`, through
`bytes`' implementation of `BufMut` for `Vec<u8>`. The extraction leaves its `put_slice` opaque
(`Gen/FunsExternal.lean`): `VecPutSlice` is the one fact these proofs need of it. -/

/-- `<Vec<u8> as BufMut>::put_slice` appends the slice, when the result fits in memory. -/
def VecPutSlice : Prop := ∀ (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8),
  v.length + s.length ≤ Usize.max →
  alloc.vec.VecU8.Insts.BytesBufBuf_mutBufMut.put_slice v s ⦃ r => r.val = v.val ++ s.val ⦄

theorem vecPutSlice : VecPutSlice := fun v s room => by
  unfold alloc.vec.VecU8.Insts.BytesBufBuf_mutBufMut.put_slice
  step*

namespace vec_buf

@[local step] theorem put_slice.spec (put : VecPutSlice) (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8)
    (room : v.length + s.length ≤ Usize.max) :
    alloc.vec.VecU8.Insts.BytesBufBuf_mutBufMut.put_slice v s ⦃ r => r.val = v.val ++ s.val ⦄ :=
  put v s room

@[local step] theorem put_u8.spec (put : VecPutSlice) (b : alloc.vec.Vec Std.U8) (x : Std.U8)
    (room : b.length < Usize.max) :
    alloc.vec.VecU8.Insts.BytesBufBuf_mutBufMut.put_u8 b x ⦃ r =>
      r.val = b.val ++ [x] ⦄ := by
  unfold alloc.vec.VecU8.Insts.BytesBufBuf_mutBufMut.put_u8
  step*

theorem varint_write_loop.spec (buf : alloc.vec.Vec Std.U8)
    (bytes1 : Array Std.U8 19#usize) (len : Std.Usize) (val : Std.U64)
    (hroom : len.val + (encVarint val.val).length ≤ 19) :
    commonware_codec.varint.write_loop U64.Insts.Commonware_codecVarintSealedUPrim
      alloc.vec.VecU8.Insts.BytesBufBuf_mutBufMut buf 128#u64 bytes1 false len val
      ⦃ res =>
        let (buf', bytes2, len', val') := res
        buf' = buf ∧
        val'.val < 128 ∧
        len'.val + 1 = len.val + (encVarint val.val).length ∧
        bytes2.val.take len'.val ++ [UScalar.cast .U8 val'] =
          bytes1.val.take len.val ++ encVarint val.val ⦄ := by
  unfold commonware_codec.varint.write_loop
  dsimp only [U64.Insts.Commonware_codecVarintSealedUPrim, core.cmp.PartialOrdU64,
    U64.Insts.Commonware_codecVarintSealedUPrim.as_u8,
    core.ops.bit.ShrAssignU64Usize, core.ops.bit.ShrAssignU64Usize.shr_assign,
    liftFun2, core.cmp.impls.PartialOrdU64.ge, lift]
  simp only [commonware_codec.varint.CONTINUATION_BIT_MASK,
    commonware_codec.varint.DATA_BITS_PER_BYTE,
    Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
  split
  · rename_i hge
    have hv : 128 ≤ val.val := by simpa using hge
    have henc : encVarint val.val =
        UScalar.ofNatCore (val.val % 128 + 128) (by simp [U8.size]; omega) ::
          encVarint (val.val / 128) := by
      conv_lhs => unfold encVarint
      rw [ite_eq_right (by omega)]
    have hlen_lt : len.val < 19 := by
      rw [henc] at hroom
      simp only [List.length_cons] at hroom
      have hpos : 0 < (encVarint (val.val / 128)).length := by
        unfold encVarint; split <;> simp
      omega
    step as ⟨a, a_post⟩
    step as ⟨len2, len2_post⟩
    step as ⟨val1, val1_post⟩
    have hval1 : val1.val = val.val / 128 := by
      simp [val1_post, Nat.shiftRight_eq_div_pow]
    have hroom' : len2.val + (encVarint val1.val).length ≤ 19 := by
      rw [hval1]
      rw [henc] at hroom
      simp only [List.length_cons] at hroom
      omega
    step with varint_write_loop.spec buf a len2 val1 hroom' as ⟨res, res_post⟩
    rcases res with ⟨buf', bytes2, len', val'⟩
    simp only at res_post ⊢
    obtain ⟨rfl, hv', hlen', htake⟩ := res_post
    refine ⟨rfl, hv', ?_, ?_⟩
    · rw [henc]; simp only [List.length_cons]; rw [hval1] at hlen'; omega
    · rw [htake, a_post, len2_post, Array.set_val_eq,
        list_take_set_eq bytes1.val len.val _ (by simp [bytes1.property]; omega),
        List.append_assoc, List.singleton_append, cast_u8_or_128, hval1, henc]
  · rename_i hge
    have hv : val.val < 128 := by simpa using hge
    simp [encVarint_lt_128 val hv, hv]
termination_by val.val
decreasing_by omega

@[local step] theorem varint_write_u64.spec (put : VecPutSlice) (val : Std.U64) (buf : alloc.vec.Vec Std.U8)
    (room : buf.length + 10 ≤ Usize.max) :
    commonware_codec.varint.write U64.Insts.Commonware_codecVarintSealedUPrim
      alloc.vec.VecU8.Insts.BytesBufBuf_mutBufMut val buf
      ⦃ r => r.val = buf.val ++ encVarint val.val ⦄ := by
  unfold commonware_codec.varint.write
  dsimp only [U64.Insts.Commonware_codecVarintSealedUPrim.from_u8,
    U64.Insts.Commonware_codecVarintSealedUPrim.as_u8,
    core.cmp.PartialOrdU64, liftFun2, core.cmp.impls.PartialOrdU64.lt, lift]
  simp only [U64.Insts.Commonware_codecVarintSealedUPrim.BITS, core.mem.size_of_U64,
    commonware_codec.varint.BITS_PER_BYTE, commonware_codec.varint.DATA_BITS_PER_BYTE,
    commonware_codec.varint.CONTINUATION_BIT_MASK, Std.bind_ok]
  step as ⟨i, hi⟩
  have hi64 : i = 64#usize := by scalar_tac
  subst hi64
  have h64 : ¬ (64#usize ≤ 7#usize) := by decide
  rw [ite_eq_right h64]
  have hct : core.convert.num.FromU64U8.from 128#u8 = 128#u64 := by decide
  rw [hct]
  split
  · rename_i hlt
    have hv : val.val < 128 := by simpa using hlt
    rw [encVarint_lt_128 val hv]
    step*
  · rename_i hlt
    rw [div_ceil_64_7]
    simp only [Std.bind_ok]
    have hfl : ¬ (10#usize > (Array.to_slice (Array.repeat 19#usize 0#u8)).len) := by
      simp [Array.to_slice, Slice.len, Array.repeat]
    simp only [hfl, decide_false, ↓reduceIte, Std.bind_ok]
    have hlen10 := encVarint_length_le val
    step with varint_write_loop.spec buf (Array.repeat 19#usize 0#u8) 0#usize val (by simp; omega)
      as ⟨buf1, bytes2, len, val', hres⟩
    obtain ⟨rfl, hv', hlen', htake⟩ := hres
    simp only [List.take_zero, List.nil_append] at htake
    have hlen_lt : len.val < 19 := by omega
    step*
    have hslice : List.slice 0 (len.val + 1) bytes3.val = encVarint val.val := by
      simp only [List.slice, List.drop_zero, Nat.sub_zero]
      rw [bytes3_post, Array.set_val_eq,
        list_take_set_eq bytes2.val len.val _ (by simp [bytes2.property]; omega), htake]
    simp_all

@[local step] theorem u8_write.spec (put : VecPutSlice) (x : Std.U8) (buf : alloc.vec.Vec Std.U8)
    (room : buf.length < Usize.max) :
    U8.Insts.Commonware_codecCodecWrite.write alloc.vec.VecU8.Insts.BytesBufBuf_mutBufMut
      x buf ⦃ r => r.val = buf.val ++ [x] ⦄ := by
  unfold U8.Insts.Commonware_codecCodecWrite.write
  step*

@[local step] theorem bool_write.spec (put : VecPutSlice) (x : Bool) (buf : alloc.vec.Vec Std.U8)
    (room : buf.length < Usize.max) :
    Bool.Insts.Commonware_codecCodecWrite.write alloc.vec.VecU8.Insts.BytesBufBuf_mutBufMut
      x buf ⦃ r => r.val = buf.val ++ [if x then 1#u8 else 0#u8] ⦄ := by
  unfold Bool.Insts.Commonware_codecCodecWrite.write
  cases x <;> simp only [↓reduceIte, Bool.false_eq_true] <;> step*

@[local step] theorem raw_write.spec (put : VecPutSlice) (v : Raw) (buf : alloc.vec.Vec Std.U8)
    (room : buf.length + v.length ≤ Usize.max) :
    Raw.Insts.Commonware_codecCodecWrite.write alloc.vec.VecU8.Insts.BytesBufBuf_mutBufMut
      v buf ⦃ r => r.val = buf.val ++ v.val ⦄ := by
  unfold Raw.Insts.Commonware_codecCodecWrite.write
  step*
  · simp [alloc.vec.Vec.deref]; omega
  · simp [r_post, alloc.vec.Vec.deref]

@[local step] theorem location_write.spec (put : VecPutSlice) {F PT NT PHT : Type _} (FI : merkle.Family F PT NT PHT)
    (loc : merkle.location.Location F) (buf : alloc.vec.Vec Std.U8)
    (room : buf.length + 10 ≤ Usize.max) :
    merkle.location.Location.Insts.Commonware_codecCodecWrite.write FI
      alloc.vec.VecU8.Insts.BytesBufBuf_mutBufMut loc buf
      ⦃ r => r.val = buf.val ++ encVarint loc.1.val ⦄ := by
  unfold merkle.location.Location.Insts.Commonware_codecCodecWrite.write
    commonware_codec.varint.UInt.Insts.Commonware_codecCodecWrite.write
  rcases loc with ⟨i, pd⟩
  simp only []
  step*

/-- The `Write` implementation of a fitting operation writes `encV` into an empty `Vec<u8>`. -/
theorem write_op.spec {F PT NT PHT : Type} (FI : merkle.Family F PT NT PHT) (put : VecPutSlice)
    (op : Op) (fit : Fits op) (op' : qmdb.keyless.operation.Operation F Raw)
    (hop : op' = match op with
      | .Append v => .Append v
      | .Commit none f => .Commit none (f, ())
      | .Commit (some m) f => .Commit (some m) (f, ())) :
    (opVarEncodeInst FI).WriteInst.write alloc.vec.VecU8.Insts.BytesBufBuf_mutBufMut op'
      (alloc.vec.Vec.new Std.U8) ⦃ v => v.val = encV op ⦄ := by
  subst hop
  dsimp only [opVarEncodeInst, rawVarValueInst, commonware_codec.codec.Encode.Blanket,
    qmdb.value.VariableValue.Blanket, commonware_codec.codec.CodecShared.Blanket,
    commonware_codec.codec.Codec.Blanket]
  unfold qmdb.keyless.operation.Operation.Insts.Commonware_codecCodecWrite.write
    qmdb.value.VariableEncoding.Insts.Commonware_storageQmdbKeylessOperationOperationCodec
    qmdb.value.VariableEncoding.Insts.Commonware_storageQmdbKeylessOperationOperationCodec.write_operation
    qmdb.operation.write_commit_variable
    core.option.Option.Insts.Commonware_codecCodecWrite.write
  rcases op with v | ⟨_ | m, f⟩ <;> simp only [Fits] at fit <;>
    simp only [core.option.Option.is_some, Option.isSome_none, Option.isSome_some,
      APPEND_CONTEXT, COMMIT_CONTEXT, Std.bind_ok] <;>
    step* <;> simp_all [encV, alloc.vec.Vec.length]; try scalar_tac

end vec_buf

/-- `WriteLeaf::as_bytes` on a fitting keyless operation reads the bytes `variable` gives, whatever
the scratch buffer holds. -/
theorem writeLeaf_as_bytes {F PT NT PHT : Type} {AI : assumed.AF F PT NT PHT} (put : VecPutSlice)
    (op : Op) (fit : Fits op) (op' : qmdb.keyless.operation.Operation F Raw)
    (hop : op' = match op with
      | .Append v => .Append v
      | .Commit none f => .Commit none (f, ())
      | .Commit (some m) f => .Commit (some m) (f, ()))
    (b : bytes.bytes.Bytes) (hb : b.data.val = encV op) (scratch : alloc.vec.Vec Std.U8) :
    (merkle.proof.WriteLeaf.Insts.Commonware_storageMerkleProofLeafBytes
      (opVarEncodeInst AI.FamilyInst).WriteInst).as_bytes op' scratch = ok (b.data.deref, b.data) := by
  obtain ⟨sc, hsc, hv⟩ := spec_exists (vec_buf.write_op.spec AI.FamilyInst put op fit op' hop)
  have : sc = b.data := (alloc.vec.Vec.eq_iff _ _).mpr (by rw [hv, hb])
  subst this
  show merkle.proof.WriteLeaf.Insts.Commonware_storageMerkleProofLeafBytes.as_bytes _ _ _ = _
  unfold merkle.proof.WriteLeaf.Insts.Commonware_storageMerkleProofLeafBytes.as_bytes
  dsimp only [opVarEncodeInst, commonware_codec.codec.Encode.Blanket] at hsc ⊢
  simp only [alloc.vec.Vec.clear_eq, Std.bind_ok, alloc.vec.Vec.as_slice_eq, hsc]

abbrev BytesAsRef := bytes.bytes.Bytes.Insts.CoreConvertAsRefSliceU8

theorem bytes_as_ref : ∀ b, ∃ s, (BytesAsRef).as_ref b = ok s :=
  fun b => ⟨b.data.deref, rfl⟩

theorem elemF_bytes (b : bytes.bytes.Bytes) :
    elemF (leafBytes_blanket bytes_as_ref) b = b.data.deref := by
  rw [elemF_blanket bytes_as_ref]
  have h1 : (BytesAsRef).as_ref b = ok b.data.deref := rfl
  have h2 := Classical.choose_spec (bytes_as_ref b)
  exact Eq.mp ok.injEq (h2.symm.trans h1)

private theorem spec_self {α : Type _} {m : RustM α} (h : m ⦃ _ => True ⦄) :
    m ⦃ res => m = ok res ⦄ := by
  obtain ⟨v, hv, _⟩ := spec_exists h
  rw [hv]; simp

private theorem ok_of_spec {α : Type _} {m : RustM α} {v : α} (h : m ⦃ x => x = v ⦄) :
    m = ok v := by
  obtain ⟨x, hx, rfl⟩ := spec_exists h
  exact hx

private theorem outside_spec (first start «end» : Std.U64) (height : Std.U32)
    (h64 : height.val < 64) :
    (if first >= «end» then ok true
      else if first < start then do let i ← start - first; let i1 ← 1#u64 <<< height; ok (i >= i1)
      else ok false) ⦃ b =>
        b = decide (first.val ≥ «end».val ∨ (first.val < start.val ∧ start.val - first.val ≥ 2 ^ height.val)) ⦄ := by
  by_cases h1 : first >= «end»
  · simp only [h1, ↓reduceIte, Std.WP.spec_ok, show first.val ≥ «end».val by scalar_tac, true_or, decide_true]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : first < start
    · simp only [h2, ↓reduceIte]
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      have hge : ¬first.val ≥ «end».val := by scalar_tac
      have hlt : first.val < start.val := by scalar_tac
      by_cases h3 : i >= i1
      · simp [h3, hge, hlt]; scalar_tac
      · simp [h3, hge, hlt]; scalar_tac
    · simp only [h2, ↓reduceIte, Std.WP.spec_ok]
      have hge : ¬first.val ≥ «end».val := by scalar_tac
      have hlt : ¬first.val < start.val := by scalar_tac
      simp [hge, hlt]

private abbrev emptyBuf : bytes.bytes_mut.BytesMut := { data := alloc.vec.Vec.new Std.U8 }

/-- `rebuild` with `AE1` on `els1` returns the same result as `rebuild` with `AE2` on `els2`
for a 1-element range (`end = start + 1`) when both slices have the same length and produce the
same leaf bytes at each index on an empty scratch buffer. -/
private theorem rebuild_eq {N E1 E2 : Type _} {HN : merkle.formal.environment.proof.element.Nodes N D}
    {AD : core.convert.AsRef D (Slice Std.U8)} {nodes : N} (law : Lawful HN AD nodes)
    {AE1 : merkle.formal.environment.proof.LeafBytes E1} {AE2 : merkle.formal.environment.proof.LeafBytes E2}
    (ae2 : ∀ e, ∃ s, ∀ scratch, ∃ scratch', AE2.as_bytes e scratch = ok (s, scratch'))
    (start «end» : Std.U64) (hcount : «end».val = start.val + 1) (siblings : Slice D)
    (els1 : Slice E1) (els2 : Slice E2) (hlen : els1.length = els2.length)
    (heq : ∀ (i : Nat) (h1 : i < els1.val.length) (h2 : i < els2.val.length),
      ∃ sc1', AE1.as_bytes (els1.val[i]'h1) emptyBuf = ok (elemF ae2 (els2.val[i]'h2), sc1')) :
    ∀ (n : Nat) (pos : Std.U64) (height : Std.U32) (first : Std.U64) (cursor : Std.Usize)
      (collected : alloc.vec.Vec (Std.U64 × D)) (sc1 sc2 : bytes.bytes_mut.BytesMut),
      height.val = n →
      (first.val < «end».val ∧ (first.val < start.val → start.val - first.val < 2 ^ n) → sc1 = emptyBuf) →
      merkle.formal.environment.proof.range.rebuild HN AE1 nodes pos height first ⟨start, «end», els1, siblings⟩
        cursor false collected sc1 ⦃ res =>
          ((first.val ≥ «end».val ∨ (first.val < start.val ∧ start.val - first.val ≥ 2 ^ n)) → res.2.2 = sc1) ∧
          ∃ sc2', merkle.formal.environment.proof.range.rebuild HN AE2 nodes pos height first ⟨start, «end», els2, siblings⟩
            cursor false collected sc2 = ok (res.1, res.2.1, sc2') ⦄ := by
  have hlen' : els1.len = els2.len := UScalar.eq_of_val_eq (by simpa [Slice.len_val, Slice.length] using hlen)
  intro n
  induction n with
  | zero =>
    intro pos height first cursor collected sc1 sc2 hh hsc
    rw [merkle.formal.environment.proof.range.rebuild]
    have h64 : ¬height >= 64#u32 := by scalar_tac
    have hz : height = 0#u32 := UScalar.eq_of_val_eq (by simpa using hh)
    simp only [h64, ↓reduceIte]
    obtain ⟨outside, hout, hout_eq⟩ := spec_exists (outside_spec first start «end» height (by omega))
    rw [hout]; simp only [Std.bind_ok]
    cases outside with
    | true =>
      simp only [↓reduceIte]
      by_cases hc : cursor >= siblings.len
      · simp only [hc, ↓reduceIte, Std.WP.spec_ok]
        refine ⟨fun _ => trivial, sc2, ?_⟩
        rw [merkle.formal.environment.proof.range.rebuild]; simp only [h64, ↓reduceIte]; rw [hout]; simp [hc, Std.bind_ok]
      · simp only [hc, ↓reduceIte]
        step as ⟨t, ht⟩
        step as ⟨i1, hi1⟩
        refine ⟨fun _ => trivial, sc2, ?_⟩
        rw [merkle.formal.environment.proof.range.rebuild]; simp only [h64, ↓reduceIte]; rw [hout]
        have ht' : Slice.index_usize siblings cursor = ok t := by
          rw [ht]; simp [Slice.index_usize, show cursor.val < siblings.val.length by scalar_tac]
        have hi1' : cursor + 1#usize = ok i1 := ok_of_spec (by step; apply UScalar.eq_of_val_eq; omega)
        simp [hc, ht', hi1', Std.bind_ok]
    | false =>
      have hin : first.val < «end».val ∧ (first.val < start.val → start.val - first.val < 2 ^ 0) := by
        rw [hh] at hout_eq; have h := hout_eq.symm
        simp only [decide_eq_false_iff_not, not_or, not_and, not_le] at h
        exact ⟨by omega, h.2⟩
      have hsc_eq : sc1 = emptyBuf := hsc hin
      have hnot_out : ¬(first.val ≥ «end».val ∨ (first.val < start.val ∧ start.val - first.val ≥ 2 ^ 0)) := by
        omega
      simp only [Bool.false_eq_true, ↓reduceIte, hz]
      step as ⟨index1, hidx1⟩
      step as ⟨i1, hi1⟩
      have hidx1' : first - start = ok index1 := ok_of_spec (by step; apply UScalar.eq_of_val_eq; omega)
      have hout0 := hout
      rw [hz] at hout0
      by_cases hge : index1 >= i1
      · simp only [hge, ↓reduceIte, Std.WP.spec_ok]
        refine ⟨fun h => absurd h hnot_out, sc2, ?_⟩
        have hge2 : ¬index1.val < els2.val.length := by
          have := cast_len_u64 els1; have : els1.length = els2.val.length := by simpa [Slice.length] using hlen
          scalar_tac
        rw [merkle.formal.environment.proof.range.rebuild]; simp only [show ¬(0#u32 >= 64#u32) by decide, ↓reduceIte]; rw [hout0]
        simp [hidx1', hi1, hlen', hge, hge2, lift, Std.bind_ok]
      · simp only [hge, ↓reduceIte]
        step as ⟨i2, hi2⟩
        have hlt1 : i2.val < els1.val.length := by
          have hi_lt : index1.val < els1.length := by
            have := cast_len_u64 els1; scalar_tac
          have hcast := cast_usize_val els1 index1 hi_lt
          rw [hi2, hcast]; exact hi_lt
        have hlt2 : i2.val < els2.val.length := by simpa [Slice.length, hlen] using hlt1
        step as ⟨t1, ht1⟩
        obtain ⟨sc1', hsc1'⟩ := heq i2.val hlt1 hlt2
        rw [ht1, hsc_eq, hsc1']; simp only [Std.bind_ok]
        obtain ⟨sc2', hsc2'⟩ := Classical.choose_spec (ae2 (els2.val[i2.val]'hlt2)) sc2
        step as ⟨d, hd⟩
        refine ⟨fun h => absurd h hnot_out, sc2', ?_⟩
        have hlt_idx : index1.val < els2.val.length := by
          have := cast_len_u64 els1; have : els1.length = els2.val.length := by simpa [Slice.length] using hlen
          scalar_tac
        rw [merkle.formal.environment.proof.range.rebuild]; simp only [show ¬(0#u32 >= 64#u32) by decide, ↓reduceIte]; rw [hout0]
        have ht2 : Slice.index_usize els2 i2 = ok (els2.val[i2.val]'hlt2) := by
          simp [Slice.index_usize, hlt2]
        have hld : HN.leaf_digest nodes pos (elemF ae2 (els2.val[i2.val]'hlt2)) = ok d :=
          ok_of_spec (by step as ⟨v, hv⟩; rw [hv, ← hd])
        dsimp only [elemF] at hld
        simp [hidx1', hi1, hlen', hge, show ¬els2.val.length ≤ index1.val by omega, ← hi2, ht2, hsc2', hld, lift, Std.bind_ok]
  | succ n ih =>
    intro pos height first cursor collected sc1 sc2 hh hsc
    rw [merkle.formal.environment.proof.range.rebuild]
    by_cases h64 : height >= 64#u32
    · simp only [h64, ↓reduceIte, Std.WP.spec_ok]
      refine ⟨fun _ => trivial, sc2, ?_⟩
      rw [merkle.formal.environment.proof.range.rebuild]; simp [h64]
    · simp only [h64, ↓reduceIte]
      obtain ⟨outside, hout, hout_eq⟩ := spec_exists (outside_spec first start «end» height (by scalar_tac))
      rw [hout]; simp only [Std.bind_ok]
      cases outside with
      | true =>
        simp only [↓reduceIte]
        by_cases hc : cursor >= siblings.len
        · simp only [hc, ↓reduceIte, Std.WP.spec_ok]
          refine ⟨fun _ => trivial, sc2, ?_⟩
          rw [merkle.formal.environment.proof.range.rebuild]; simp only [h64, ↓reduceIte]; rw [hout]; simp [hc, Std.bind_ok]
        · simp only [hc, ↓reduceIte]
          step as ⟨t, ht⟩
          step as ⟨i1, hi1⟩
          refine ⟨fun _ => trivial, sc2, ?_⟩
          rw [merkle.formal.environment.proof.range.rebuild]; simp only [h64, ↓reduceIte]; rw [hout]
          have ht' : Slice.index_usize siblings cursor = ok t := by
            rw [ht]; simp [Slice.index_usize, show cursor.val < siblings.val.length by scalar_tac]
          have hi1' : cursor + 1#usize = ok i1 := ok_of_spec (by step; apply UScalar.eq_of_val_eq; omega)
          simp [hc, ht', hi1', Std.bind_ok]
      | false =>
        have hin : first.val < «end».val ∧ (first.val < start.val → start.val - first.val < 2 ^ (n + 1)) := by
          rw [hh] at hout_eq; have h := hout_eq.symm
          simp only [decide_eq_false_iff_not, not_or, not_and, not_le] at h
          exact ⟨by omega, h.2⟩
        have hsc_eq : sc1 = emptyBuf := hsc hin
        have hnot_out : ¬(first.val ≥ «end».val ∨ (first.val < start.val ∧ start.val - first.val ≥ 2 ^ (n + 1))) := by
          omega
        have hnz : ¬height = 0#u32 := fun e => by rw [e] at hh; simp at hh
        simp only [Bool.false_eq_true, ↓reduceIte, hnz]
        step as ⟨left, right, hch⟩
        step as ⟨i, hi⟩
        step as ⟨half, hhalf⟩
        have hmax_le : first.val ≤ (core.num.U64.MAX).val := by rw [u64_max_val]; scalar_tac
        step as ⟨i1_, hi1⟩
        have hch' : HN.children nodes pos height = ok (left, right) :=
          ok_of_spec (by step as ⟨p, hp⟩; exact hp.trans hch.symm)
        have hi' : height - 1#u32 = ok i := ok_of_spec (by step; apply UScalar.eq_of_val_eq; omega)
        have hhalf' : 1#u64 <<< i = ok half := ok_of_spec (by step; apply UScalar.eq_of_val_eq; simp [hhalf, *])
        have hi1' : core.num.U64.MAX - first = ok i1_ := ok_of_spec (by step; apply UScalar.eq_of_val_eq; omega)
        by_cases hgt : half > i1_
        · simp only [hgt, ↓reduceIte, Std.WP.spec_ok]
          have hgt_lt : i1_.val < half.val := by scalar_tac
          refine ⟨fun h => absurd h hnot_out, sc2, ?_⟩
          rw [merkle.formal.environment.proof.range.rebuild]; simp only [h64, ↓reduceIte]; rw [hout]
          simp [hnz, hch', hi', hhalf', hi1', hgt, hgt_lt, Std.bind_ok]
        · simp only [hgt, ↓reduceIte]
          have hle_i1 : half.val ≤ i1_.val := by scalar_tac
          have hnot_lt : ¬i1_.val < half.val := by omega
          step with ih left i first cursor collected sc1 sc2 (by omega) (fun _ => hsc_eq)
            as ⟨rL, col1, sc1_1, hL_out, sc2_1, hL2⟩
          cases rL with
          | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame, core.convert.FromSame.from, Std.bind_assoc, Std.bind_ok]
            refine ⟨fun h => absurd h hnot_out, sc2_1, ?_⟩
            rw [merkle.formal.environment.proof.range.rebuild]; simp only [h64, ↓reduceIte]; rw [hout]
            simp [hnz, hch', hi', hhalf', hi1', hgt, hle_i1, hnot_lt, hL2,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame, core.convert.FromSame.from, Std.bind_assoc, Std.bind_ok]
          | Ok valL =>
            obtain ⟨ld, cur1⟩ := valL
            simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
            have hfh : first.val + half.val ≤ U64.max := by
              have hrm : U64.rMax = U64.max := by simpa [UScalar.rMax, UScalar.max] using UScalar.rMax_eq_max .U64
              omega
            step as ⟨i2, hi2⟩
            have hi2' : first + half = ok i2 := ok_of_spec (by step; apply UScalar.eq_of_val_eq; omega)
            have hscR : i2.val < «end».val ∧ (i2.val < start.val → start.val - i2.val < 2 ^ n) →
                sc1_1 = emptyBuf := by
              intro hR_in
              have hhalf_v : half.val = 2 ^ n := by rw [hhalf]; congr 1; omega
              have hpos := Nat.two_pow_pos n
              have hL_out' : first.val ≥ «end».val ∨ (first.val < start.val ∧ start.val - first.val ≥ 2 ^ n) := by
                right; omega
              rw [hL_out hL_out', hsc_eq]
            step with ih right i i2 cur1 col1 sc1_1 sc2_1 (by omega) hscR
              as ⟨rR, col2, sc1_2, _, sc2_2, hR2⟩
            cases rR with
            | Err e =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame, core.convert.FromSame.from, Std.bind_assoc, Std.bind_ok]
              refine ⟨fun h => absurd h hnot_out, sc2_2, ?_⟩
              rw [merkle.formal.environment.proof.range.rebuild]; simp only [h64, ↓reduceIte]; rw [hout]
              simp [hnz, hch', hi', hhalf', hi1', hgt, hle_i1, hnot_lt, hL2, hi2', hR2,
                core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame, core.convert.FromSame.from, Std.bind_assoc, Std.bind_ok]
            | Ok valR =>
              obtain ⟨rd, cur2⟩ := valR
              simp only [core.result.Result.Insts.CoreOpsTry.branch, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
              step as ⟨nd, hnd⟩
              refine ⟨fun h => absurd h hnot_out, sc2_2, ?_⟩
              rw [merkle.formal.environment.proof.range.rebuild]; simp only [h64, ↓reduceIte]; rw [hout]
              have hnd' : HN.node_digest nodes pos ld rd = ok nd :=
                ok_of_spec (by step as ⟨v, hv⟩; rw [hv, ← hnd])
              simp [hnz, hch', hi', hhalf', hi1', hgt, hle_i1, hnot_lt, hL2, hi2', hR2, hnd',
                core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]

private theorem rebuild_peaks_eq {N E1 E2 : Type _} {HN : merkle.formal.environment.proof.element.Nodes N D}
    {AD : core.convert.AsRef D (Slice Std.U8)} {nodes : N} (law : Lawful HN AD nodes)
    {AE1 : merkle.formal.environment.proof.LeafBytes E1} {AE2 : merkle.formal.environment.proof.LeafBytes E2}
    (ae2 : ∀ e, ∃ s, ∀ scratch, ∃ scratch', AE2.as_bytes e scratch = ok (s, scratch'))
    (peaks : Slice merkle.formal.environment.proof.element.Peak) (start «end» : Std.U64)
    (hcount : «end».val = start.val + 1) (siblings : Slice D)
    (els1 : Slice E1) (els2 : Slice E2) (hlen : els1.length = els2.length)
    (heq : ∀ (i : Nat) (h1 : i < els1.val.length) (h2 : i < els2.val.length),
      ∃ sc1', AE1.as_bytes (els1.val[i]'h1) emptyBuf = ok (elemF ae2 (els2.val[i]'h2), sc1'))
    (hdisj : ∀ a b (ha : a < peaks.val.length) (hb : b < peaks.val.length), a < b →
      (peaks.val[a]'ha).start.val + 2 ^ (peaks.val[a]'ha).height.val ≤ (peaks.val[b]'hb).start.val) :
    ∀ (m : Nat) (k last : Std.Usize) (cursor : Std.Usize)
      (collected : alloc.vec.Vec (Std.U64 × D)) (list : alloc.vec.Vec D)
      (sc1 sc2 : bytes.bytes_mut.BytesMut),
      last.val - k.val = m → list.length + m ≤ Std.Usize.max →
      (∀ (hk : k.val < peaks.val.length), (peaks.val[k.val]'hk).start.val < «end».val → sc1 = emptyBuf) →
      merkle.formal.environment.proof.range.rebuild_peaks HN AE1 nodes peaks k last ⟨start, «end», els1, siblings⟩
        cursor false collected list sc1 ⦃ res =>
          res.2.2.1.length ≤ list.length + m ∧
          ∃ sc2', merkle.formal.environment.proof.range.rebuild_peaks HN AE2 nodes peaks k last ⟨start, «end», els2, siblings⟩
            cursor false collected list sc2 = ok (res.1, res.2.1, res.2.2.1, sc2') ⦄ := by
  intro m
  induction m with
  | zero =>
    intro k last cursor collected list sc1 sc2 hm _ _
    rw [merkle.formal.environment.proof.range.rebuild_peaks]
    have hge : k >= last := by scalar_tac
    simp only [hge, ↓reduceIte, Std.WP.spec_ok]
    refine ⟨by omega, sc2, ?_⟩
    rw [merkle.formal.environment.proof.range.rebuild_peaks]; simp [hge]
  | succ m ih =>
    intro k last cursor collected list sc1 sc2 hm hroom hsc
    rw [merkle.formal.environment.proof.range.rebuild_peaks]
    have hlt : ¬k >= last := by scalar_tac
    simp only [hlt, ↓reduceIte]
    by_cases hki : k >= peaks.len
    · simp only [hki, ↓reduceIte, Std.WP.spec_ok]
      refine ⟨by omega, sc2, ?_⟩
      rw [merkle.formal.environment.proof.range.rebuild_peaks]; simp [hlt, hki]
    · simp only [hki, ↓reduceIte]
      have hklt : k.val < peaks.val.length := by scalar_tac
      step as ⟨peak, hpeak⟩
      step with rebuild_eq law ae2 start «end» hcount siblings els1 els2 hlen heq peak.height.val
        peak.position peak.height peak.start cursor collected sc1 sc2 rfl
        (fun h => hsc hklt (by rw [← hpeak]; exact h.1))
        as ⟨r0, col1, sc1_1, hr0_out, sc2_1, hr02⟩
      have hpeak' : Slice.index_usize peaks k = ok peak := by
        rw [hpeak]; simp [Slice.index_usize, hklt]
      cases r0 with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from, Std.bind_assoc, Std.bind_ok]
        refine ⟨sc2_1, ?_⟩
        rw [merkle.formal.environment.proof.range.rebuild_peaks]
        simp [hlt, hki, hpeak', hr02, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from, Std.bind_assoc, Std.bind_ok]
      | Ok val =>
        obtain ⟨digest, cur1⟩ := val
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
        step as ⟨list1, hlist1⟩
        step as ⟨k1, hk1⟩
        have hlist1' : alloc.vec.Vec.push list digest = ok list1 :=
          ok_of_spec (by step as ⟨v, hv⟩; exact (alloc.vec.Vec.eq_iff _ _).mpr (by rw [hv, hlist1]))
        have hk1' : k + 1#usize = ok k1 := ok_of_spec (by step; apply UScalar.eq_of_val_eq; omega)
        have hsc1 : ∀ (hk1lt : k1.val < peaks.val.length),
            (peaks.val[k1.val]'hk1lt).start.val < «end».val → sc1_1 = emptyBuf := by
          intro hk1lt hlt1
          have hd := hdisj k.val k1.val hklt hk1lt (by scalar_tac)
          have hpos := Nat.two_pow_pos (peaks.val[k.val]'hklt).height.val
          have hpk_out : peak.start.val ≥ «end».val ∨
              (peak.start.val < start.val ∧ start.val - peak.start.val ≥ 2 ^ peak.height.val) := by
            rw [hpeak]; right; omega
          rw [hr0_out hpk_out]
          exact hsc hklt (by omega)
        step with ih k1 last cur1 col1 list1 sc1_1 sc2_1 (by omega) (by
          have := congrArg List.length hlist1
          simp only [List.length_append, List.length_singleton, alloc.vec.Vec.length] at this hroom ⊢
          omega) hsc1 as ⟨res, hres_len, sc2', hrec2⟩
        refine ⟨by
          have := congrArg List.length hlist1
          simp only [List.length_append, List.length_singleton, alloc.vec.Vec.length] at this hres_len ⊢
          omega, sc2', ?_⟩
        rw [merkle.formal.environment.proof.range.rebuild_peaks]
        simp [hlt, hki, hpeak', hr02, hlist1', hk1', hrec2, core.result.Result.Insts.CoreOpsTry.branch,
          Std.bind_ok]

private theorem validFrom_ge : ∀ (peaks : List merkle.formal.environment.proof.element.Peak) (s leaves : Nat),
    ValidFrom peaks s leaves →
    ∀ c (hc : c < peaks.length), s ≤ (peaks[c]'hc).start.val := by
  intro peaks
  induction peaks with
  | nil => intro _ _ _ c hc; simp at hc
  | cons q qs ih =>
    intro s leaves hv c hc
    obtain ⟨hqst, _, _, hvq⟩ := hv
    cases c with
    | zero => simp [hqst]
    | succ c' =>
      have := ih (s + 2 ^ q.height.val) leaves hvq c' (by simpa using hc)
      have hp := Nat.two_pow_pos q.height.val
      simp only [List.getElem_cons_succ]
      omega

private theorem validFrom_disj : ∀ (peaks : List merkle.formal.environment.proof.element.Peak) (s leaves : Nat),
    ValidFrom peaks s leaves →
    ∀ a b (ha : a < peaks.length) (hb : b < peaks.length), a < b →
      (peaks[a]'ha).start.val + 2 ^ (peaks[a]'ha).height.val ≤ (peaks[b]'hb).start.val := by
  intro peaks
  induction peaks with
  | nil => intro _ _ _ a _ ha; simp at ha
  | cons p rest ih =>
    intro s leaves hv a b ha hb hab
    obtain ⟨hst, _, _, hv'⟩ := hv
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, hst]
        exact validFrom_ge rest (s + 2 ^ p.height.val) leaves hv' b' (by simpa using hb)
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [List.getElem_cons_succ]
        exact ih _ _ hv' a' b' (by simpa using ha) (by simpa using hb) (by omega)

set_option maxHeartbeats 800000 in
private theorem range_root_eq {N E1 E2 : Type _} {HN : merkle.formal.environment.proof.element.Nodes N D}
    {AD : core.convert.AsRef D (Slice Std.U8)} {nodes : N} (law : Lawful HN AD nodes)
    {AE1 : merkle.formal.environment.proof.LeafBytes E1} {AE2 : merkle.formal.environment.proof.LeafBytes E2}
    (ae2 : ∀ e, ∃ s, ∀ scratch, ∃ scratch', AE2.as_bytes e scratch = ok (s, scratch'))
    (leaves : Std.U64) (inactive : Std.Usize) (start : Std.U64)
    (els1 : Slice E1) (els2 : Slice E2) (digests : Slice D) (hlen : els1.length = els2.length)
    (heq : ∀ (i : Nat) (h1 : i < els1.val.length) (h2 : i < els2.val.length),
      ∃ sc1', AE1.as_bytes (els1.val[i]'h1) emptyBuf = ok (elemF ae2 (els2.val[i]'h2), sc1')) :
    merkle.formal.environment.proof.range.range_root HN AE1 nodes leaves inactive start 1#u64 els1 digests false
      (alloc.vec.Vec.new (Std.U64 × D)) ⦃ res =>
        merkle.formal.environment.proof.range.range_root HN AE2 nodes leaves inactive start 1#u64 els2 digests false
          (alloc.vec.Vec.new (Std.U64 × D)) = ok res ⦄ := by
  have hrl : merkle.formal.environment.proof.range.range_list HN AE1 nodes leaves inactive start 1#u64 els1 digests false
      (alloc.vec.Vec.new (Std.U64 × D)) ⦃ res =>
        merkle.formal.environment.proof.range.range_list HN AE2 nodes leaves inactive start 1#u64 els2 digests false
          (alloc.vec.Vec.new (Std.U64 × D)) = ok res ⦄ := by
    unfold merkle.formal.environment.proof.range.range_list
    have hc0 : ¬1#u64 = 0#u64 := by decide
    simp only [hc0, ↓reduceIte]
    by_cases hsl : start >= leaves
    · simp only [hsl, ↓reduceIte, Std.WP.spec_ok]
    simp only [hsl, ↓reduceIte]
    obtain ⟨i, hi, hiv⟩ := spec_exists (U64.sub_spec (x := leaves) (y := start) (by scalar_tac))
    rw [hi]; simp only [Std.bind_ok]
    by_cases hci : 1#u64 > i
    · simp only [hci, ↓reduceIte, Std.WP.spec_ok]
    simp only [hci, ↓reduceIte]
    obtain ⟨«end», hend, hendv⟩ := spec_exists (U64.add_spec (x := start) (y := 1#u64) (by scalar_tac))
    rw [hend]; simp only [Std.bind_ok]
    obtain ⟨o, ho⟩ := law.peaks_ok leaves
    simp only [ho, Std.bind_ok]
    cases o with
    | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, Std.bind_assoc, Std.bind_ok]
    | some val =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      by_cases h64 : val.len > 64#usize
      · simp only [h64, ↓reduceIte, Std.WP.spec_ok]
      simp only [h64, ↓reduceIte]
      obtain ⟨b, hb, hbv⟩ := spec_exists (valid_peaks.spec val.deref 0#usize 0#u64 leaves)
      rw [hb]; simp only [Std.bind_ok]
      cases b with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Std.WP.spec_ok]
      | true =>
        simp only [↓reduceIte]
        have hvf : ValidFrom val.deref.val 0 leaves.val := by
          have := hbv.mp rfl; simpa using this
        obtain ⟨b1, hb1⟩ := law.backward_ok
        simp only [hb1, Std.bind_ok]
        obtain ⟨o1, ho1, ho1v⟩ := spec_exists (range_layout.spec val.deref inactive b1 start «end»)
        rw [ho1]; simp only [Std.bind_ok]
        cases o1 with
        | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, core.convert.FromSame.from, Std.bind_assoc, Std.bind_ok]
        | some val1 =>
          simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
          have hlay := ho1v val1 rfl
          have hval_le : val.length ≤ 64 := by scalar_tac
          have hval_len : val.len.val = val.deref.length := by simp [alloc.vec.Vec.len, Slice.length, deref_val]
          have hval_dlen : val.deref.length ≤ 64 := by simpa [Slice.length, deref_val] using hval_le
          have hfold_le : val1.folded.val ≤ val1.first.val := by
            have := hlay.2.2.2.2.2.2.2.1; split_ifs at this <;> omega
          have hla_le : val1.listed_after.val ≤ val.deref.length - val1.last.val := by
            have := hlay.2.2.2.2.2.2.2.2; split_ifs at this <;> omega
          obtain ⟨leading, hlead, hleadv⟩ : ∃ leading, (if val1.folded > 0#usize then ok 1#usize else ok 0#usize) = ok leading ∧ leading.val ≤ 1 := by
            by_cases h : val1.folded > 0#usize <;> [exact ⟨1#usize, by simp [h], by scalar_tac⟩; exact ⟨0#usize, by simp [h], by scalar_tac⟩]
          rw [hlead]; simp only [Std.bind_ok]
          obtain ⟨after, hafter, hafterv⟩ := spec_exists (Usize.sub_spec (x := val.len) (y := val1.last) (by omega))
          rw [hafter]; simp only [Std.bind_ok]
          obtain ⟨trailing, htrail, htrailv⟩ : ∃ trailing, (if val1.listed_after < after then ok 1#usize else ok 0#usize) = ok trailing ∧ trailing.val ≤ 1 := by
            by_cases h : val1.listed_after < after <;> [exact ⟨1#usize, by simp [h], by scalar_tac⟩; exact ⟨0#usize, by simp [h], by scalar_tac⟩]
          rw [htrail]; simp only [Std.bind_ok]
          obtain ⟨listed_before, hlb, hlbv⟩ := spec_exists (Usize.sub_spec (x := val1.first) (y := val1.folded) (by omega))
          rw [hlb]; simp only [Std.bind_ok]
          obtain ⟨i3, hi3, hi3v⟩ := spec_exists (Usize.add_spec (x := leading) (y := listed_before) (by scalar_tac))
          rw [hi3]; simp only [Std.bind_ok]
          obtain ⟨i4, hi4, hi4v⟩ := spec_exists (Usize.add_spec (x := i3) (y := val1.listed_after) (by scalar_tac))
          rw [hi4]; simp only [Std.bind_ok]
          obtain ⟨head, hhead, hheadv⟩ := spec_exists (Usize.add_spec (x := i4) (y := trailing) (by scalar_tac))
          rw [hhead]; simp only [Std.bind_ok]
          obtain ⟨o2, ho2, ho2v⟩ := spec_exists (total_siblings.spec val.deref val1.first val1.last start «end»)
          rw [ho2]; simp only [Std.bind_ok]
          cases o2 with
          | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame, core.convert.FromSame.from, Std.bind_assoc, Std.bind_ok]
          | some val2 =>
            simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
            by_cases hi5 : digests.len < head
            · simp only [hi5, ↓reduceIte, Std.WP.spec_ok]
            simp only [hi5, ↓reduceIte]
            obtain ⟨i7, hi7, hi7v⟩ := spec_exists (Usize.sub_spec (x := digests.len) (y := head) (by scalar_tac))
            rw [hi7]; simp only [Std.bind_ok]
            by_cases h7lt : i7 < val2
            · simp only [h7lt, ↓reduceIte, Std.WP.spec_ok]
            simp only [h7lt, ↓reduceIte]
            by_cases h7gt : i7 > val2
            · simp only [h7gt, ↓reduceIte, Std.WP.spec_ok]
            simp only [h7gt, ↓reduceIte]
            obtain ⟨⟨collected1, list⟩, hl0, hl0v⟩ := spec_exists
              (range_list_loop0.spec digests (alloc.vec.Vec.new (Std.U64 × D)) val val1.folded
                leading listed_before (alloc.vec.Vec.new D) 0#usize
                (by scalar_tac) (by scalar_tac) (by simp [alloc.vec.Vec.length]; scalar_tac))
            rw [hl0]; simp only [Std.bind_ok]
            have hs3_spec : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice D)
                digests { start := head } ⦃ _ => True ⦄ := by step*
            obtain ⟨s3, hs3, _⟩ := spec_exists hs3_spec
            rw [hs3]; simp only [Std.bind_ok]
            have hnew : bytes.bytes_mut.BytesMut.new = ok emptyBuf := rfl
            rw [hnew]; simp only [Std.bind_ok]
            have hroom : list.length + (val1.last.val - val1.first.val) ≤ Std.Usize.max := by
              have : list.length ≤ 65 := by simp [alloc.vec.Vec.length, hl0v]; scalar_tac
              scalar_tac
            refine WP.spec_bind (rebuild_peaks_eq law ae2 val.deref start «end» (by simpa using hendv) s3 els1 els2 hlen heq
              (validFrom_disj val.deref.val 0 leaves.val hvf)
              (val1.last.val - val1.first.val) val1.first val1.last 0#usize collected1 list
              emptyBuf emptyBuf rfl hroom (fun _ _ => rfl)) ?_
            rintro ⟨r3, col2, list1, sc1'⟩ ⟨hlist1_len, sc2', hr3_2⟩
            cases r3 with
            | Err e =>
              simp [hr3_2, core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame, core.convert.FromSame.from, Std.bind_assoc, Std.bind_ok]
            | Ok val3 =>
              have hlen' : els1.len = els2.len := UScalar.eq_of_val_eq (by simpa [Slice.len_val, Slice.length] using hlen)
              have hlist1_bd : list1.length ≤ 130 := by
                have : list.length ≤ 65 := by simp [alloc.vec.Vec.length, hl0v]; scalar_tac
                scalar_tac
              simp [hr3_2, hlen', core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
              refine spec_self ?_
              step as ⟨collected3, list2, hcol3, hlist2⟩
              have hlist2_bd : list2.length ≤ 200 := by
                have := congrArg List.length hlist2
                simp only [List.length_append, List.length_take, List.length_drop, alloc.vec.Vec.length] at this hlist1_bd ⊢
                omega
              have hlast_la : val1.last.val + val1.listed_after.val ≤ Usize.max := by scalar_tac
              by_cases htr : trailing = 1#usize
              · simp only [htr, ↓reduceIte]
                have hhd : 1 ≤ head.val := by rw [hheadv, htr]; scalar_tac
                step as ⟨i10, hi10⟩
                step as ⟨t, ht⟩
                step as ⟨list3, hlist3⟩
                step as ⟨i11, hi11⟩
                by_cases h11 : 1 < i11.val
                · simp [h11]
                · simp only [h11, ↓reduceIte]
                  by_cases hv3 : val3.val = s3.val.length
                  · simp only [hv3, ↓reduceIte]
                    step; step
                  · simp [hv3]
              · simp only [htr, ↓reduceIte, Std.bind_ok]
                step as ⟨i11, hi11⟩
                by_cases h11 : 1 < i11.val
                · simp [h11]
                · simp only [h11, ↓reduceIte]
                  by_cases hv3 : val3.val = s3.val.length
                  · simp only [hv3, ↓reduceIte]
                    step; step
                  · simp [hv3]
  unfold merkle.formal.environment.proof.range.range_root
  step with hrl as ⟨r, col1, hrl2⟩
  rw [hrl2]; simp only [Std.bind_ok]
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from, Std.bind_assoc, Std.bind_ok]
  | Ok val =>
    clear hrl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    obtain ⟨o, ho, _⟩ := spec_exists (fold_peaks.spec law val.to_fold val.list.deref)
    rw [ho]; simp only [Std.bind_ok]
    cases o with
    | none =>
      simp [ho, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, Std.bind_assoc, Std.bind_ok]
    | some v =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      obtain ⟨t, ht⟩ := law.commit_ok leaves inactive v
      simp [ho, ht, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]

/-- Production's public `ProofExt::verify` returns on a proof of a single keyless operation `op'`
(encoding to `b`) at a leaf count with valid peaks, and accepts only if `range_root` on `[b]` returns
`r` with `start < leaves` and `Accepts` for `b.data.deref`. -/
theorem verify_ext_one.spec (put : VecPutSlice) (ret : surface.CryptoReturns AI CHI)
    (proof : merkle.proof.Proof F D) (start : merkle.location.Location F)
    (ops : Slice (qmdb.keyless.operation.Operation F Raw))
    (op : Op) (fit : Fits op)
    (op' : qmdb.keyless.operation.Operation F Raw) (b : bytes.bytes.Bytes)
    (hop : op' = match op with
      | .Append v => .Append v
      | .Commit none f => .Commit none (f, ())
      | .Commit (some m) f => .Commit (some m) (f, ()))
    (hone : ops.val = [op']) (hb : b.data.val = encV op)
    (root : D) (room : proof.digests.deref.length < Usize.max)
    (hpeaks : range_bridge.PeaksValid AI
      (merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher AI.FamilyInst CHI)
      ⟨(), merkle.Bagging.BackwardFold⟩ proof.leaves.1) :
    merkle.proof.Proof.Insts.Commonware_storageQmdbVerifyProofExt.verify AI.FamilyInst CHI.DigestInst CHI
      (opVarEncodeInst AI.FamilyInst)
      (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter _)
      (core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT _)
      proof start ops root ⦃ acc => acc = true → ∃ r,
        merkle.formal.environment.proof.range.range_root
          (FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes AI
            (merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher AI.FamilyInst CHI))
          (merkle.formal.environment.proof.LeafBytes.Blanket bytes.bytes.Bytes.Insts.CoreConvertAsRefSliceU8)
          ({ hasher := ⟨(), merkle.Bagging.BackwardFold⟩, family := () } :
            merkle.formal.environment.proof.FamilyNodes F (merkle.hasher.Standard H))
          proof.leaves.1 proof.inactive_peaks start.1 1#u64
          (Slice.from [b] (by simp; scalar_tac)) proof.digests.deref false
          (alloc.vec.Vec.new (Std.U64 × D)) =
          ok (.Ok r, alloc.vec.Vec.new (Std.U64 × D)) ∧
        start.1.val < proof.leaves.1.val ∧
        Accepts (surface.lawful (surface.standard_returns ret) ⟨(), merkle.Bagging.BackwardFold⟩)
          proof.leaves.1 proof.inactive_peaks start.1 b.data.deref proof.digests.deref r ⦄ := by
  let hasher : merkle.hasher.Standard H := ⟨(), merkle.Bagging.BackwardFold⟩
  have law := surface.lawful (surface.standard_returns ret) hasher
  -- The elements production reads: the operation, whose bytes are `b`.
  let AR : core.convert.AsRef (merkle.proof.WriteLeaf (qmdb.keyless.operation.Operation F Raw))
    (Slice Std.U8) := { as_ref := fun _ => ok b.data.deref }
  have ar : ∀ e, ∃ s, AR.as_ref e = ok s := fun _ => ⟨_, rfl⟩
  have har : ∀ e, elemF (leafBytes_blanket ar) e = b.data.deref := fun e => by
    rw [elemF_blanket ar]
    have h1 := Classical.choose_spec (ar e)
    have h2 : AR.as_ref e = ok b.data.deref := rfl
    exact Eq.mp ok.injEq (h1.symm.trans h2)
  let LB' : merkle.proof.LeafBytes (merkle.proof.WriteLeaf (qmdb.keyless.operation.Operation F Raw)) :=
    { as_bytes := fun _ _ => ok (b.data.deref, b.data) }
  let IInst := core.iter.traits.collect.IntoIterator.Blanket
    (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
      (core.iter.traits.iterator.IteratorSliceIter (qmdb.keyless.operation.Operation F Raw))
      (P.Insts.CoreOpsFunctionFnMutTupleSharedATWriteLeaf (qmdb.keyless.operation.Operation F Raw)))
  let EInst := core.iter.adapters.map.Map.Insts.CoreIterTraitsExact_sizeExactSizeIterator
    (core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT
      (qmdb.keyless.operation.Operation F Raw))
    (P.Insts.CoreOpsFunctionFnMutTupleSharedATWriteLeaf (qmdb.keyless.operation.Operation F Raw))
  have hlen_ops : ops.val.length = 1 := by simp [hone]
  let it (i : Nat) : core.iter.adapters.map.Map (core.slice.iter.Iter (qmdb.keyless.operation.Operation F Raw))
      (qmdb.keyless.operation.Operation F Raw → RustM (merkle.proof.WriteLeaf (qmdb.keyless.operation.Operation F Raw))) :=
    ⟨{ slice := ops, i }, merkle.proof.WriteLeaf.constructor⟩
  have next_some : ∀ i, i < 1 → EInst.iteratorInst.next (it i) = ok (some op', it (i + 1)) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    have h1 := range_bridge.iter_next_some ops 0 (by omega)
    have h2 : ops.val[0]'(by omega) = op' := by simp [hone]
    rw [h2] at h1
    simp [EInst, it, core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next, h1,
      P.Insts.CoreOpsFunctionFnMutTupleSharedATWriteLeaf.call_mut, merkle.proof.WriteLeaf.constructor]
  have next_none : ∀ i, ¬ i < 1 → EInst.iteratorInst.next (it i) = ok (none, it i) := by
    intro i hi
    have h1 := range_bridge.iter_next_none ops i (by omega)
    simp [EInst, it, core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next, h1]
  have same : Same EInst.iteratorInst
      (merkle.proof.WriteLeaf.Insts.Commonware_storageMerkleProofLeafBytes (opVarEncodeInst AI.FamilyInst).WriteInst)
      LB' (fun x => ∃ i, x = it i) := by
    constructor
    · rintro _ o it' ⟨i, rfl⟩ h
      by_cases hi : i < 1
      · rw [next_some i hi] at h
        simp only [ok.injEq, Prod.mk.injEq] at h
        exact ⟨i + 1, h.2.symm⟩
      · rw [next_none i hi] at h
        simp only [ok.injEq, Prod.mk.injEq] at h
        exact ⟨i, h.2.symm⟩
    · rintro _ e it' ⟨i, rfl⟩ h scr
      by_cases hi : i < 1
      · rw [next_some i hi] at h
        simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
        rw [← h.1]
        exact writeLeaf_as_bytes put op fit op' hop b hb scr
      · rw [next_none i hi] at h
        simp at h
  have hone_max : 1 ≤ Std.Usize.max := by scalar_tac
  let els : Slice (merkle.proof.WriteLeaf (qmdb.keyless.operation.Operation F Raw)) :=
    Slice.from [op'] (by rw [List.length_singleton]; exact hone_max)
  have hels : els.val = [op'] := by simp only [els, Slice.from_val]
  have hels_len : els.length = 1 := by rw [Slice.length, hels]; rfl
  have hels_u : els.len = 1#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val, hels_len]; rfl)
  have hcount : UScalar.cast .U64 els.len = 1#u64 :=
    UScalar.eq_of_val_eq (by rw [cast_len_u64, hels_len]; rfl)
  obtain ⟨res, col, hrun, hiff⟩ := range_bridge.reconstruct_root_inner_eq_range_root law ret.toRangeBridge
    LB' IInst EInst (leafBytes_blanket ar) (fun v scr => ⟨b.data, by rw [har]⟩) (hash_root_eq ret hasher law)
    proof start (it 0) (it 0) els rfl
    (by
      rw [hels_u]
      simp only [EInst, it, core.iter.adapters.map.Map.Insts.CoreIterTraitsExact_sizeExactSizeIterator,
        core.iter.adapters.map.Map.Insts.CoreIterTraitsExact_sizeExactSizeIterator.len,
        core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT,
        core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT.len]
      simp
      apply UScalar.eq_of_val_eq
      simp [hlen_ops])
    (by rw [hels_len]; decide)
    (by rw [hels]; exact .step (next_some 0 (by decide)) (.done (next_none 1 (by decide)))) hpeaks
  obtain ⟨hrun', -⟩ := reconstruct_root_inner_congr CHI.DigestInst IInst EInst same proof hasher start
    (it 0) none (it := it 0) rfl ⟨0, rfl⟩ _ hrun
  have hverify : merkle.proof.Proof.Insts.Commonware_storageQmdbVerifyProofExt.verify AI.FamilyInst CHI.DigestInst CHI
      (opVarEncodeInst AI.FamilyInst)
      (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter _)
      (core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT _)
      proof start ops root =
      (match res with
        | .Ok r => CHI.DigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.eq
            root r
        | .Err _ => ok false) := by
    unfold merkle.proof.Proof.Insts.Commonware_storageQmdbVerifyProofExt.verify
      qmdb.hasher merkle.hasher.Standard.new qmdb.verify.leaf_ops
      merkle.proof.Proof.verify_range_inclusion_leaves
    simp only [qmdb.ROOT_BAGGING, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
      core.iter.traits.iterator.Iterator.map.default, Std.bind_ok]
    refine (congrArg (fun m => Std.bind m _) hrun').trans ?_
    simp only [Std.bind_ok, uncurry_apply_pair]
    cases res <;> rfl
  rw [hverify]
  cases res with
  | Err e => simp
  | Ok r =>
    obtain ⟨v, hv⟩ := ret.eq root r
    simp only [hv, Std.WP.spec_ok]
    intro _
    have hr := (hiff r).mp rfl
    rw [hcount] at hr
    let bslice : Slice bytes.bytes.Bytes := Slice.from [b] (by simp; scalar_tac)
    have hbslice_len : bslice.length = 1 := by simp [bslice, Slice.length, Slice.from_val]
    obtain ⟨x, hx, hxeq⟩ := spec_exists (range_root_eq law (leafBytes_blanket bytes_as_ref)
      (AE1 := merkle.formal.environment.proof.LeafBytes.Blanket AR)
      proof.leaves.1 proof.inactive_peaks start.1 els bslice proof.digests.deref
      (by rw [hels_len, hbslice_len])
      (fun i h1 h2 => by
        have hi0 : i = 0 := by rw [hels] at h1; simpa using h1
        subst hi0
        have he2 : bslice.val[0]'h2 = b := by simp [bslice, Slice.from_val]
        rw [he2, elemF_bytes]
        exact ⟨emptyBuf, by simp [merkle.formal.environment.proof.LeafBytes.Blanket.as_bytes, AR]⟩))
    rw [hr, ok.injEq] at hx
    subst hx
    refine ⟨r, hxeq, ?_⟩
    have h1len : 1#u64 = UScalar.cast UScalarTy.U64 bslice.len :=
      UScalar.eq_of_val_eq (by rw [cast_len_u64, hbslice_len]; rfl)
    have hx' := hxeq
    rw [h1len] at hx'
    have hrd := range_root_one law (leafBytes_blanket bytes_as_ref) proof.leaves.1 proof.inactive_peaks
      start.1 bslice proof.digests.deref hbslice_len room r _ hx'
    have h0 : bslice.val[0]'(by simp [bslice, Slice.from_val]) = b := by
      simp [bslice, Slice.from_val]
    simp only [h0, elemF_bytes] at hrd
    obtain ⟨y, hy, hp⟩ := spec_exists
      (root_digest_iff law proof.leaves.1 proof.inactive_peaks start.1 b.data.deref proof.digests.deref room)
    rw [hrd, ok.injEq] at hy
    subst hy
    exact (hp r).mp rfl

set_option maxHeartbeats 4000000 in
theorem value_binding_true (put : VecPutSlice) (ret : surface.CryptoReturns AI CHI)
    (input : claims.inputs.ValueBinding F D) :
    claims.value_binding AI CHI input ⦃ r => r = true ⦄ := by
  have sret := surface.standard_returns ret
  let hasher : merkle.hasher.Standard H := ⟨(), merkle.Bagging.BackwardFold⟩
  have law := surface.lawful sret hasher
  obtain ⟨root, location, ⟨oa, pa⟩, ⟨ob, pb⟩⟩ := input
  unfold claims.value_binding
  simp only [surface.location_as_u64_eq, surface.nodes_new_eq, qmdb.hasher,
    merkle.hasher.Standard.new, qmdb.ROOT_BAGGING, Std.bind_ok, lift]
  step*
  have ho : o = some peaks_a := ‹_›
  have ho1 : o1 = some peaks_b := ‹_›
  subst ho ho1
  have hva' : ValidFrom peaks_a.val 0 pa.leaves.1.val := by simpa [deref_val] using b3_post.mp ‹_›
  have hvb' : ValidFrom peaks_b.val 0 pb.leaves.1.val := by simpa [deref_val] using b4_post.mp ‹_›
  have rooma : pa.digests.deref.length < Usize.max := by
    have h := pa.digests.deref.property
    have : pa.digests.len.val ≠ Usize.max := fun e => ‹¬pa.digests.len = core.num.Usize.MAX›
      (UScalar.eq_of_val_eq (by simpa using e))
    simp [alloc.vec.Vec.len] at this
    simp [alloc.vec.Vec.deref]
    scalar_tac
  have roomb : pb.digests.deref.length < Usize.max := by
    have h := pb.digests.deref.property
    have : pb.digests.len.val ≠ Usize.max := fun e => ‹¬pb.digests.len = core.num.Usize.MAX›
      (UScalar.eq_of_val_eq (by simpa using e))
    simp [alloc.vec.Vec.len] at this
    simp [alloc.vec.Vec.deref]
    scalar_tac
  obtain ⟨ba, hba_eq, hba⟩ := spec_exists (operation_encode_variable.spec AI.FamilyInst oa (b_post.mp ‹_›))
  obtain ⟨bb, hbb_eq, hbb⟩ := spec_exists (operation_encode_variable.spec AI.FamilyInst ob (b1_post.mp ‹_›))
  replace hba_eq : (opVarEncodeInst AI.FamilyInst).encode o2 = ok ba := by
    rcases oa with v | ⟨_ | m, f⟩ <;> simpa [o2_post] using hba_eq
  replace hbb_eq : (opVarEncodeInst AI.FamilyInst).encode o3 = ok bb := by
    rcases ob with v | ⟨_ | m, f⟩ <;> simpa [o3_post] using hbb_eq
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice,
    core.slice.index.SliceIndexRangeFullSlice.index, Std.bind_ok]
  step with verify_ext_one.spec put ret pa location ops_a.slice oa (b_post.mp ‹_›) o2 ba (by rcases oa with v | ⟨_ | m, f⟩ <;> simpa using o2_post) (by exact ops_a_post) hba root rooma
    (fun _ _ _ => ⟨peaks_a, o_post, hva'⟩)
  split
  · step with verify_ext_one.spec put ret pb location ops_b.slice ob (b1_post.mp ‹_›) o3 bb (by rcases ob with v | ⟨_ | m, f⟩ <;> simpa using o3_post) (by exact ops_b_post) hbb root roomb
      (fun _ _ _ => ⟨peaks_b, o1_post, hvb'⟩)
    split
    · obtain ⟨ra, hra, ina, acca⟩ := b5_post ‹_›
      obtain ⟨rb, hrb, inb, accb⟩ := b6_post ‹_›
      step; step; step; step; step
      · simp [Slice.length, deref_val, ea_post]
      step; step
      · simp [Slice.length, deref_val, eb_post]
      step
      have hva : va = ba := by
        cases va; cases ba; congr 1; exact (alloc.vec.Vec.eq_iff _ _).mpr (by rw [va_post, hba])
      have hvb : vb = bb := by
        cases vb; cases bb; congr 1; exact (alloc.vec.Vec.eq_iff _ _).mpr (by rw [vb_post, hbb])
      have hea : ea.deref = Slice.from [ba] (by simp; scalar_tac) := by
        apply Slice.ext; simp [deref_val, Slice.from_val, ea_post, hva]
      have heb : eb.deref = Slice.from [bb] (by simp; scalar_tac) := by
        apply Slice.ext; simp [deref_val, Slice.from_val, eb_post, hvb]
      have hb5 : b7 = ba := by simpa [hea, Slice.from_val] using b7_post
      have hb6 : b8 = bb := by simpa [heb, Slice.from_val] using b8_post
      have ha_eq : ba.data.deref = a := by
        apply Slice.ext; simp [deref_val, a_post, hb5]
      have hb_eq : bb.data.deref = b9 := by
        apply Slice.ext; simp [deref_val, b9_post, hb6]
      rw [ha_eq] at acca
      rw [hb_eq] at accb
      have hlea : UScalar.cast UScalarTy.U64 ea.deref.len = 1#u64 := by
        apply UScalar.eq_of_val_eq; simp [hea, Slice.len, Slice.from_val]
      have hleb : UScalar.cast UScalarTy.U64 eb.deref.len = 1#u64 := by
        apply UScalar.eq_of_val_eq; simp [heb, Slice.len, Slice.from_val]
      simp only [hlea, hleb]
      simp only [hea, heb, lift, Std.bind_ok]
      rw [hra]
      simp only [Std.bind_ok, uncurry]
      rw [hrb]
      simp only [Std.bind_ok, uncurry]
      step*
      · -- Equal encodings of different operations: the metadata encodings conflict.
        have h : encV oa = encV ob := by
          have := congrArg Slice.val (b11_post.mp ‹_›)
          simpa [a_post, b9_post, hb5, hb6, hba, hbb] using this
        rcases encV_inj oa ob h with same | conflict
        · exact absurd (b2_post.mpr same) ‹¬b2 = true›
        · exact r_post.mpr conflict
      all_goals
        have cond : a ≠ b9 ∨ pa.leaves.1 ≠ pb.leaves.1 ∨ pa.inactive_peaks ≠ pb.inactive_peaks :=
          Or.inl (fun h => ‹¬b11 = true› (b11_post.mpr h))
        obtain ⟨c, hc, coll⟩ := o4_post cond ra rb ina acca inb accb (b10_post.mp ‹_›)
        simp_all
    · simp
  · simp

set_option maxHeartbeats 4000000 in
theorem commit_binding_true (put : VecPutSlice) (ret : surface.CryptoReturns AI CHI)
    (input : claims.inputs.CommitBinding F D) :
    claims.commit_binding AI CHI input ⦃ r => r = true ⦄ := by
  have sret := surface.standard_returns ret
  let hasher : merkle.hasher.Standard H := ⟨(), merkle.Bagging.BackwardFold⟩
  have law := surface.lawful sret hasher
  obtain ⟨root, ⟨la, oa, pa⟩, ⟨lb, ob, pb⟩⟩ := input
  unfold claims.commit_binding
  simp only [surface.location_as_u64_eq, surface.nodes_new_eq, qmdb.hasher,
    merkle.hasher.Standard.new, qmdb.ROOT_BAGGING, Std.bind_ok, lift]
  step*
  have ho : o = some peaks_a := ‹_›
  have ho1 : o1 = some peaks_b := ‹_›
  subst ho ho1
  have hva' : ValidFrom peaks_a.val 0 pa.leaves.1.val := by simpa [deref_val] using b5_post.mp ‹_›
  have hvb' : ValidFrom peaks_b.val 0 pb.leaves.1.val := by simpa [deref_val] using b6_post.mp ‹_›
  have rooma : pa.digests.deref.length < Usize.max := by
    have h := pa.digests.deref.property
    have : pa.digests.deref.len.val ≠ Usize.max := fun e =>
      ‹¬pa.digests.deref.len = core.num.Usize.MAX› (UScalar.eq_of_val_eq (by simpa using e))
    simp at this
    scalar_tac
  have roomb : pb.digests.deref.length < Usize.max := by
    have h := pb.digests.deref.property
    have : pb.digests.deref.len.val ≠ Usize.max := fun e =>
      ‹¬pb.digests.deref.len = core.num.Usize.MAX› (UScalar.eq_of_val_eq (by simpa using e))
    simp at this
    scalar_tac
  obtain ⟨ba, hba_eq, hba⟩ := spec_exists (operation_encode_variable.spec AI.FamilyInst oa (b2_post.mp ‹_›))
  obtain ⟨bb, hbb_eq, hbb⟩ := spec_exists (operation_encode_variable.spec AI.FamilyInst ob (b3_post.mp ‹_›))
  replace hba_eq : (opVarEncodeInst AI.FamilyInst).encode o2 = ok ba := by
    rcases oa with v | ⟨_ | m, f⟩ <;> simpa [o2_post] using hba_eq
  replace hbb_eq : (opVarEncodeInst AI.FamilyInst).encode o3 = ok bb := by
    rcases ob with v | ⟨_ | m, f⟩ <;> simpa [o3_post] using hbb_eq
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice,
    core.slice.index.SliceIndexRangeFullSlice.index, Std.bind_ok]
  step with verify_ext_one.spec put ret pa la ops_a.slice oa (b2_post.mp ‹_›) o2 ba (by rcases oa with v | ⟨_ | m, f⟩ <;> simpa using o2_post) (by exact ops_a_post) hba root rooma
    (fun _ _ _ => ⟨peaks_a, o_post, hva'⟩)
  split
  · step with verify_ext_one.spec put ret pb lb ops_b.slice ob (b3_post.mp ‹_›) o3 bb (by rcases ob with v | ⟨_ | m, f⟩ <;> simpa using o3_post) (by exact ops_b_post) hbb root roomb
      (fun _ _ _ => ⟨peaks_b, o1_post, hvb'⟩)
    split
    · obtain ⟨ra, hra, ina, acca⟩ := b7_post ‹_›
      obtain ⟨rb, hrb, inb, accb⟩ := b8_post ‹_›
      step; step; step; step; step
      · simp [Slice.length, deref_val, ea_post]
      step; step
      · simp [Slice.length, deref_val, eb_post]
      step
      have hva : va = ba := by
        cases va; cases ba; congr 1; exact (alloc.vec.Vec.eq_iff _ _).mpr (by rw [va_post, hba])
      have hvb : vb = bb := by
        cases vb; cases bb; congr 1; exact (alloc.vec.Vec.eq_iff _ _).mpr (by rw [vb_post, hbb])
      have hea : ea.deref = Slice.from [ba] (by simp; scalar_tac) := by
        apply Slice.ext; simp [deref_val, Slice.from_val, ea_post, hva]
      have heb : eb.deref = Slice.from [bb] (by simp; scalar_tac) := by
        apply Slice.ext; simp [deref_val, Slice.from_val, eb_post, hvb]
      have hb7 : b9 = ba := by simpa [hea, Slice.from_val] using b9_post
      have hb8 : b10 = bb := by simpa [heb, Slice.from_val] using b10_post
      have ha_eq : ba.data.deref = a := by
        apply Slice.ext; simp [deref_val, a_post, hb7]
      have hb_eq : bb.data.deref = b11 := by
        apply Slice.ext; simp [deref_val, b11_post, hb8]
      rw [ha_eq] at acca
      rw [hb_eq] at accb
      have hlea : UScalar.cast UScalarTy.U64 ea.deref.len = 1#u64 := by
        apply UScalar.eq_of_val_eq; simp [hea, Slice.len, Slice.from_val]
      have hleb : UScalar.cast UScalarTy.U64 eb.deref.len = 1#u64 := by
        apply UScalar.eq_of_val_eq; simp [heb, Slice.len, Slice.from_val]
      simp only [hlea, hleb]
      simp only [hea, heb, lift, Std.bind_ok]
      rw [hra]
      simp only [Std.bind_ok, uncurry]
      rw [hrb]
      simp only [Std.bind_ok, uncurry]
      step*
      -- Equal encodings of different commits: the metadata encodings conflict.
      all_goals first
        | (have h : encV oa = encV ob := by
             have := congrArg Slice.val (b13_post.mp ‹_›)
             simpa [a_post, b11_post, hb7, hb8, hba, hbb] using this
           rcases encV_inj oa ob h with same | conflict
           · exact absurd (b4_post.mpr same) ‹¬b4 = true›
           · exact r_post.mpr conflict
           done)
        | skip
      -- Otherwise the elements or the sizes differ, and both commits are last, so at one
      -- location if the sizes agree: `extract_root` finds the collision.
      all_goals
        have cond : (a ≠ b11 ∧ la.1 = lb.1) ∨ pa.leaves.1 ≠ pb.leaves.1 ∨
            pa.inactive_peaks ≠ pb.inactive_peaks := by
          first
            | exact Or.inr (Or.inr ‹¬pa.inactive_peaks = pb.inactive_peaks›)
            | exact Or.inr (Or.inl ‹¬pa.leaves.1 = pb.leaves.1›)
            | (left
               refine ⟨fun h => ‹¬b13 = true› (b13_post.mpr h), ?_⟩
               have e1 : la.1.val = i1.val := by simpa using ‹¬(la.1 != i1) = true›
               have e2 : lb.1.val = i3.val := by simpa using ‹¬(lb.1 != i3) = true›
               have e3 := congrArg UScalar.val ‹pa.leaves.1 = pb.leaves.1›
               apply UScalar.eq_of_val_eq
               omega)
        try rw [‹pa.leaves.1 = pb.leaves.1›] at cond ina acca
        try rw [‹pa.inactive_peaks = pb.inactive_peaks›] at cond acca
        obtain ⟨c, hc, coll⟩ := o4_post cond ra rb ina acca inb accb (b12_post.mp ‹_›)
        simp_all
    · simp
  · simp

end commonware_storage.qmdb.formal
