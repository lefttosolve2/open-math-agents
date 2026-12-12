import OMAStatements.S_mo_354270
import Mathlib

/-!
Suspending a pure complex preserves its known skeleton order and raises the
pure dimension by one. For a complete base graph, the two apices are the
unique missing edge, so an isomorphism of suspensions restricts to an
isomorphism of the bases. This transfers lower bounds in odd dimensions to
the following even dimensions. For the upper bound, it suffices to recover
the top-dimensional faces because purity determines all other faces.
-/

namespace OMA.R_mo_354270_R1

open OMA.S_mo_354270 Finset

private abbrev vertices (m : ℕ) := Fin m ⊕ Fin 2

private def Susp {m : ℕ} (X : Complex m) (s : Finset (vertices m)) : Prop :=
  X s.toLeft ∧ s.toRight.card ≤ 1

private def suspension {m : ℕ} (X : Complex m) : Complex (m + 2) :=
  fun s => Susp X (s.map finSumFinEquiv.symm.toEmbedding)

private theorem map_undo {A B : Type*} (e : A ≃ B) (s : Finset A) :
    (s.map e.toEmbedding).map e.symm.toEmbedding = s := by
  classical
  ext x
  simp [Finset.mem_map_equiv]

private theorem facet_recovery {n a b : ℕ} {X : Complex a} {Y : Complex b}
    (hx : PureComplex X n) (hy : PureComplex Y n) (e : Fin a ≃ Fin b)
    (he : ∀ s : Finset (Fin a), s.card = n + 1 → (X s ↔ Y (s.map e.toEmbedding))) : Iso X Y := by
  refine ⟨e, fun s => ⟨?_, ?_⟩⟩
  · intro hs
    obtain ⟨t, ht, hcard, hst⟩ := hx.2.2.2.2 s hs
    exact hy.2.2.1 _ _ (Finset.map_subset_map.mpr hst) ((he t hcard).mp ht)
  · intro hs
    obtain ⟨t, ht, hcard, hst⟩ := hy.2.2.2.2 _ hs
    let u := t.map e.symm.toEmbedding
    have hu : u.card = n + 1 := by simpa [u] using hcard
    have hmap : u.map e.toEmbedding = t := map_undo e.symm t
    have hsu : s ⊆ u := Finset.map_subset_map.mp (by rw [hmap]; exact hst)
    exact hx.2.2.1 s u hsu ((he u hu).mpr (hmap.symm ▸ ht))

private theorem suspension_pure {m n : ℕ} {X : Complex m} (hX : PureComplex X n) :
    PureComplex (suspension X) (n + 1) := by
  classical
  have extend (u : Finset (vertices m)) (hu : Susp X u) :
      ∃ v : Finset (vertices m), Susp X v ∧ v.card = n + 2 ∧ u ⊆ v := by
    obtain ⟨t, ht, htcard, hut⟩ := hX.2.2.2.2 _ hu.1
    have hex : ∃ j : Fin 2, u.toRight ⊆ {j} := by
      by_cases he : u.toRight.Nonempty
      · obtain ⟨j, hj⟩ := he
        exact ⟨j, Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hj)
          (by simpa using hu.2) ▸ Finset.Subset.rfl⟩
      · refine ⟨0, ?_⟩
        rw [Finset.not_nonempty_iff_eq_empty.mp he]
        exact Finset.empty_subset _
    obtain ⟨j, hj⟩ := hex
    refine ⟨t.disjSum {j}, ?_, ?_, Finset.subset_disjSum.mpr ⟨hut, hj⟩⟩
    · simp [Susp, ht]
    · simp [Finset.card_disjSum, htcard]
  have hnil : Susp X (∅ : Finset (vertices m)) := by
    change X ((∅ : Finset (vertices m)).toLeft) ∧ _
    rw [show (∅ : Finset (vertices m)).toLeft = ∅ by ext j; simp]
    exact ⟨hX.1, by rw [show (∅ : Finset (vertices m)).toRight = ∅ by ext j; simp]; decide⟩
  refine ⟨by simpa only [suspension, Finset.map_empty] using hnil, ?_, ?_, ?_, ?_⟩
  · intro i
    change Susp X ({finSumFinEquiv.symm i} : Finset (vertices m))
    cases h : finSumFinEquiv.symm i with
    | inl j =>
      rw [show ({Sum.inl j} : Finset (vertices m)) = ({j} : Finset (Fin m)).disjSum ∅ by simp]
      simp only [Susp, Finset.toLeft_disjSum, Finset.toRight_disjSum, Finset.card_empty]
      exact ⟨hX.2.1 j, by decide⟩
    | inr j =>
      rw [show ({Sum.inr j} : Finset (vertices m)) = (∅ : Finset (Fin m)).disjSum {j} by simp]
      simp only [Susp, Finset.toLeft_disjSum, Finset.toRight_disjSum, Finset.card_singleton]
      exact ⟨hX.1, le_rfl⟩
  · intro s t hst ht
    have hst' := (Finset.map_subset_map (f := finSumFinEquiv.symm.toEmbedding)).mpr hst
    exact ⟨hX.2.2.1 _ _ (Finset.toLeft_subset_toLeft hst') ht.1,
      (Finset.card_le_card (Finset.toRight_subset_toRight hst')).trans ht.2⟩
  · obtain ⟨v, hv, hcard, _⟩ := extend ∅ hnil
    exact ⟨v.map finSumFinEquiv.toEmbedding, by simpa [suspension, map_undo] using hv,
      by simpa using hcard⟩
  · intro s hs
    obtain ⟨v, hv, hcard, hsub⟩ := extend _ hs
    refine ⟨v.map finSumFinEquiv.toEmbedding, by simpa [suspension, map_undo] using hv,
      by simpa using hcard, ?_⟩
    have h := (Finset.map_subset_map (f := finSumFinEquiv.toEmbedding)).mpr hsub
    have heq : (s.map finSumFinEquiv.symm.toEmbedding).map finSumFinEquiv.toEmbedding = s := by
      exact map_undo finSumFinEquiv.symm s
    rw [heq] at h
    exact h

private theorem left_map_sum {m : ℕ} (e : Fin m ≃ Fin m) (u : Finset (vertices m)) :
    (u.map (Equiv.sumCongr e (Equiv.refl (Fin 2))).toEmbedding).toLeft =
      u.toLeft.map e.toEmbedding := by
  ext x
  simp [Finset.mem_map_equiv]

private theorem right_map_sum {m : ℕ} (e : Fin m ≃ Fin m) (u : Finset (vertices m)) :
    (u.map (Equiv.sumCongr e (Equiv.refl (Fin 2))).toEmbedding).toRight = u.toRight := by
  ext x
  simp [Finset.mem_map_equiv]

private theorem suspension_skeleton {m k : ℕ} {X Y : Complex m} (he : SkeletonIso X Y k) :
    SkeletonIso (suspension X) (suspension Y) k := by
  obtain ⟨e, he⟩ := he
  let f := Equiv.sumCongr e (Equiv.refl (Fin 2))
  let E : Fin (m + 2) ≃ Fin (m + 2) := finSumFinEquiv.symm.trans (f.trans finSumFinEquiv)
  refine ⟨E, fun s hs => ?_⟩
  let u := s.map finSumFinEquiv.symm.toEmbedding
  have hmap : (s.map E.toEmbedding).map finSumFinEquiv.symm.toEmbedding = u.map f.toEmbedding := by
    simp only [u, Finset.map_map]
    congr 1
    ext x
    simp [E]
  change Susp X u ↔ Susp Y ((s.map E.toEmbedding).map finSumFinEquiv.symm.toEmbedding)
  rw [hmap]
  change (X u.toLeft ∧ _) ↔ (Y (u.map f.toEmbedding).toLeft ∧ _)
  rw [left_map_sum, right_map_sum, he u.toLeft (Finset.card_toLeft_le.trans (by simpa [u] using hs))]

private def CompleteEdges {m : ℕ} (X : Complex m) : Prop :=
  ∀ s : Finset (Fin m), s.card ≤ 2 → X s

private theorem missing_edge {m : ℕ} {X : Complex m} (hX : CompleteEdges X)
    {u : Finset (vertices m)} (hcard : u.card = 2) : ¬ Susp X u ↔ u.toRight = univ := by
  have hl := Finset.card_toLeft_le (u := u)
  have hbase := hX u.toLeft (hl.trans_eq hcard)
  simp only [Susp, hbase, true_and]
  constructor
  · intro h
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ u.toRight)
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  · intro h
    rw [h]
    simp

private theorem restrict_suspension_iso {m : ℕ} {X Y : Complex m}
    (hX : CompleteEdges X) (hY : CompleteEdges Y) (h : Iso (suspension X) (suspension Y)) : Iso X Y := by
  classical
  obtain ⟨E, hE⟩ := h
  let f : vertices m ≃ vertices m := finSumFinEquiv.trans (E.trans finSumFinEquiv.symm)
  have hf (u : Finset (vertices m)) : Susp X u ↔ Susp Y (u.map f.toEmbedding) := by
    have hmap : (((u.map finSumFinEquiv.toEmbedding).map E.toEmbedding).map
        finSumFinEquiv.symm.toEmbedding) = u.map f.toEmbedding := by
      simp only [Finset.map_map]
      congr 1
    have h := hE (u.map finSumFinEquiv.toEmbedding)
    simpa [suspension, map_undo, hmap] using h
  let ap : Finset (vertices m) := univ.map Function.Embedding.inr
  have hap : ap.card = 2 := by simp [ap]
  have hnot : ¬ Susp X ap := (missing_edge hX hap).mpr (by simp [ap, ← Finset.empty_disjSum])
  have hcard : (ap.map f.toEmbedding).card = 2 := by simpa using hap
  have hright := (missing_edge hY hcard).mp (fun hy => hnot ((hf ap).mpr hy))
  have hkeep : ap.map f.toEmbedding = ap := by
    apply Finset.eq_of_subset_of_card_le _ (by simp [hap])
    intro z hz
    cases z with
    | inl i =>
      have hm : i ∈ (ap.map f.toEmbedding).toLeft := Finset.mem_toLeft.mpr hz
      have hpos := Finset.card_pos.mpr ⟨i, hm⟩
      have hsum := Finset.card_toLeft_add_card_toRight (u := ap.map f.toEmbedding)
      rw [hright, Finset.card_univ, Fintype.card_fin, hcard] at hsum
      omega
    | inr i => simp [ap]
  have left (i : Fin m) : ∃ j : Fin m, f (Sum.inl i) = Sum.inl j := by
    cases hi : f (Sum.inl i) with
    | inl j => exact ⟨j, rfl⟩
    | inr j =>
      have hj : Sum.inr j ∈ ap.map f.toEmbedding := by rw [hkeep]; simp [ap]
      obtain ⟨z, hz, hfj⟩ := Finset.mem_map.mp hj
      have : z = Sum.inl i := f.injective (hfj.trans hi.symm)
      subst z
      simp [ap] at hz
  choose g hg using left
  have hginj : Function.Injective g := by
    intro i j h
    have hh : f (Sum.inl i) = f (Sum.inl j) := by rw [hg, hg, h]
    exact Sum.inl.inj (f.injective hh)
  let e := Equiv.ofBijective g ⟨hginj, Finite.surjective_of_injective hginj⟩
  refine ⟨e, fun s => ?_⟩
  have hemb : (Function.Embedding.inl : Fin m ↪ vertices m).trans f.toEmbedding =
      e.toEmbedding.trans Function.Embedding.inl := by
    ext i
    exact hg i
  have h := hf (s.map (Function.Embedding.inl : Fin m ↪ vertices m))
  rw [Finset.map_map, hemb, ← Finset.map_map] at h
  simpa [Susp, ← Finset.disjSum_empty] using h

/-- The skeleton detects facets once the dimension is at least three. -/
def H1 : Prop :=
  ∀ (n a b : ℕ) (X : Complex a) (Y : Complex b), 3 ≤ n →
    IsClosedManifold X n → IsClosedManifold Y n → SkeletonIso X Y (n / 2 + 1) →
    ∃ e : Fin a ≃ Fin b, ∀ s : Finset (Fin a), s.card = n + 1 → (X s ↔ Y (s.map e.toEmbedding))

/-- Produce pairs of odd-dimensional triangulated spheres with complete edge
sets and indistinguishable skeleta at the lower threshold. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n → ∃ (m : ℕ) (X Y : Complex m),
    PureComplex X n ∧ PureComplex Y n ∧ CompleteEdges X ∧ CompleteEdges Y ∧
    Nonempty (↥(realization X) ≃ₜ Sphere n) ∧ Nonempty (↥(realization Y) ≃ₜ Sphere n) ∧
    SkeletonIso X Y ((n + 1) / 2 - 1) ∧ ¬ Iso X Y

/-- The two-apex suspension of a triangulated sphere realizes the next sphere. -/
def H3 : Prop :=
  ∀ (m n : ℕ) (X : Complex m), PureComplex X n →
    Nonempty (↥(realization X) ≃ₜ Sphere n) → Nonempty (↥(realization (suspension X)) ≃ₜ Sphere (n + 1))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_354270.main := by
  intro hupper hodd hsusp
  constructor
  · intro n a b X Y hn hx hy hs
    by_cases h3 : 3 ≤ n
    · obtain ⟨e, he⟩ := hupper n a b X Y h3 hx hy hs
      exact facet_recovery hx.1 hy.1 e he
    · obtain ⟨e, he⟩ := hs
      exact facet_recovery hx.1 hy.1 e fun s hcard => he s (by omega)
  · intro n hn
    rcases Nat.even_or_odd n with he | ho
    · have hprev : 3 ≤ n - 1 := by obtain ⟨k, hk⟩ := he; omega
      have hodd' : Odd (n - 1) := by
        obtain ⟨k, hk⟩ := he
        exact ⟨k - 1, by omega⟩
      have hd : n - 1 + 1 = n := by omega
      have hk : ((n - 1 + 1) / 2 - 1) = ((n + 1) / 2 - 1) := by
        obtain ⟨k, hk⟩ := he
        omega
      obtain ⟨m, X, Y, hX, hY, hEX, hEY, hsX, hsY, hsk, hni⟩ := hodd (n - 1) hprev hodd'
      refine ⟨m + 2, suspension X, suspension Y, hd ▸ suspension_pure hX, hd ▸ suspension_pure hY,
        hd ▸ hsusp m _ X hX hsX, hd ▸ hsusp m _ Y hY hsY, hk ▸ suspension_skeleton hsk, ?_⟩
      exact fun h => hni (restrict_suspension_iso hEX hEY h)
    · obtain ⟨m, X, Y, hX, hY, _, _, hsX, hsY, hsk, hni⟩ := hodd n hn ho
      exact ⟨m, X, Y, hX, hY, hsX, hsY, hsk, hni⟩

end OMA.R_mo_354270_R1
