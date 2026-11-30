import OMAStatements.S_mo_138682

open Set OMA.S_mo_138682

private theorem subset_hull {I : Type} [Preorder I] {X : I → Type}
    [∀ i, CompleteLattice (X i)] (f : ∀ i j, i ≤ j → sSupHom (X i) (X j))
    (A : Set (Sigma X)) : A ⊆ hull f A :=
  fun _ hx => mem_sInter.mpr fun _ hS => hS.1 hx

private theorem compatible_hull {I : Type} [Preorder I] {X : I → Type}
    [∀ i, CompleteLattice (X i)] (f : ∀ i j, i ≤ j → sSupHom (X i) (X j))
    (A : Set (Sigma X)) : Compatible f (hull f A) := by
  constructor
  · intro i u
    simp only [hull, mem_sInter, mem_ofPred_eq]
    constructor
    · intro h x hx S hS
      exact (hS.2.1 i u).mp (h S hS) x hx
    · intro h S hS
      exact (hS.2.1 i u).mpr fun x hx => h x hx S hS
  · intro i j h x
    simp only [hull, mem_sInter, mem_ofPred_eq]
    exact ⟨fun H S hS => (hS.2.2 i j h x).mp (H S hS),
      fun H S hS => (hS.2.2 i j h x).mpr (H S hS)⟩

theorem OMA.solution : type_of% @OMA.S_mo_138682.main := by
  intro I _ X _ f
  let J (S : Set (ClosedSets f)) : ClosedSets f :=
    ⟨hull f (⋃₀ (Subtype.val '' S)), compatible_hull f _⟩
  let e (i : I) (x : X i) : ClosedSets f :=
    ⟨hull f {⟨i, x⟩}, compatible_hull f _⟩
  have hull_le {A S : Set (Sigma X)} (hA : A ⊆ S) (hS : Compatible f S) :
      hull f A ⊆ S := fun _ hx => mem_sInter.mp hx S ⟨hA, hS⟩
  have gen_le (i : I) (x : X i) (S : ClosedSets f) :
      (e i x).val ⊆ S.val ↔ (⟨i, x⟩ : Sigma X) ∈ S.val := by
    exact ⟨fun h => h ((subset_hull f _) (mem_singleton _)),
      fun h => hull_le (singleton_subset_iff.mpr h) S.property⟩
  have join_le (A : Set (ClosedSets f)) (S : ClosedSets f) :
      (J A).val ⊆ S.val ↔ ∀ T ∈ A, T.val ⊆ S.val := by
    have hu : (⋃₀ (Subtype.val '' A)) ⊆ S.val ↔ ∀ T ∈ A, T.val ⊆ S.val := by
      simp only [sUnion_subset_iff, forall_mem_image]
    exact ⟨fun h => hu.mp ((subset_hull f _).trans h),
      fun h => hull_le (hu.mpr h) S.property⟩
  refine ⟨J, e, fun _ => rfl, join_le, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro i u
    apply Subtype.ext
    have h (S : ClosedSets f) :
        (e i (sSup u)).val ⊆ S.val ↔ (J (e i '' u)).val ⊆ S.val := by
      rw [gen_le, join_le, forall_mem_image]
      simpa only [gen_le] using S.property.1 i u
    exact le_antisymm ((h _).mpr Subset.rfl) ((h _).mp Subset.rfl)
  · intro i j hij x
    apply Subtype.ext
    have h (S : ClosedSets f) :
        (e j (f i j hij x)).val ⊆ S.val ↔ (e i x).val ⊆ S.val := by
      simpa only [gen_le] using S.property.2 i j hij x
    exact le_antisymm ((h _).mpr Subset.rfl) ((h _).mp Subset.rfl)
  · intro Y _ g hg
    let v (a : Sigma X) : Y := g a.1 a.2
    let G (S : ClosedSets f) : Y := sSup (v '' S.val)
    have hcut (y : Y) : Compatible f {a | v a ≤ y} := by
      constructor
      · intro i u
        change g i (sSup u) ≤ y ↔ ∀ x ∈ u, g i x ≤ y
        rw [map_sSup, sSup_le_iff, forall_mem_image]
      · intro i j hij x
        change g j (f i j hij x) ≤ y ↔ g i x ≤ y
        rw [hg]
    have hg_le (S : ClosedSets f) (y : Y) :
        G S ≤ y ↔ S.val ⊆ {a | v a ≤ y} := by
      exact sSup_le_iff.trans forall_mem_image
    refine ⟨G, ⟨?_, ?_⟩, ?_⟩
    · intro A
      have h (y : Y) : G (J A) ≤ y ↔ sSup (G '' A) ≤ y := by
        rw [hg_le, sSup_le_iff, forall_mem_image]
        simp_rw [hg_le]
        exact join_le A (⟨{a | v a ≤ y}, hcut y⟩ : ClosedSets f)
      exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)
    · intro i x
      have h (y : Y) : G (e i x) ≤ y ↔ g i x ≤ y := by
        rw [hg_le]
        exact gen_le i x (⟨{a | v a ≤ y}, hcut y⟩ : ClosedSets f)
      exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)
    · rintro H ⟨hJ, he⟩
      funext S
      let t (a : Sigma X) := e a.1 a.2
      have hgen : J (t '' S.val) = S := by
        apply Subtype.ext
        apply le_antisymm
        · apply (join_le _ _).mpr
          rintro _ ⟨a, ha, rfl⟩
          exact (gen_le a.1 a.2 S).mpr (by simpa using ha)
        · intro a ha
          have ht : t a ∈ t '' S.val := mem_image_of_mem t ha
          apply (join_le (t '' S.val) (J (t '' S.val))).mp Subset.rfl (t a) ht
          exact subset_hull f _ (by simp [Sigma.eta])
      calc
        H S = H (J (t '' S.val)) := congrArg H hgen.symm
        _ = sSup (H '' (t '' S.val)) := hJ _
        _ = G S := by
          change sSup (H '' (t '' S.val)) = sSup (v '' S.val)
          rw [image_image]
          congr 2
          exact funext fun a => he a.1 a.2
