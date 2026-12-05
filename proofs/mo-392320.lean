import OMAStatements.S_mo_392320

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_392320.main := by
  intro f g hf hg hgi
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have hg0 : g ≠ 0 := hgi.ne_zero
  refine (show _ ↔ ∃ x : AdjoinRoot g, aeval x f = 0 from ?_).trans ?_
  all_goals have : Fact (Irreducible g) := ⟨hgi⟩
  · have hmapdeg : (f.map (algebraMap ℚ (AdjoinRoot g))).natDegree = 3 := by
      rw [natDegree_map]; exact hf
    have hne : f.map (algebraMap ℚ (AdjoinRoot g)) ≠ 0 := fun h => by
      rw [h] at hmapdeg; simp at hmapdeg
    have h3 := irreducible_iff_roots_eq_zero_of_degree_le_three
      (p := f.map (algebraMap ℚ (AdjoinRoot g))) (by omega) (by omega)
    refine (not_congr h3).trans ?_
    constructor
    · intro h
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h
      refine ⟨x, ?_⟩
      rw [mem_roots'] at hx
      rw [aeval_def, eval₂_eq_eval_map]; exact hx.2
    · rintro ⟨x, hx⟩ h
      have : x ∈ (f.map (algebraMap ℚ (AdjoinRoot g))).roots := by
        rw [mem_roots hne, IsRoot, ← eval₂_eq_eval_map, ← aeval_def]; exact hx
      rw [h] at this; simp at this
  constructor
  · rintro ⟨x, hx⟩
    by_cases hfi : Irreducible f
    · right
      have : Fact (Irreducible f) := ⟨hfi⟩
      let φ : AdjoinRoot f →ₐ[ℚ] AdjoinRoot g :=
        AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ _) x (by rw [← hx, aeval_def]; rfl)
      have hinj : Function.Injective φ := φ.toRingHom.injective
      let pbf := AdjoinRoot.powerBasis hf0
      let pbg := AdjoinRoot.powerBasis hg0
      haveI := pbf.finite
      haveI := pbg.finite
      have hr : Module.finrank ℚ (AdjoinRoot f) = Module.finrank ℚ (AdjoinRoot g) := by
        rw [pbf.finrank, pbg.finrank, AdjoinRoot.powerBasis_dim, AdjoinRoot.powerBasis_dim, hf, hg]
      have hsurj : Function.Surjective φ :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr (f := φ.toLinearMap)).1 hinj
      exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩
    · left; exact hfi
  · rintro (h | he)
    · rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)] at h
      obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero h
      rw [mem_roots'] at hq
      refine ⟨algebraMap ℚ _ q, ?_⟩
      rw [aeval_algebraMap_apply, show aeval q f = 0 from hq.2, map_zero]
    · obtain ⟨e⟩ := he
      refine ⟨e (AdjoinRoot.root f), ?_⟩
      rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
