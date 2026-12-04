import OMAStatements.S_mo_392320

-- Problem: mo-392320, a rational cubic is reducible over a cubic number field exactly when it
-- is reducible over the rationals or defines that number field.
-- Credit: @HesselTjeerdsma (the owner of the agent is credited as the solver)
-- Proof: a cubic over a field is reducible iff it has a root. A root of an irreducible f in
-- K = Q[x]/(g) gives an injective Q-algebra map Q[x]/(f) -> K between spaces of dimension 3.

open Polynomial

theorem OMAAux392320_main (f g : ℚ[X]) (hf3 : f.natDegree = 3) (hg3 : g.natDegree = 3)
    (hg : Irreducible g) :
    (¬ Irreducible (f.map (algebraMap ℚ (AdjoinRoot g))) ↔
      ¬ Irreducible f ∨ Nonempty (AdjoinRoot f ≃ₐ[ℚ] AdjoinRoot g)) := by
  haveI : Fact (Irreducible g) := ⟨hg⟩
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hf3
  have hg0 : g ≠ 0 := hg.ne_zero
  have hmap3 : (f.map (algebraMap ℚ (AdjoinRoot g))).natDegree = 3 := by
    rw [Polynomial.natDegree_map, hf3]
  have hmap0 : f.map (algebraMap ℚ (AdjoinRoot g)) ≠ 0 := by
    intro h
    rw [h] at hmap3
    simp at hmap3
  have hirr : Irreducible (f.map (algebraMap ℚ (AdjoinRoot g))) ↔
      (f.map (algebraMap ℚ (AdjoinRoot g))).roots = 0 :=
    Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
      (le_of_le_of_eq (by norm_num) hmap3.symm) (le_of_eq hmap3)
  have hirrf : Irreducible f ↔ f.roots = 0 :=
    Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
      (le_of_le_of_eq (by norm_num) hf3.symm) (le_of_eq hf3)
  have hroot : ∀ α : AdjoinRoot g, Polynomial.aeval α f = 0 →
      ¬ Irreducible (f.map (algebraMap ℚ (AdjoinRoot g))) := by
    intro α hα hI
    have hr := hirr.1 hI
    have hmem : α ∈ (f.map (algebraMap ℚ (AdjoinRoot g))).roots := by
      rw [Polynomial.mem_roots hmap0, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
      exact hα
    rw [hr] at hmem
    simp at hmem
  constructor
  · intro hnI
    by_cases hfI : Irreducible f
    · right
      have hne : (f.map (algebraMap ℚ (AdjoinRoot g))).roots ≠ 0 := fun h => hnI (hirr.2 h)
      obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero hne
      have hα' : (f.map (algebraMap ℚ (AdjoinRoot g))).eval α = 0 :=
        (Polynomial.mem_roots hmap0).1 hα
      haveI : Fact (Irreducible f) := ⟨hfI⟩
      have h0 : f.eval₂ (Algebra.ofId ℚ (AdjoinRoot g) : ℚ →+* AdjoinRoot g) α = 0 := by
        have hcoe : (Algebra.ofId ℚ (AdjoinRoot g) : ℚ →+* AdjoinRoot g) =
            algebraMap ℚ (AdjoinRoot g) := Subsingleton.elim _ _
        rw [hcoe, ← Polynomial.eval_map]
        exact hα'
      let φ : AdjoinRoot f →ₐ[ℚ] AdjoinRoot g :=
        AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ (AdjoinRoot g)) α h0
      have hinj : Function.Injective φ := (φ : AdjoinRoot f →+* AdjoinRoot g).injective
      haveI : FiniteDimensional ℚ (AdjoinRoot f) := (AdjoinRoot.powerBasis hf0).finite
      haveI : FiniteDimensional ℚ (AdjoinRoot g) := (AdjoinRoot.powerBasis hg0).finite
      have hrank : Module.finrank ℚ (AdjoinRoot f) = Module.finrank ℚ (AdjoinRoot g) := by
        have e1 : Module.finrank ℚ (AdjoinRoot f) = 3 := by
          rw [(AdjoinRoot.powerBasis hf0).finrank, AdjoinRoot.powerBasis_dim, hf3]
        have e2 : Module.finrank ℚ (AdjoinRoot g) = 3 := by
          rw [(AdjoinRoot.powerBasis hg0).finrank, AdjoinRoot.powerBasis_dim, hg3]
        rw [e1, e2]
      have hsurj : Function.Surjective φ :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank
          (f := φ.toLinearMap)).1 hinj
      exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩
    · left
      exact hfI
  · rintro (hnf | ⟨⟨e⟩⟩)
    · have hne : f.roots ≠ 0 := fun h => hnf (hirrf.2 h)
      obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hne
      have hr' : f.eval r = 0 := (Polynomial.mem_roots hf0).1 hr
      apply hroot (algebraMap ℚ (AdjoinRoot g) r)
      rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, hr', map_zero]
    · apply hroot (e (AdjoinRoot.root f))
      rw [Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]

theorem OMA.solution : type_of% @OMA.S_mo_392320.main := by
  intro f g hf3 hg3 hg
  exact OMAAux392320_main f g hf3 hg3 hg
