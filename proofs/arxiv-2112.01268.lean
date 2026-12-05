import OMAStatements.S_arxiv_2112_01268

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_01268.main := by
  classical
  intro H V _ _ _ _ _ ρ ω hAlt hND hInv
  let U := ρ.invariants
  let W := ω.orthogonal U
  change (ω.restrict U).Nondegenerate ∧ (ω.restrict W).Nondegenerate ∧
    IsCompl U W ∧ (∀ g x, x ∈ W → ρ g x ∈ W) ∧
    (∀ W' : Submodule ℂ V, IsCompl U W' →
      (∀ g x, x ∈ W' → ρ g x ∈ W') → W' = W)
  have hcard : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  letI : Invertible (Fintype.card H : ℂ) := invertibleOfNonzero hcard
  have havg (x : V) : ρ.averageMap x = ⅟(Fintype.card H : ℂ) • ∑ g : H, ρ g x := by
    simp [GroupAlgebra.average, map_sum, Representation.asAlgebraHom_of, LinearMap.sum_apply]
  have havgPair (u : V) (hu : u ∈ U) (x : V) : ω u (ρ.averageMap x) = ω u x := by
    rw [havg, map_smul, map_sum]
    have heq (g : H) : ω u (ρ g x) = ω u x := by
      simpa only [hu g] using hInv g u x
    simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [smul_eq_mul, ← mul_assoc, invOf_mul_self, one_mul]
  have hUdisj : Disjoint U W := by
    rw [Submodule.disjoint_def]
    intro u hu hw
    apply hND.1 u
    intro x
    rw [← havgPair u hu x]
    exact hAlt.eq_iff.mp (hw _ (ρ.averageMap_invariant x))
  have hcompl : IsCompl U W :=
    (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hAlt.isRefl).2 hUdisj
  have hortho : ω.orthogonal W = U := ω.orthogonal_orthogonal hND hAlt.isRefl U
  refine ⟨ω.nondegenerate_restrict_of_disjoint_orthogonal hAlt.isRefl hUdisj,
    ω.nondegenerate_restrict_of_disjoint_orthogonal hAlt.isRefl (hortho ▸ hUdisj.symm),
    hcompl, ?_, ?_⟩
  · intro g x hx u hu
    simpa only [hu g, hx u hu] using hInv g u x
  · intro W' hW' hstable
    apply (le_iff_eq_of_codisjoint_of_disjoint hW'.symm.codisjoint hcompl.disjoint).1
    intro x hx u hu
    have havgmem : ρ.averageMap x ∈ W' := by
      rw [havg]
      exact W'.smul_mem _ (W'.sum_mem fun g _ => hstable g x hx)
    have hzero := Submodule.disjoint_def.mp hW'.disjoint _
      (ρ.averageMap_invariant x) havgmem
    rw [← havgPair u hu x, hzero, map_zero]
