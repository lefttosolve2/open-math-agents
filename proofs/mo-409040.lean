import OMAStatements.S_mo_409040
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_409040.main := by
  intro m r s A E hsurj hzero
  have h1 : LinearMap.range A =
      LinearMap.ker ((LinearMap.snd ℝ (Fin r → ℝ) (Fin s → ℝ)).comp E.toLinearMap) := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearMap.snd_apply, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, rfl⟩
      exact hzero x
    · intro hy
      obtain ⟨x, hx⟩ := hsurj (E y).1
      refine ⟨x, E.injective (Prod.ext hx ?_)⟩
      rw [hzero x, hy]
  refine ⟨h1, ?_⟩
  intro v
  have hv : ∀ i, v i = E.symm (Pi.single i 1, 0) := fun i => rfl
  refine ⟨?_, ?_⟩
  · have hli : LinearIndependent ℝ (fun i : Fin r => (Pi.single i (1 : ℝ) : Fin r → ℝ)) :=
      Pi.linearIndependent_single_one (Fin r) ℝ
    have h2 := hli.map' (LinearMap.inl ℝ (Fin r → ℝ) (Fin s → ℝ))
      (LinearMap.ker_eq_bot.mpr LinearMap.inl_injective)
    have h3 := h2.map' E.symm.toLinearMap (LinearEquiv.ker E.symm)
    exact h3
  · rw [h1]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply,
        LinearMap.snd_apply, LinearEquiv.coe_coe]
      rw [hv i, E.apply_symm_apply]
    · intro y hy
      simp only [LinearMap.mem_ker, LinearMap.comp_apply,
        LinearMap.snd_apply, LinearEquiv.coe_coe] at hy
      have hy1 : y = ∑ i, (E y).1 i • v i := by
        apply E.injective
        rw [map_sum]
        simp only [map_smul, hv, E.apply_symm_apply]
        refine Prod.ext ?_ ?_
        · rw [Prod.fst_sum]
          simp only [Prod.smul_fst]
          exact pi_eq_sum_univ' (E y).1
        · rw [Prod.snd_sum]
          simp only [Prod.smul_snd, smul_zero, Finset.sum_const_zero]
          exact hy
      rw [hy1]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
