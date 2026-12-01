import OMAStatements.S_mo_293687

open MeasureTheory Set OMA.S_mo_293687
open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_293687.main := by
  intro X Y _ _ _ _ _ _ R A hRA
  refine ⟨‖A‖₊ + 1, by positivity, ?_⟩
  intro T r s _ _ _
  let E : (Fin (r + 1) → ℝ → X) →ₗ[ℝ] (Fin (r + 1) → ℝ → Y) :=
    { toFun := fun u j t => A (u j t)
      map_add' := fun u v => funext fun j => funext fun t => A.map_add (u j t) (v j t)
      map_smul' := fun c u => funext fun j => funext fun t => A.map_smul c (u j t) }
  refine ⟨E, fun _ _ _ => rfl, ?_⟩
  intro u hu
  obtain ⟨hLp, hweak⟩ := hu
  refine ⟨⟨fun j => (hLp j).continuousLinearMap_comp A, ?_⟩,
    Filter.Eventually.of_forall (fun t j => hRA (u j t)), ?_⟩
  · intro j φ hsmooth hcompact hsupport
    obtain ⟨h₀, h₁, heq⟩ := hweak j φ hsmooth hcompact hsupport
    refine ⟨?_, ?_, ?_⟩
    · simpa only [E, LinearMap.coe_mk, AddHom.coe_mk, A.map_smul] using A.integrable_comp h₀
    · simpa only [E, LinearMap.coe_mk, AddHom.coe_mk, A.map_smul] using A.integrable_comp h₁
    · have h := congrArg A heq
      rw [← A.integral_comp_comm h₀, A.map_neg, ← A.integral_comp_comm h₁] at h
      simpa only [E, LinearMap.coe_mk, AddHom.coe_mk, A.map_smul] using h
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hbound : ∀ t, ‖E u j t‖₊ ≤ (‖A‖₊ + 1) * ‖u j t‖₊ := fun t =>
      (A.le_opNNNorm (u j t)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) zero_le)
    simpa only [ENNReal.smul_def, smul_eq_mul] using
      eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
        (μ := volume.restrict (Ioo 0 T)) (Filter.Eventually.of_forall hbound) (s : ℝ≥0∞)
