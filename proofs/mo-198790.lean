import OMAStatements.S_mo_198790
import Mathlib

namespace OMA.Aux198790

open MeasureTheory ProbabilityTheory Set Filter OMA.S_mo_198790

theorem hu : uniformCoordinate = 0 := by
  unfold uniformCoordinate ProbabilityTheory.uniformOn ProbabilityTheory.cond
  have hlt : -Real.sqrt 3 < Real.sqrt 3 := by
    have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  rw [Measure.count_apply_infinite (Set.Icc_infinite hlt), ENNReal.inv_top, zero_smul]

theorem hz (n : ℕ) (hn : 1 ≤ n) : cubeLaw 1 n = 0 := by
  unfold cubeLaw
  rw [hu]
  apply Measure.measure_univ_eq_zero.mp
  rw [Measure.pi_univ]
  exact Finset.prod_eq_zero (i := ((0 : Fin 1), (⟨0, hn⟩ : Fin n))) (Finset.mem_univ _) (by simp)

end OMA.Aux198790

open MeasureTheory ProbabilityTheory Set Filter OMA.S_mo_198790 OMA.Aux198790 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_198790.main) := by
  rintro ⟨-, h⟩
  have h1 := h 1 (BoundedContinuousFunction.const _ 1)
  have hev : (fun n : ℕ => ∫ x, (BoundedContinuousFunction.const (Fin 1 → ℝ) (1 : ℝ))
      (blockSums 1 n x) ∂cubeLaw 1 n) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [hz n hn]
    simp
  have h2 := h1.congr' hev
  have h3 := tendsto_nhds_unique h2 tendsto_const_nhds
  haveI : IsProbabilityMeasure (gaussianVector 1) := by
    unfold gaussianVector
    infer_instance
  simp at h3
