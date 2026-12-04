import OMAStatements.S_mo_382398
import Mathlib

open scoped Interval

 theorem OMA.solution : type_of% @OMA.S_mo_382398.main := by
  intro K F x x₀ t ht hK hF hEq
  have hprod : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ K t s * F (x s) := by
    intro s hs
    exact mul_nonneg (hK s hs) (hF s hs)
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..t, K t s * F (x s) := by
    rw [intervalIntegral.integral_of_le ht]
    apply MeasureTheory.integral_nonneg_of_ae
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
    exact hprod s ⟨le_of_lt hs.1, hs.2⟩
  linarith
