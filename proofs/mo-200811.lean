import OMAStatements.S_mo_200811
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_200811.main := by
  intro Ω _ μ _ Z hZ m hm
  have h : m * μ.real {ω | m ≤ (Z ω : ℝ)} ≤ ∫ ω, (Z ω : ℝ) ∂μ :=
    MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall (fun ω => Nat.cast_nonneg (Z ω))) hZ m
  rw [le_div_iff₀ hm]
  linarith [mul_comm m (μ.real {ω | m ≤ (Z ω : ℝ)})]
