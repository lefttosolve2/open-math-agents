import OMAStatements.S_mo_406096
import Mathlib

open OMA.S_mo_406096 in
theorem OMA.solution : type_of% @OMA.S_mo_406096.main := by
  intro p hp k hk
  have hab : 1 + p⁻¹ ≤ abundance p k := by
    unfold abundance
    calc 1 + p⁻¹ = ∑ j ∈ Finset.range 2, (p⁻¹) ^ j := by simp [Finset.sum_range_succ]
      _ ≤ ∑ j ∈ Finset.range (k + 1), (p⁻¹) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
          (fun j _ _ => by positivity)
  have hq : 0 < p / (p + 1) := by positivity
  have hr : 1 ≤ abundance p k * (p / (p + 1)) := by
    have h1 : (1 + p⁻¹) * (p / (p + 1)) = 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hab hq.le]
  refine ⟨monotone_nat_of_le_succ fun n => ?_, by simp [bound]⟩
  simp only [bound]
  rw [pow_succ]
  have hc : 0 ≤ 2 * p / (p + 1) * (abundance p k * (p / (p + 1))) ^ n := by
    have : 0 ≤ abundance p k * (p / (p + 1)) := by linarith
    positivity
  nlinarith [mul_le_mul_of_nonneg_left hr hc]
