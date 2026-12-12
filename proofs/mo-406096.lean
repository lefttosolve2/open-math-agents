import OMAStatements.S_mo_406096
import Mathlib

open OMA.S_mo_406096 in
theorem OMA.solution : type_of% @OMA.S_mo_406096.main := by
  intro p hp k hk
  have hA : 1 + p⁻¹ ≤ abundance p k := by
    unfold abundance
    have hsub : Finset.range 2 ⊆ Finset.range (k + 1) := Finset.range_subset_range.mpr (by omega)
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun j => (p⁻¹) ^ j) (fun j _ _ => by positivity)
    simpa [Finset.sum_range_succ] using this
  have hbase : 1 ≤ abundance p k * (p / (p + 1)) := by
    have h1 : (1 + p⁻¹) * (p / (p + 1)) = 1 := by field_simp
    calc (1 : ℝ) = (1 + p⁻¹) * (p / (p + 1)) := h1.symm
      _ ≤ abundance p k * (p / (p + 1)) :=
        mul_le_mul_of_nonneg_right hA (by positivity)
  constructor
  · intro m n hmn
    unfold bound
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase hmn) (by positivity)
  · simp [bound]
