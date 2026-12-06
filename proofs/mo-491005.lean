import OMAStatements.S_mo_491005
import Mathlib

open Matrix
open scoped Matrix.Norms.Operator

theorem OMA.solution : type_of% @OMA.S_mo_491005.main := by
  intro n A B a b c d h δ hh hδ X L hbound
  set s : ℝ := 1 + c * d with hsdef
  set α : ℝ := a * d / h ^ 2 with hα
  set β : ℝ := b * d / h with hβ
  have hs0 : 0 < |s| := by
    have := abs_nonneg α; have := abs_nonneg β
    have := norm_nonneg X
    nlinarith [mul_nonneg (abs_nonneg α) (sq_nonneg ‖X‖), mul_nonneg (abs_nonneg β) (norm_nonneg X)]
  have hs : s ≠ 0 := abs_pos.mp hs0
  set E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := α • X ^ 2 + β • X with hE
  set t : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := s⁻¹ • E with htdef
  have hL : L = s • (1 - t) := by
    simp only [L, htdef, hE, smul_sub, smul_smul, smul_add, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
    exact sub_sub _ _ _
  have hEn : ‖E‖ ≤ |α| * ‖X‖ ^ 2 + |β| * ‖X‖ := by
    calc ‖E‖ ≤ ‖α • X ^ 2‖ + ‖β • X‖ := norm_add_le _ _
      _ ≤ ‖α‖ * ‖X ^ 2‖ + ‖β‖ * ‖X‖ := add_le_add (norm_smul_le _ _) (norm_smul_le _ _)
      _ ≤ |α| * ‖X‖ ^ 2 + |β| * ‖X‖ := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        gcongr
        exact norm_pow_le' X (by norm_num)
  have htn : ‖t‖ ≤ |s|⁻¹ * (|s| - δ) := by
    calc ‖t‖ ≤ ‖s⁻¹‖ * ‖E‖ := norm_smul_le _ _
      _ ≤ |s|⁻¹ * (|s| - δ) := by
        rw [Real.norm_eq_abs, abs_inv]
        gcongr
        linarith
  have hkey : |s|⁻¹ * (|s| - δ) = 1 - δ / |s| := by
    field_simp
  have hδs : 0 < δ / |s| := div_pos hδ hs0
  have ht : ‖t‖ < 1 := by linarith
  have hu : IsUnit (1 - t) := (Units.oneSub t ht).isUnit
  have hdet : IsUnit (1 - t).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hsu : IsUnit s := hs.isUnit
  refine ⟨?_, ?_⟩
  · rw [hL]
    exact hu.smul (Units.mk0 s hs)
  · have : Invertible s := invertibleOfNonzero hs
    rw [hL, Matrix.inv_smul _ _ hdet, invOf_eq_inv, nonsing_inv_eq_ringInverse,
      NormedRing.inverse_one_sub t ht]
    have h2 := tsum_geometric_le_of_norm_lt_one t ht
    have h3 : ‖(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)‖ = 1 := norm_one
    rw [h3, sub_self, zero_add] at h2
    have hpos : 0 < 1 - ‖t‖ := by linarith
    calc ‖s⁻¹ • ∑' k, t ^ k‖ ≤ ‖s⁻¹‖ * ‖∑' k, t ^ k‖ := norm_smul_le _ _
      _ ≤ |s|⁻¹ * (1 - ‖t‖)⁻¹ := by
        rw [Real.norm_eq_abs, abs_inv]
        gcongr
        exact h2
      _ ≤ 1 / δ := by
        rw [← mul_inv, one_div]
        apply inv_anti₀ hδ
        have : |s| * ‖t‖ ≤ |s| - δ := by
          have := mul_le_mul_of_nonneg_left htn hs0.le
          rwa [← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul] at this
        nlinarith
