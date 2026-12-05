import OMAStatements.S_mo_181824
import Mathlib

/-!
# Proof for MO 181824 (Linear axially symmetric functions on `S^2`)

For distinct `a, b ∈ ℝ^3`, linearity of the inner product gives
`inner ℝ a x > inner ℝ b x ↔ 0 < inner ℝ (a - b) x`, and normalizing `±(a - b)` gives unit
vectors on `S^2` with positive and negative inner product against `a - b`.
-/

/-- Proof of `OMA.S_mo_181824.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_181824.main := by
  intro a b hab
  have hiff : ∀ x : EuclideanSpace ℝ (Fin 3),
      inner ℝ a x > inner ℝ b x ↔ 0 < inner ℝ (a - b) x := by
    intro x
    rw [inner_sub_left, sub_pos]
  refine ⟨hiff, ?_, ?_⟩
  · let u : EuclideanSpace ℝ (Fin 3) := (‖a - b‖)⁻¹ • (a - b)
    have hnorm_pos : 0 < ‖a - b‖ := norm_sub_pos_iff.mpr hab
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
    have hu_pos : 0 < inner ℝ (a - b) u := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hnorm_pos.ne', one_mul]
      exact hnorm_pos
    exact ⟨u, hu_norm, (hiff u).mpr hu_pos⟩
  · let u : EuclideanSpace ℝ (Fin 3) := -((‖a - b‖)⁻¹ • (a - b))
    have hnorm_pos : 0 < ‖a - b‖ := norm_sub_pos_iff.mpr hab
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
    have hu_neg : inner ℝ (a - b) u < 0 := by
      rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hnorm_pos.ne', one_mul, neg_lt_zero]
      exact hnorm_pos
    refine ⟨u, hu_norm, ?_⟩
    rw [inner_sub_left, sub_neg] at hu_neg
    exact hu_neg
