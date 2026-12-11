import OMAStatements.S_mo_394018
import Mathlib

/-!
Take half of epsilon for both the differentiability estimate and the continuity of k at x0, and
delta the minimum of the two radii. For a nonnegative bump h of mass I, the L1 norm of h is I, the
remainder is at most (eps/2) I, and the integral of (k - k x0) h is at most (eps/2) I by continuity.
Dividing by I gives the bound eps.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_394018.main := by
  intro J y k x₀ hk hJ ε hε
  obtain ⟨δ₁, hδ₁, H1⟩ := hJ (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, H2⟩ := Metric.continuousAt_iff.mp hk (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h hi hki hpos hsupp hI hIδ => ?_⟩
  have habs : (∫ x, |h x|) = ∫ x, h x :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => abs_of_nonneg (hpos x))
  have hA : |J (y + h) - J y - ∫ x, k x * h x| ≤ ε / 2 * ∫ x, h x := by
    have := H1 h hi (by rw [habs]; exact lt_of_lt_of_le hIδ (min_le_left _ _))
    rwa [habs] at this
  have hB : |(∫ x, k x * h x) - k x₀ * ∫ x, h x| ≤ ε / 2 * ∫ x, h x := by
    have e : ∫ x, (k x - k x₀) * h x = (∫ x, k x * h x) - k x₀ * ∫ x, h x := by
      simp_rw [sub_mul]
      rw [integral_sub hki (hi.const_mul _), integral_const_mul]
    rw [← e]
    have hb : ∀ x, ‖(k x - k x₀) * h x‖ ≤ ε / 2 * h x := by
      intro x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpos x)]
      by_cases hx : |x - x₀| < δ₂
      · have := H2 (x := x) (by rw [Real.dist_eq]; exact hx)
        rw [Real.dist_eq] at this
        exact mul_le_mul_of_nonneg_right this.le (hpos x)
      · rw [hsupp x (le_trans (min_le_right _ _) (not_lt.mp hx)), mul_zero, mul_zero]
    have := norm_integral_le_of_norm_le (hi.const_mul (ε / 2)) (Filter.Eventually.of_forall hb)
    rwa [integral_const_mul, Real.norm_eq_abs] at this
  have key : (J (y + h) - J y) / (∫ x, h x) - k x₀ =
      ((J (y + h) - J y - ∫ x, k x * h x) + ((∫ x, k x * h x) - k x₀ * ∫ x, h x)) / ∫ x, h x := by
    rw [eq_div_iff hI.ne', sub_mul, div_mul_cancel₀ _ hI.ne']
    ring
  rw [key, abs_div, abs_of_pos hI, div_le_iff₀ hI]
  calc |(J (y + h) - J y - ∫ x, k x * h x) + ((∫ x, k x * h x) - k x₀ * ∫ x, h x)|
      ≤ |J (y + h) - J y - ∫ x, k x * h x| + |(∫ x, k x * h x) - k x₀ * ∫ x, h x| :=
        abs_add_le _ _
    _ ≤ ε / 2 * (∫ x, h x) + ε / 2 * ∫ x, h x := add_le_add hA hB
    _ = ε * ∫ x, h x := by ring
