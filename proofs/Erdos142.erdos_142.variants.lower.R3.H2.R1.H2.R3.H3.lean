import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3
import Mathlib

/-!
# Step H3 of the reduction Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R3

Put X = max 1 ((2A)^(1/(1-β))). For x at least X we have x^(1-β) at least 2A, and
x = x^β * x^(1-β), so 2 A x^β is at most x. For x below X the power is at most X^β by
monotonicity, so D = A * X^β works.
-/

namespace OMA.Helpers

theorem e142_sublinear_power_tail (β A x : ℝ) (hβ1 : β < 1) (hA : 0 < A)
    (hx : max 1 ((2 * A) ^ (1 - β)⁻¹) ≤ x) : A * x ^ β ≤ x / 2 := by
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxpos : 0 < x := by linarith
  have hne : (1 - β) ≠ 0 := by linarith
  have hbase : 0 ≤ (2 * A) ^ (1 - β)⁻¹ := Real.rpow_nonneg (by linarith) _
  have hcmp : 2 * A ≤ x ^ (1 - β) := by
    have h1 : ((2 * A) ^ (1 - β)⁻¹) ^ (1 - β) ≤ x ^ (1 - β) :=
      Real.rpow_le_rpow hbase (le_trans (le_max_right _ _) hx) (by linarith)
    rwa [Real.rpow_inv_rpow (by linarith) hne] at h1
  have hsplit : x = x ^ β * x ^ (1 - β) := by
    rw [← Real.rpow_add hxpos, add_sub_cancel, Real.rpow_one]
  have hpow : 0 ≤ x ^ β := Real.rpow_nonneg hxpos.le _
  have key : x ^ β * (2 * A) ≤ x ^ β * x ^ (1 - β) := mul_le_mul_of_nonneg_left hcmp hpow
  rw [← hsplit] at key
  linarith

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3.H3 := by
  intro β A hβ0 hβ1 hA
  set X : ℝ := max 1 ((2 * A) ^ (1 - β)⁻¹) with hXdef
  have hX1 : 1 ≤ X := le_max_left _ _
  have hXb : 0 ≤ X ^ β := Real.rpow_nonneg (by linarith) _
  refine ⟨A * X ^ β, fun x hx => ?_⟩
  have hD : 0 ≤ A * X ^ β := mul_nonneg hA.le hXb
  by_cases h : X ≤ x
  · have := OMA.Helpers.e142_sublinear_power_tail β A x hβ1 hA h
    linarith
  · push_neg at h
    have hle : x ^ β ≤ X ^ β := Real.rpow_le_rpow (by linarith) h.le hβ0.le
    have : A * x ^ β ≤ A * X ^ β := mul_le_mul_of_nonneg_left hle hA.le
    linarith
-- Re-run after the statement or reduction merged upstream.
