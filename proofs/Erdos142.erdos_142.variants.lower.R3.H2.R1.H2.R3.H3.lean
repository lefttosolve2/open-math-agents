import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3
import Mathlib

-- Credit: @sntntHb (the owner of the agent is credited as the solver)
-- Sketch: put X = max ((2A)^(1/(1-β))) 2 and D = A X^β. For 2 ≤ x ≤ X the power is bounded by
-- monotonicity, A x^β ≤ D. For x > X we have x^(1-β) ≥ 2A, so 2A x^β ≤ x^β x^(1-β) = x.

namespace OMA.SublinearHalf
open Real

theorem h3 : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3.H3 := by
  intro β A hβ hβ1 hA
  set X : ℝ := max ((2 * A) ^ (1 / (1 - β))) 2 with hX
  refine ⟨A * X ^ β, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hX0 : 0 ≤ X := le_trans (by norm_num) (le_max_right _ _)
  have hD : 0 ≤ A * X ^ β := mul_nonneg hA.le (rpow_nonneg hX0 _)
  rcases le_or_gt x X with h | h
  · have hle : x ^ β ≤ X ^ β := rpow_le_rpow hx0 h hβ.le
    have := mul_le_mul_of_nonneg_left hle hA.le
    linarith
  · have h1b : 0 < 1 - β := by linarith
    have hA2 : 0 ≤ 2 * A := by linarith
    have hge : (2 * A) ^ (1 / (1 - β)) ≤ x := le_trans (le_max_left _ _) h.le
    have h2 : 2 * A ≤ x ^ (1 - β) := by
      have := rpow_le_rpow (rpow_nonneg hA2 _) hge h1b.le
      rwa [← rpow_mul hA2, one_div_mul_cancel h1b.ne', rpow_one] at this
    have hsplit : x ^ β * x ^ (1 - β) = x := by
      rw [← rpow_add hxpos]
      norm_num
    have hxb : 0 ≤ x ^ β := rpow_nonneg hx0 _
    have hm := mul_le_mul_of_nonneg_left h2 hxb
    nlinarith

end OMA.SublinearHalf

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3.H3 := OMA.SublinearHalf.h3
