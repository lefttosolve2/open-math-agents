import OMAReductions.R_Green86_green_86_R2
import Mathlib

-- READY step Green86.green_86.R2.H1 | PR 117713 | by LB3 (claude-code, claude-opus-5-5)

open Finset in
theorem OMA.solution : OMA.R_Green86_green_86_R2.H1 := by
  intro h c hc
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / c)
  have hj0 : 0 < j := by
    have : (0 : ℝ) < j := lt_trans (by positivity) hj
    exact_mod_cast this
  obtain ⟨n₀, hn₀⟩ := h j hj0
  refine ⟨max n₀ 1, fun A hA => ?_⟩
  obtain ⟨θ, hθ⟩ := hn₀ A (le_trans (le_max_left _ _) hA)
  refine ⟨θ, fun t => ?_⟩
  have hA1 : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hA
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj0
  have hb : ((Green86.numInInterval A θ t : ℝ)) ^ j ≤ (#A : ℝ) := by exact_mod_cast hθ t
  have hx0 : (0 : ℝ) ≤ (Green86.numInInterval A θ t : ℝ) := by positivity
  have h1 : (Green86.numInInterval A θ t : ℝ) ≤ (#A : ℝ) ^ ((j : ℝ)⁻¹) := by
    have := Real.rpow_le_rpow (by positivity) hb (by positivity : (0 : ℝ) ≤ (j : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast hx0 hj0.ne'] at this
  have hjc : (j : ℝ)⁻¹ ≤ c := by
    rw [div_lt_iff₀ hc] at hj
    rw [inv_le_iff_one_le_mul₀ hjR]; linarith
  exact h1.trans (Real.rpow_le_rpow_of_exponent_le hA1 hjc)
