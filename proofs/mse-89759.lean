import OMAStatements.S_mse_89759
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_89759.main := by
  intro x hx
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have hpos : (0 : ℝ) < 1 + x := by linarith
  have hc : Real.cos (2 * Real.arctan (Real.sqrt x)) = (1 - x) / (1 + x) := by
    have hu : 1 / (1 + x) * (1 + x) = 1 := div_mul_cancel₀ 1 hpos.ne'
    rw [Real.cos_two_mul, Real.cos_sq_arctan, hsq, eq_div_iff hpos.ne']
    linear_combination 2 * hu
  have hs : Real.sin (2 * Real.arctan (Real.sqrt x) - Real.pi / 2) = (x - 1) / (x + 1) := by
    rw [Real.sin_sub_pi_div_two, hc, show x + 1 = 1 + x by ring]
    ring
  have hr1 : -(Real.pi / 2) ≤ 2 * Real.arctan (Real.sqrt x) - Real.pi / 2 := by
    have := Real.arctan_nonneg.mpr (Real.sqrt_nonneg x)
    linarith
  have hr2 : 2 * Real.arctan (Real.sqrt x) - Real.pi / 2 ≤ Real.pi / 2 := by
    have := Real.arctan_lt_pi_div_two (Real.sqrt x)
    linarith
  rw [← hs, Real.arcsin_sin hr1 hr2]
  ring
