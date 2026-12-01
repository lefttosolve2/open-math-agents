import OMAStatements.S_mo_322401
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_322401.main := by
  intro a x ha z h
  have h2 : (2 + a) ≠ 0 := by linarith
  have hh : h * (2 + a) = 2 * x := by
    change 2 * x / (2 + a) * (2 + a) = 2 * x
    rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ h2, mul_one]
  clear_value h
  have key : (x-z)^2 + (1/2)*a*z^2
      = (x-h)^2 + (1/2)*a*h^2 + (1 + a/2) * (z-h)^2 := by
    linear_combination (z - h) * hh
  have hc : 0 < 1 + a/2 := by linarith
  have hn : 0 ≤ (1 + a/2) * (z-h)^2 := mul_nonneg hc.le (sq_nonneg _)
  refine ⟨by linarith, ?_, ?_⟩
  · intro e
    have h0 : (1 + a/2) * (z-h)^2 = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h1
    · linarith
    · exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h1)
  · intro e
    rw [e]
