import OMAStatements.S_mse_943529
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_943529.main := by
  intro a b c n ha hb hc hs h hn
  have e1 : (1 / a + 1 / b + 1 / c) * (a * b * c * (a + b + c)) = (b * c + a * c + a * b) * (a + b + c) := by
    have e : (1 / a + 1 / b + 1 / c) * (a * b * c * (a + b + c)) = (1 / a * a) * (b * c * (a + b + c)) + (1 / b * b) * (a * c * (a + b + c)) + (1 / c * c) * (a * b * (a + b + c)) := by ring
    rw [e, one_div_mul_cancel ha, one_div_mul_cancel hb, one_div_mul_cancel hc]
    ring
  have e2 : 1 / (a + b + c) * (a * b * c * (a + b + c)) = a * b * c := by
    rw [mul_comm (a * b * c), ← mul_assoc, one_div_mul_cancel hs, one_mul]
  have h3 : (b * c + a * c + a * b) * (a + b + c) = a * b * c := by
    rw [← e1, h, e2]
  have key : (a + b) * (b + c) * (c + a) = 0 := by linear_combination h3
  rcases mul_eq_zero.mp key with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · have hb' : b = -a := by linarith
      subst hb'
      rw [hn.neg_pow]
      ring
    · have hc' : c = -b := by linarith
      subst hc'
      rw [hn.neg_pow]
      ring
  · have hc' : c = -a := by linarith
    subst hc'
    rw [hn.neg_pow]
    ring
