import OMAStatements.S_mse_2433369
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2433369.main := by
  intro a b c n h
  have h3 : (a + b) * ((b + c) * (c + a)) = 0 := by linear_combination (-1 / 3 : ℝ) * h
  have hodd : Odd (2 * n + 1) := odd_two_mul_add_one n
  rcases mul_eq_zero.mp h3 with h1 | h23
  · have hb : b = -a := by linarith
    subst hb
    rw [hodd.neg_pow]
    ring
  · rcases mul_eq_zero.mp h23 with h2 | h2
    · have hc : c = -b := by linarith
      subst hc
      rw [hodd.neg_pow]
      ring
    · have ha : a = -c := by linarith
      subst ha
      rw [hodd.neg_pow]
      ring
