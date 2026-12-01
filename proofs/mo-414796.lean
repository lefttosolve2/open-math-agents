import OMAStatements.S_mo_414796
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_414796.main := by
  have hL : (0 : ℝ) < Real.log (2 * 23 * 9 * 109 * 1) := Real.log_pos (by norm_num)
  have e : (2 * 23 * 9 * 109 * 1 : ℝ) = 45126 := by norm_num
  rw [e] at hL ⊢
  have h1 : ((45126 : ℝ) ^ 3657) < (23 : ℝ) ^ 12500 := by
    exact_mod_cast (by decide +kernel : (45126 : ℕ) ^ 3657 < 23 ^ 12500)
  have h2 : ((23 : ℝ) ^ 50000) < (45126 : ℝ) ^ 14629 := by
    exact_mod_cast (by decide +kernel : (23 : ℕ) ^ 50000 < 45126 ^ 14629)
  have l1 := Real.log_lt_log (by positivity) h1
  have l2 := Real.log_lt_log (by positivity) h2
  rw [Real.log_pow, Real.log_pow] at l1 l2
  rw [Real.log_pow]
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [lt_div_iff₀ hL]
    push_cast at l1 ⊢
    nlinarith
  · rw [div_lt_iff₀ hL]
    push_cast at l2 ⊢
    nlinarith
