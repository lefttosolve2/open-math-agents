import OMAStatements.S_mo_414796
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_414796.main := by
  have h1 : (45126:ℕ) ^ 3657 < 23 ^ 12500 := by decide +kernel
  have h2 : (23:ℕ) ^ 50000 < 45126 ^ 14629 := by decide +kernel
  have e1 : (3657:ℝ) * Real.log 45126 < 12500 * Real.log 23 := by
    have := Real.log_lt_log (by positivity)
      (show ((45126:ℕ):ℝ) ^ 3657 < ((23:ℕ):ℝ) ^ 12500 by exact_mod_cast h1)
    simpa [Real.log_pow] using this
  have e2 : (50000:ℝ) * Real.log 23 < 14629 * Real.log 45126 := by
    have := Real.log_lt_log (by positivity)
      (show ((23:ℕ):ℝ) ^ 50000 < ((45126:ℕ):ℝ) ^ 14629 by exact_mod_cast h2)
    simpa [Real.log_pow] using this
  have hL : (0:ℝ) < Real.log 45126 := Real.log_pos (by norm_num)
  have hA : Real.log ((23:ℝ) ^ 5) = 5 * Real.log 23 := by simp [Real.log_pow]
  have hB : (2 * 23 * 9 * 109 * 1 : ℝ) = 45126 := by norm_num
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [hA, hB, lt_div_iff₀ hL]; linarith
  · rw [hA, hB, div_lt_iff₀ hL]; linarith
