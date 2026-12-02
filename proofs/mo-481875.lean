import OMAStatements.S_mo_481875
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_481875.main := by
  have h29 : (0 : ℝ) ≤ 29 := by norm_num
  have h2 : Real.sqrt 29 ^ 2 = 29 := Real.sq_sqrt h29
  have hs0 : 0 ≤ Real.sqrt 29 := Real.sqrt_nonneg 29
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt 29 := ⟨_, rfl⟩
  rw [← hs] at h2 hs0 ⊢
  have hw : (0 : ℝ) < (5 + s) / 2 := by positivity
  have h4 : s ^ 4 = 841 := by
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, h2]
    norm_num
  have h6 : s ^ 6 = 24389 := by
    rw [show s ^ 6 = (s ^ 2) ^ 3 by ring, h2]
    norm_num
  have e1 : Real.sqrt ((5 + s) / 2) ^ (12 : ℤ) = ((5 + s) / 2) ^ 6 := by
    rw [show (12 : ℤ) = ((12 : ℕ) : ℤ) by norm_num, zpow_natCast,
      show (12 : ℕ) = 2 * 6 by norm_num, pow_mul, Real.sq_sqrt hw.le]
  have hinv : ((5 + s) / 2)⁻¹ = (s - 5) / 2 := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination (1 / 4 : ℝ) * h2
  have e2 : Real.sqrt ((5 + s) / 2) ^ (-12 : ℤ) = ((s - 5) / 2) ^ 6 := by
    rw [zpow_neg, e1, ← inv_pow, hinv]
  rw [e1, e2]
  have hsum : ((5 + s) / 2) ^ 6 + ((s - 5) / 2) ^ 6 = 19602 := by
    linear_combination (1 / 32 : ℝ) * h6 + (375 / 32 : ℝ) * h4 + (9375 / 32 : ℝ) * h2
  rw [hsum]
  norm_num
