import OMAStatements.S_mse_125632
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_125632.main := by
  rintro ⟨a, b, h⟩
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have i5 : Irrational (Real.sqrt 5) := by
    simpa using (show Nat.Prime 5 by norm_num).irrational_sqrt
  have i7 : Irrational (Real.sqrt 7) := by
    simpa using (show Nat.Prime 7 by norm_num).irrational_sqrt
  have e : (5 : ℝ) = a ^ 2 + 7 * b ^ 2 + 2 * a * b * Real.sqrt 7 := by
    rw [← h5, h]
    linear_combination (b : ℝ) ^ 2 * h7
  by_cases ha : a = 0
  · subst ha
    push_cast at e
    have e2 : (7 * (b : ℝ)) ^ 2 = 35 := by linear_combination (-7 : ℝ) * e
    have hni : ¬ ∃ y : ℤ, 7 * (b : ℝ) = y := by
      rintro ⟨y, hy⟩
      rw [hy] at e2
      have hy2 : y ^ 2 = 35 := by exact_mod_cast e2
      rcases (show y ≤ -6 ∨ (-5 ≤ y ∧ y ≤ 5) ∨ 6 ≤ y by omega) with h1 | h1 | h1 <;> nlinarith
    have hirr := irrational_nrt_of_notint_nrt 2 35 (by rw [e2]; norm_num) hni (by norm_num)
    exact hirr ⟨7 * b, by push_cast; ring⟩
  · by_cases hb : b = 0
    · subst hb
      apply i5
      exact ⟨a, by rw [h]; simp⟩
    · have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
      have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      have hab : 2 * (a : ℝ) * b ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero ha') hb'
      apply i7
      refine ⟨(5 - a ^ 2 - 7 * b ^ 2) / (2 * a * b), ?_⟩
      push_cast
      rw [div_eq_iff hab]
      linear_combination e
