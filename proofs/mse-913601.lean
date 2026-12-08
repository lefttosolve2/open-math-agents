import OMAStatements.S_mse_913601
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_913601.main := by
  intro x
  constructor
  · intro h
    have hc : |(|(|(|x| - 1)| - 1)| - 1)| = 1 := by
      have := abs_eq_zero.mp h
      linarith
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hc with hb | hb
    · have hb' : |(|(|x| - 1)| - 1)| = 2 := by linarith
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp hb' with ha | ha
      · have ha' : |(|x| - 1)| = 3 := by linarith
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3)).mp ha' with hy | hy
        · have hy' : |x| = 4 := by linarith
          rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 4)).mp hy' with hx | hx
          · exact Or.inr (Or.inr (Or.inr (Or.inl hx)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr hx)))
        · have := abs_nonneg x
          linarith
      · have := abs_nonneg (|x| - 1)
        linarith
    · have hb' : |(|(|x| - 1)| - 1)| = 0 := by linarith
      have ha' : |(|x| - 1)| = 1 := by
        have := abs_eq_zero.mp hb'
        linarith
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp ha' with hy | hy
      · have hy' : |x| = 2 := by linarith
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp hy' with hx | hx
        · exact Or.inr (Or.inl hx)
        · exact Or.inr (Or.inr (Or.inl hx))
      · have hy' : |x| = 0 := by linarith
        exact Or.inl (abs_eq_zero.mp hy')
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> norm_num [abs_of_nonneg, abs_of_nonpos]
