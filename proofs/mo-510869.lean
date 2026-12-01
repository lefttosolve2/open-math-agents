import OMAStatements.S_mo_510869
import Mathlib

private theorem not_sq_two : ¬ IsSquare (2 : ℚ) := by
  rintro ⟨r, hr⟩
  have h : Real.sqrt 2 = |(r : ℝ)| := by
    rw [← Real.sqrt_sq_eq_abs, sq]
    congr 1
    exact_mod_cast hr
  exact irrational_sqrt_two ⟨|r|, by rw [h]; push_cast; rfl⟩

private theorem not_sq_neg {q : ℚ} (hq : q < 0) : ¬ IsSquare q := by
  rintro ⟨r, hr⟩
  nlinarith [mul_self_nonneg r]

theorem OMA.solution : type_of% @OMA.S_mo_510869.main := by
  refine ⟨2, -2, -1, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩, not_sq_two,
    not_sq_neg (by norm_num), not_sq_neg (by norm_num)⟩
