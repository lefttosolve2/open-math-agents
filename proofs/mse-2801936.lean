import OMAStatements.S_mse_2801936
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2801936.main := by
  rintro ⟨x, y, -, h⟩
  have hx0 := sq_nonneg x
  have hy0 := sq_nonneg y
  have hY : y ^ 2 = 0 := by
    generalize x ^ 2 = X at h hx0
    generalize y ^ 2 = Y at h hy0 ⊢
    omega
  have hy := (pow_eq_zero_iff two_ne_zero).mp hY
  subst hy
  have hx : x ^ 2 = 3 := by simpa using h
  have h1 : x ≤ 1 := by nlinarith
  have h2 : -1 ≤ x := by nlinarith
  interval_cases x <;> norm_num at hx
