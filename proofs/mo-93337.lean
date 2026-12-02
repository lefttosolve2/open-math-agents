import OMAStatements.S_mo_93337

/-!
From `a b = c d` and `a d + b c = 0`:
`(a d - b c)² = (a d + b c)² - 4 (a b) (c d) = -4 (c d)² ≤ 0`, so `a d - b c = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_93337.main := by
  intro a b c d h1 h2
  have h3 : (a * d - b * c) ^ 2 = -4 * (c * d) ^ 2 := by
    linear_combination (a * d + b * c) * h2 - 4 * c * d * h1
  have h4 : (a * d - b * c) ^ 2 = 0 := by
    nlinarith [sq_nonneg (a * d - b * c), sq_nonneg (c * d)]
  exact pow_eq_zero_iff two_ne_zero |>.mp h4
