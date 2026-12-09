import OMAStatements.S_oeis_a016729

open OMA.S_oeis_a016729 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a016729.main := by
  have h1 : PowerSeries.mk a * (X ^ 7 - X ^ 6 - X + 1) =
      PowerSeries.mk a * X ^ 7 - PowerSeries.mk a * X ^ 6 - PowerSeries.mk a * X ^ 1 + PowerSeries.mk a := by
    ring
  have h2 : (X * (-2 * X ^ 6 + X ^ 5 + X ^ 4 + X + 1) : PowerSeries ℤ) =
      -(X ^ 7 + X ^ 7) + X ^ 6 + X ^ 5 + X ^ 2 + X ^ 1 := by
    ring
  rw [h1, h2]
  ext n
  simp only [map_add, map_sub, map_neg, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | n + 8 =>
    simp only [if_pos (show 7 ≤ n + 8 by omega), if_pos (show 6 ≤ n + 8 by omega),
      if_pos (show 1 ≤ n + 8 by omega), if_neg (show ¬(n + 8 = 7) by omega),
      if_neg (show ¬(n + 8 = 6) by omega), if_neg (show ¬(n + 8 = 5) by omega),
      if_neg (show ¬(n + 8 = 2) by omega), if_neg (show ¬(n + 8 = 1) by omega),
      show n + 8 - 7 = n + 1 by omega, show n + 8 - 6 = n + 2 by omega,
      show n + 8 - 1 = n + 7 by omega]
    dsimp only [a]
    ring
