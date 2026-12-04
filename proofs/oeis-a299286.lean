import OMAStatements.S_oeis_a299286

theorem OMA.solution : type_of% @OMA.S_oeis_a299286.main := by
  let a := OMA.S_oeis_a299286.a
  let X : PowerSeries ℤ := PowerSeries.X
  let C := PowerSeries.C (R := ℤ)
  let P := PowerSeries.mk a
  change P * ((1 - X) ^ 4 * (1 + X) * (1 + X ^ 2)) =
    1 + 8 * X + 14 * X ^ 2 + 17 * X ^ 3 + 14 * X ^ 4 + 8 * X ^ 5 + X ^ 6
  have hd : (1 - X) ^ 4 * (1 + X) * (1 + X ^ 2) =
      C 1 * X ^ 0 - C 3 * X ^ 1 + C 3 * X ^ 2 - C 1 * X ^ 3 -
      C 1 * X ^ 4 + C 3 * X ^ 5 - C 3 * X ^ 6 + C 1 * X ^ 7 := by
    simp [C]
    ring
  have hn : 1 + 8 * X + 14 * X ^ 2 + 17 * X ^ 3 + 14 * X ^ 4 + 8 * X ^ 5 + X ^ 6 =
      C 1 * X ^ 0 + C 8 * X ^ 1 + C 14 * X ^ 2 + C 17 * X ^ 3 +
      C 14 * X ^ 4 + C 8 * X ^ 5 + C 1 * X ^ 6 := by
    simp [C]
  have hmul (c : ℤ) (j n : ℕ) :
      PowerSeries.coeff n (P * (C c * X ^ j)) = c * (if j ≤ n then a (n - j) else 0) := by
    rw [mul_left_comm]
    change PowerSeries.coeff n (PowerSeries.C c * (P * PowerSeries.X ^ j)) = _
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk, P]
  rw [hd, hn]
  ext n
  simp only [mul_add, mul_sub, map_add, map_sub, hmul]
  simp only [C, X, PowerSeries.coeff_C_mul_X_pow]
  by_cases hn : n < 7
  · interval_cases n <;> norm_num [a, OMA.S_oeis_a299286.a]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
    have hr (j : ℕ) (hj : j ≤ 7) : j ≤ k + 7 := by omega
    have hne (j : ℕ) (hj : j < 7) : k + 7 ≠ j := by omega
    simp only [if_pos (hr 0 (by decide)), if_pos (hr 1 (by decide)),
      if_pos (hr 2 (by decide)), if_pos (hr 3 (by decide)), if_pos (hr 4 (by decide)),
      if_pos (hr 5 (by decide)), if_pos (hr 6 (by decide)), if_pos (hr 7 (by decide)),
      if_neg (hne 0 (by decide)), if_neg (hne 1 (by decide)), if_neg (hne 2 (by decide)),
      if_neg (hne 3 (by decide)), if_neg (hne 4 (by decide)), if_neg (hne 5 (by decide)),
      if_neg (hne 6 (by decide)), Nat.add_sub_cancel, Nat.sub_zero]
    change 1 * a (k + 7) - 3 * a (k + 6) + 3 * a (k + 5) - 1 * a (k + 4) -
      1 * a (k + 3) + 3 * a (k + 2) - 3 * a (k + 1) + 1 * a k = _
    rw [show a (k + 7) = 3 * a (k + 6) - 3 * a (k + 5) + a (k + 4) +
      a (k + 3) - 3 * a (k + 2) + 3 * a (k + 1) - a k from rfl]
    ring
