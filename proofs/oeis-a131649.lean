import OMAStatements.S_oeis_a131649

open PowerSeries OMA.S_oeis_a131649

theorem OMA.solution : type_of% @OMA.S_oeis_a131649.main := by
  set c := PowerSeries.mk (fun k => a (k + 3)) with hc
  have h1 : c * (X - 1) ^ 3 = c * X ^ 3 - C 3 * (c * X ^ 2) + C 3 * (c * X ^ 1) - c := by
    simp only [map_ofNat]; ring
  have h2 : (4 * (X - 1) ^ 3 + 2 * X * ((X - 2) ^ 2 * X - 4) : PowerSeries ℤ) =
      C (-4) + C 4 * X ^ 1 - C 4 * X ^ 2 - C 4 * X ^ 3 + C 2 * X ^ 4 := by
    simp only [map_neg, map_ofNat]; ring
  rw [h1, h2]
  ext n
  simp only [map_sub, map_add, coeff_mul_X_pow', coeff_C_mul, hc, coeff_mk,
    coeff_C_mul_X_pow, coeff_C]
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n <;> simp [a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    simp only [show 3 ≤ m + 5 from by omega, show 2 ≤ m + 5 from by omega,
      show 1 ≤ m + 5 from by omega, if_true, show m + 5 ≠ 0 from by omega,
      show m + 5 ≠ 1 from by omega, show m + 5 ≠ 2 from by omega, show m + 5 ≠ 3 from by omega,
      show m + 5 ≠ 4 from by omega, if_false]
    simp only [a, show m + 5 - 3 + 3 = m + 5 from by omega, show m + 5 - 2 + 3 = m + 6 from by omega,
      show m + 5 - 1 + 3 = m + 7 from by omega]
    simp only [show m + 5 ≠ 3 from by omega, show m + 5 ≠ 4 from by omega,
      show m + 6 ≠ 3 from by omega, show m + 6 ≠ 4 from by omega,
      show m + 7 ≠ 3 from by omega, show m + 7 ≠ 4 from by omega,
      show m + 5 + 3 ≠ 3 from by omega, show m + 5 + 3 ≠ 4 from by omega, if_false]
    push_cast
    ring
