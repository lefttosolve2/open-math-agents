import OMAStatements.S_oeis_a261955

-- Problem: A261955, Barker's recurrence and g.f. for the triangle expansion (program of the entry).
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! By the definition, a(n) - a(n-2) is the increment `inc n` for n ≥ 6, and `inc` has period 8,
so a(n) - a(n-2) - a(n-8) + a(n-10) = inc n - inc (n-8) = 0 for n ≥ 14. The g.f. denominator is
1 - x^2 - x^8 + x^10, so the coefficients of the product vanish from x^14 on by the recurrence,
and the first 14 coefficients are checked from the values a(0..13). -/

namespace OMA_A261955_Proof

open OMA.S_oeis_a261955 PowerSeries

theorem inc_per (m : ℕ) : inc (m + 8) = inc m := by
  unfold inc
  split_ifs <;> omega

theorem rec14 (m : ℕ) : a (m + 14) = a (m + 12) + a (m + 6) - a (m + 4) := by
  have h1 : a (m + 14) = a (m + 12) + inc (m + 14) := by first | rfl | simp [a] | rw [a]
  have h2 : a (m + 6) = a (m + 4) + inc (m + 6) := by first | rfl | simp [a] | rw [a]
  have h3 : inc (m + 14) = inc (m + 6) := inc_per (m + 6)
  rw [h1, h2, h3]
  ring

theorem v0 : a 0 = 1 := by decide
theorem v1 : a 1 = 3 := by decide
theorem v2 : a 2 = 6 := by decide
theorem v3 : a 3 = 15 := by decide
theorem v4 : a 4 = 12 := by decide
theorem v5 : a 5 = 24 := by decide
theorem v6 : a 6 = 15 := by decide
theorem v7 : a 7 = 33 := by decide
theorem v8 : a 8 = 21 := by decide
theorem v9 : a 9 = 45 := by decide
theorem v10 : a 10 = 39 := by decide
theorem v11 : a 11 = 72 := by decide
theorem v12 : a 12 = 36 := by decide
theorem v13 : a 13 = 78 := by decide

theorem recD (m : ℕ) : (1 : ℤ) * a (m + 14) + (-1 : ℤ) * a (m + 12) + (-1 : ℤ) * a (m + 6) + (1 : ℤ) * a (m + 4) = 0 := by
  have h := rec14 m
  linarith

theorem gf : PowerSeries.mk a * ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1)) = -(3 * X ^ 13 + 9 * X ^ 12 - 15 * X ^ 11 - 13 * X ^ 10 - 9 * X ^ 9 - 5 * X ^ 8 - 9 * X ^ 7 - 3 * X ^ 6 - 9 * X ^ 5 - 6 * X ^ 4 - 12 * X ^ 3 - 5 * X ^ 2 - 3 * X - 1) := by
  have el : ∀ S : PowerSeries ℤ, S * ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1)) = C (1 : ℤ) * (S * X ^ 0) + C (-1 : ℤ) * (S * X ^ 2) + C (-1 : ℤ) * (S * X ^ 8) + C (1 : ℤ) * (S * X ^ 10) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (-(3 * X ^ 13 + 9 * X ^ 12 - 15 * X ^ 11 - 13 * X ^ 10 - 9 * X ^ 9 - 5 * X ^ 8 - 9 * X ^ 7 - 3 * X ^ 6 - 9 * X ^ 5 - 6 * X ^ 4 - 12 * X ^ 3 - 5 * X ^ 2 - 3 * X - 1) : PowerSeries ℤ) = (X ^ 0 : PowerSeries ℤ) * C (1 : ℤ) + (X ^ 1 : PowerSeries ℤ) * C (3 : ℤ) + (X ^ 2 : PowerSeries ℤ) * C (5 : ℤ) + (X ^ 3 : PowerSeries ℤ) * C (12 : ℤ) + (X ^ 4 : PowerSeries ℤ) * C (6 : ℤ) + (X ^ 5 : PowerSeries ℤ) * C (9 : ℤ) + (X ^ 6 : PowerSeries ℤ) * C (3 : ℤ) + (X ^ 7 : PowerSeries ℤ) * C (9 : ℤ) + (X ^ 8 : PowerSeries ℤ) * C (5 : ℤ) + (X ^ 9 : PowerSeries ℤ) * C (9 : ℤ) + (X ^ 10 : PowerSeries ℤ) * C (13 : ℤ) + (X ^ 11 : PowerSeries ℤ) * C (15 : ℤ) + (X ^ 12 : PowerSeries ℤ) * C (-9 : ℤ) + (X ^ 13 : PowerSeries ℤ) * C (-3 : ℤ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er]
  ext n
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 14 with h | h
  · interval_cases n <;> simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
    have hr := recD m
    simp
    linarith

end OMA_A261955_Proof

open OMA.S_oeis_a261955 OMA_A261955_Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a261955.main := by
  refine ⟨fun n hn => ?_, gf⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
  rw [show m + 14 - 2 = m + 12 by omega, show m + 14 - 8 = m + 6 by omega,
    show m + 14 - 10 = m + 4 by omega]
  exact rec14 m
