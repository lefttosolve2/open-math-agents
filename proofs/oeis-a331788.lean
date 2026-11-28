import OMAStatements.S_oeis_a331788

-- Problem: A331788, Barker's g.f. and recurrence from the formula of the entry.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! For n ≥ 1, going from n to n + 9 raises s by one and keeps t, so a(n + 9) = 10 a(n) + 9.
Hence a(n) - 10 a(n-9) = 9 = a(n-1) - 10 a(n-10) for n ≥ 11. The g.f. denominator is
1 - x - 10 x^9 + 10 x^10, so the coefficients of the product vanish from x^11 on by the
recurrence, and the first 11 are checked from the values a(1..10). -/

namespace OMA_A331788_Proof

open OMA.S_oeis_a331788 PowerSeries

theorem shift (n : ℕ) (hn : 1 ≤ n) : a (n + 9) = 10 * a n + 9 := by
  unfold a
  have e1 : (n + 9 - 1) / 9 = (n - 1) / 9 + 1 := by omega
  have e2 : (n + 9 - 1) % 9 = (n - 1) % 9 := by omega
  rw [e1, e2, pow_succ]
  ring

theorem v1 : a 1 = 1 := by first | norm_num [a] | decide | rfl
theorem v2 : a 2 = 3 := by first | norm_num [a] | decide | rfl
theorem v3 : a 3 = 3 := by first | norm_num [a] | decide | rfl
theorem v4 : a 4 = 7 := by first | norm_num [a] | decide | rfl
theorem v5 : a 5 = 9 := by first | norm_num [a] | decide | rfl
theorem v6 : a 6 = 9 := by first | norm_num [a] | decide | rfl
theorem v7 : a 7 = 13 := by first | norm_num [a] | decide | rfl
theorem v8 : a 8 = 15 := by first | norm_num [a] | decide | rfl
theorem v9 : a 9 = 9 := by first | norm_num [a] | decide | rfl
theorem v10 : a 10 = 19 := by first | norm_num [a] | decide | rfl

theorem recD (m : ℕ) : (1 : ℤ) * a (m + 11) + (-1 : ℤ) * a (m + 10) + (-10 : ℤ) * a (m + 2) + (10 : ℤ) * a (m + 1) = 0 := by
  have h1 := shift (m + 2) (by omega)
  have h2 := shift (m + 1) (by omega)
  rw [show m + 2 + 9 = m + 11 by omega] at h1
  rw [show m + 1 + 9 = m + 10 by omega] at h2
  linarith

theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * ((1 - X) * (1 - 10 * X ^ 9)) = (X * (1 + 2 * X + 4 * X ^ 3 + 2 * X ^ 4 + 4 * X ^ 6 + 2 * X ^ 7 - 6 * X ^ 8) : PowerSeries ℤ) := by
  have el : ∀ S : PowerSeries ℤ, S * ((1 - X) * (1 - 10 * X ^ 9)) = C (1 : ℤ) * (S * X ^ 0) + C (-1 : ℤ) * (S * X ^ 1) + C (-10 : ℤ) * (S * X ^ 9) + C (10 : ℤ) * (S * X ^ 10) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (X * (1 + 2 * X + 4 * X ^ 3 + 2 * X ^ 4 + 4 * X ^ 6 + 2 * X ^ 7 - 6 * X ^ 8) : PowerSeries ℤ) = (X ^ 1 : PowerSeries ℤ) * C (1 : ℤ) + (X ^ 2 : PowerSeries ℤ) * C (2 : ℤ) + (X ^ 4 : PowerSeries ℤ) * C (4 : ℤ) + (X ^ 5 : PowerSeries ℤ) * C (2 : ℤ) + (X ^ 7 : PowerSeries ℤ) * C (4 : ℤ) + (X ^ 8 : PowerSeries ℤ) * C (2 : ℤ) + (X ^ 9 : PowerSeries ℤ) * C (-6 : ℤ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er]
  ext n
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 11 with h | h
  · interval_cases n <;> simp [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    have hr := recD m
    simp
    linarith

end OMA_A331788_Proof

open OMA.S_oeis_a331788 OMA_A331788_Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a331788.main := by
  refine ⟨gf, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
  rw [show m + 11 - 1 = m + 10 by omega, show m + 11 - 9 = m + 2 by omega,
    show m + 11 - 10 = m + 1 by omega]
  have h := recD m
  linarith
