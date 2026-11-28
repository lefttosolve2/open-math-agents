import OMAStatements.S_oeis_a262258

-- Problem: A262258, Barker's formulas from the closed form of the entry.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! From the closed form: 4 a(2k) = 2^k (k + 2) for k ≥ 2 and 2 a(2k+1) = 2^k (k + 1) for k ≥ 1.
These give (1) and (2), and the recurrence a(n) = 4 a(n-2) - 4 a(n-4) for n ≥ 7 by a direct
computation in each parity class; the g.f. denominator is 1 - 4x^2 + 4x^4, so the coefficients
of the product vanish from x^7 on, and the first 7 are computed. -/

namespace OMA_A262258_Proof

open OMA.S_oeis_a262258 PowerSeries

theorem ev (j : ℕ) : 4 * a (2 * (j + 2)) = 2 ^ (j + 2) * ((j : ℚ) + 4) := by
  unfold a
  rw [if_neg (by omega), if_neg (by omega), show (2 * (j + 2) - 1) / 2 = j + 1 by omega,
    show 2 * (j + 2) / 2 = j + 2 by omega, show (2 * (j + 2) - 3) / 2 = j by omega]
  push_cast
  ring

theorem od (j : ℕ) : 2 * a (2 * (j + 1) + 1) = 2 ^ (j + 1) * ((j : ℚ) + 2) := by
  unfold a
  rw [if_neg (by omega), if_neg (by omega), show (2 * (j + 1) + 1 - 1) / 2 = j + 1 by omega,
    show (2 * (j + 1) + 1) / 2 = j + 1 by omega, show (2 * (j + 1) + 1 - 3) / 2 = j by omega]
  push_cast
  ring

theorem rec7 (m : ℕ) : a (m + 7) = 4 * a (m + 5) - 4 * a (m + 3) := by
  obtain ⟨j, hj | hj⟩ : ∃ j, m = 2 * j ∨ m = 2 * j + 1 := ⟨m / 2, by omega⟩
  · subst hj
    have h1 := od (j + 2)
    have h2 := od (j + 1)
    have h3 := od j
    rw [show 2 * (j + 2 + 1) + 1 = 2 * j + 7 by ring] at h1
    rw [show 2 * (j + 1 + 1) + 1 = 2 * j + 5 by ring] at h2
    rw [show 2 * (j + 1) + 1 = 2 * j + 3 by ring] at h3
    push_cast at h1 h2 h3
    have e1 : (2 : ℚ) ^ (j + 2 + 1) = 4 * 2 ^ (j + 1) := by ring
    have e2 : (2 : ℚ) ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by ring
    rw [e1] at h1
    rw [e2] at h2
    linear_combination (1 / 2 : ℚ) * h1 - 2 * h2 + 2 * h3
  · subst hj
    have h1 := ev (j + 2)
    have h2 := ev (j + 1)
    have h3 := ev j
    rw [show 2 * (j + 2 + 2) = 2 * j + 1 + 7 by ring] at h1
    rw [show 2 * (j + 1 + 2) = 2 * j + 1 + 5 by ring] at h2
    rw [show 2 * (j + 2) = 2 * j + 1 + 3 by ring] at h3
    push_cast at h1 h2 h3
    have e1 : (2 : ℚ) ^ (j + 2 + 2) = 4 * 2 ^ (j + 2) := by ring
    have e2 : (2 : ℚ) ^ (j + 1 + 2) = 2 * 2 ^ (j + 2) := by ring
    rw [e1] at h1
    rw [e2] at h2
    linear_combination (1 / 4 : ℚ) * h1 - h2 + h3

theorem recD (m : ℕ) : (1 : ℚ) * a (m + 7) + (-4 : ℚ) * a (m + 5) + (4 : ℚ) * a (m + 3) = 0 := by
  have h := rec7 m
  linarith

theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n) * ((1 - 2 * X ^ 2) ^ 2) = (X * (1 + 2 * X - 2 * X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5) : PowerSeries ℚ) := by
  have el : ∀ S : PowerSeries ℚ, S * ((1 - 2 * X ^ 2) ^ 2) = C (1 : ℚ) * (S * X ^ 0) + C (-4 : ℚ) * (S * X ^ 2) + C (4 : ℚ) * (S * X ^ 4) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (X * (1 + 2 * X - 2 * X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5) : PowerSeries ℚ) = (X ^ 1 : PowerSeries ℚ) * C (1 : ℚ) + (X ^ 2 : PowerSeries ℚ) * C (2 : ℚ) + (X ^ 3 : PowerSeries ℚ) * C (-2 : ℚ) + (X ^ 4 : PowerSeries ℚ) * C (-4 : ℚ) + (X ^ 5 : PowerSeries ℚ) * C (2 : ℚ) + (X ^ 6 : PowerSeries ℚ) * C (2 : ℚ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er]
  ext n
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 7 with h | h
  · interval_cases n <;> norm_num [a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    have hr := recD m
    simp
    linarith

end OMA_A262258_Proof

open OMA.S_oeis_a262258 OMA_A262258_Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a262258.main := by
  refine ⟨fun n hn he => ?_, fun n hn ho => ?_, fun n hn => ?_, gf⟩
  · obtain ⟨k, rfl⟩ := he
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have h := ev j
    rw [show j + 2 + (j + 2) = 2 * (j + 2) by ring]
    have hq : a (2 * (j + 2)) = 2 ^ (j + 2) * ((j : ℚ) + 4) / 4 := by linarith
    rw [hq]
    have hx : ((2 * (j + 2) : ℕ) : ℝ) / 2 - 3 = (j : ℝ) - 1 := by push_cast; ring
    rw [hx, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, Real.rpow_one]
    push_cast
    ring
  · obtain ⟨k, rfl⟩ := ho
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h := od j
    have hq : a (2 * (j + 1) + 1) = 2 ^ (j + 1) * ((j : ℚ) + 2) / 2 := by linarith
    rw [hq]
    have hx : (((2 * (j + 1) + 1 : ℕ) : ℝ) - 9) / 2 = (j : ℝ) - 3 := by push_cast; ring
    rw [hx, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    rw [show m + 7 - 2 = m + 5 by omega, show m + 7 - 4 = m + 3 by omega]
    exact rec7 m
