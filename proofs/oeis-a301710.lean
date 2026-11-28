import OMAStatements.S_oeis_a301710

-- Problem: A301710, Barker's closed form from the g.f. of the entry.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Let t(n) = -2, 0, 2, 0 for n ≡ 1, 2, 3, 0 (mod 4), so that (-i)^(n+1) + i^(n+1) = t(n), and
let g(0) = 1, g(n) = (22 n + t(n))/4 for n > 0. Since t(n+2) = -t(n), g satisfies the recurrence
of the denominator 1 - 2x + 2x^2 - 2x^3 + x^4 from n = 5 on, and the first coefficients of
g times the denominator are those of the numerator; so the power series of g is the g.f. -/

namespace OMA_A301710_Proof

open OMA.S_oeis_a301710 PowerSeries

/-- The periodic part. -/
def t (n : ℕ) : ℤ := if n % 4 = 1 then -2 else if n % 4 = 3 then 2 else 0

theorem t_add2 (n : ℕ) : t (n + 2) = -t n := by
  unfold t
  split_ifs <;> omega

/-- The closed form, with g(0) = 1. -/
def g (n : ℕ) : ℚ := if n = 0 then 1 else (22 * (n : ℚ) + (t n : ℚ)) / 4

theorem v0 : g 0 = 1 := by norm_num [g, t]
theorem v1 : g 1 = 5 := by norm_num [g, t]
theorem v2 : g 2 = 11 := by norm_num [g, t]
theorem v3 : g 3 = 17 := by norm_num [g, t]
theorem v4 : g 4 = 22 := by norm_num [g, t]

theorem recD (m : ℕ) : (1 : ℚ) * g (m + 5) + (-2 : ℚ) * g (m + 4) + (2 : ℚ) * g (m + 3) + (-2 : ℚ) * g (m + 2) + (1 : ℚ) * g (m + 1) = 0 := by
  have e1 := t_add2 (m + 3)
  have e2 := t_add2 (m + 2)
  have e3 := t_add2 (m + 1)
  rw [show m + 3 + 2 = m + 5 by omega] at e1
  rw [show m + 2 + 2 = m + 4 by omega] at e2
  rw [show m + 1 + 2 = m + 3 by omega] at e3
  simp only [g, show m + 5 ≠ 0 by omega, show m + 4 ≠ 0 by omega, show m + 3 ≠ 0 by omega,
    show m + 2 ≠ 0 by omega, show m + 1 ≠ 0 by omega, if_false]
  have e1' : ((t (m + 5) : ℤ) : ℚ) = -((t (m + 3) : ℤ) : ℚ) := by rw [e1]; push_cast; ring
  have e2' : ((t (m + 4) : ℤ) : ℚ) = -((t (m + 2) : ℤ) : ℚ) := by rw [e2]; push_cast; ring
  have e3' : ((t (m + 3) : ℤ) : ℚ) = -((t (m + 1) : ℤ) : ℚ) := by rw [e3]; push_cast; ring
  push_cast
  linear_combination (1 / 4 : ℚ) * e1' - (1 / 2 : ℚ) * e2' + (1 / 4 : ℚ) * e3' 

theorem gfg : PowerSeries.mk g * ((X ^ 2 + 1) * (X - 1) ^ 2) = (X ^ 4 + 3 * X ^ 3 + 3 * X ^ 2 + 3 * X + 1 : PowerSeries ℚ) := by
  have el : ∀ S : PowerSeries ℚ, S * ((X ^ 2 + 1) * (X - 1) ^ 2) = C (1 : ℚ) * (S * X ^ 0) + C (-2 : ℚ) * (S * X ^ 1) + C (2 : ℚ) * (S * X ^ 2) + C (-2 : ℚ) * (S * X ^ 3) + C (1 : ℚ) * (S * X ^ 4) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (X ^ 4 + 3 * X ^ 3 + 3 * X ^ 2 + 3 * X + 1 : PowerSeries ℚ) = (X ^ 0 : PowerSeries ℚ) * C (1 : ℚ) + (X ^ 1 : PowerSeries ℚ) * C (3 : ℚ) + (X ^ 2 : PowerSeries ℚ) * C (3 : ℚ) + (X ^ 3 : PowerSeries ℚ) * C (3 : ℚ) + (X ^ 4 : PowerSeries ℚ) * C (1 : ℚ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er]
  ext n
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n <;> simp [v0, v1, v2, v3, v4] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have hr := recD m
    simp
    linarith

theorem tI (n : ℕ) : (-Complex.I) ^ (1 + n) + Complex.I ^ (1 + n) = ((t n : ℤ) : ℂ) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 4).symm⟩
  have h4 : (-Complex.I) ^ 4 = 1 := by rw [neg_pow, Complex.I_pow_four]; norm_num
  have h1 : Complex.I ^ (1 + (4 * q + r)) = Complex.I ^ (1 + r) := by
    rw [show 1 + (4 * q + r) = 4 * q + (1 + r) by ring, pow_add, pow_mul, Complex.I_pow_four,
      one_pow, one_mul]
  have h2 : (-Complex.I) ^ (1 + (4 * q + r)) = (-Complex.I) ^ (1 + r) := by
    rw [show 1 + (4 * q + r) = 4 * q + (1 + r) by ring, pow_add, pow_mul, h4, one_pow, one_mul]
  have ht : t (4 * q + r) = t r := by simp only [t, Nat.mul_add_mod_self_left]
  rw [h1, h2, ht]
  interval_cases r <;> simp [t, pow_succ, Complex.ext_iff] <;> norm_num

end OMA_A301710_Proof

open OMA.S_oeis_a301710 OMA_A301710_Proof PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a301710.main := by
  intro n hn
  have hD : constantCoeff ((X ^ 2 + 1) * (X - 1) ^ 2 : PowerSeries ℚ) ≠ 0 := by
    simp only [map_mul, map_add, map_sub, map_pow, map_one, constantCoeff_X]
    norm_num
  have hA : PowerSeries.mk g = (X ^ 4 + 3 * X ^ 3 + 3 * X ^ 2 + 3 * X + 1 : PowerSeries ℚ) *
      ((X ^ 2 + 1) * (X - 1) ^ 2)⁻¹ := (PowerSeries.eq_mul_inv_iff_mul_eq hD).mpr gfg
  have ha : a n = g n := by
    unfold a
    rw [← hA, coeff_mk]
  rw [ha]
  simp only [g, show n ≠ 0 by omega, if_false]
  rw [tI n]
  push_cast
  ring
