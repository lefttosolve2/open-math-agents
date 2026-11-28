import OMAStatements.S_oeis_a253895

-- Problem: A253895, Barker's closed form and g.f. for the octagon expansion (program of the entry).
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Let t(n) = -2, 0, 2, 0 for n ≡ 1, 2, 3, 0 (mod 4); then -i(-i)^n + i i^n = t(n). From the
increments, 4 b(n) = 16 n - 26 + t(n) - t(n-1) for n ≥ 10 and 4 a(n) = 8 n^2 - 18 n - 4 + t(n)
for n ≥ 9 (induction), which is the closed form. Since t(n+2) = -t(n), the quasi-polynomial
is annihilated by (x-1)^3 (x^2+1), which gives the recurrence of the g.f. denominator from
x^14 on; the first 14 coefficients are checked from the values a(0..13). -/

namespace OMA_A253895_Proof

open OMA.S_oeis_a253895 PowerSeries

/-- The periodic part. -/
def t (n : ℕ) : ℤ := if n % 4 = 1 then -2 else if n % 4 = 3 then 2 else 0

theorem t_add2 (n : ℕ) : t (n + 2) = -t n := by
  unfold t
  split_ifs <;> omega

theorem closedB (m : ℕ) : 4 * (b (m + 10) : ℤ) = 16 * ((m : ℤ) + 10) - 26 + t (m + 10) - t (m + 9) := by
  induction m with
  | zero => first | decide | norm_num [b, d, t] | rfl
  | succ m ih =>
    rw [show m + 1 + 10 = m + 11 by omega, show m + 1 + 9 = m + 10 by omega]
    have hs : b (m + 11) = b (m + 10) + d (m + 11) := by first | rfl | simp [b]
    have hd : 4 * (d (m + 11) : ℤ) = 16 + t (m + 11) - 2 * t (m + 10) + t (m + 9) := by
      unfold d t
      split_ifs <;> omega
    rw [hs]
    push_cast
    linarith

theorem closedA (m : ℕ) :
    4 * (a (m + 9) : ℤ) = 8 * ((m : ℤ) + 9) ^ 2 - 18 * ((m : ℤ) + 9) - 4 + t (m + 9) := by
  induction m with
  | zero => first | decide | norm_num [a, b, d, t] | rfl
  | succ m ih =>
    rw [show m + 1 + 9 = m + 10 by omega]
    have hs : a (m + 10) = a (m + 9) + b (m + 10) := by first | rfl | simp [a]
    have hB := closedB m
    rw [hs]
    push_cast
    linear_combination ih + hB

theorem tI (n : ℕ) : -Complex.I * (-Complex.I) ^ n + Complex.I * Complex.I ^ n = ((t n : ℤ) : ℂ) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 4).symm⟩
  have h4 : (-Complex.I) ^ 4 = 1 := by rw [neg_pow, Complex.I_pow_four]; norm_num
  have h1 : Complex.I ^ (4 * q + r) = Complex.I ^ r := by
    rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  have h2 : (-Complex.I) ^ (4 * q + r) = (-Complex.I) ^ r := by
    rw [pow_add, pow_mul, h4, one_pow, one_mul]
  have ht : t (4 * q + r) = t r := by simp only [t, Nat.mul_add_mod_self_left]
  rw [h1, h2, ht]
  interval_cases r <;> simp [t, pow_succ, Complex.ext_iff] <;> norm_num

theorem v0 : a 0 = 0 := by decide
theorem v1 : a 1 = 1 := by decide
theorem v2 : a 2 = 3 := by decide
theorem v3 : a 3 = 7 := by decide
theorem v4 : a 4 = 14 := by decide
theorem v5 : a 5 = 25 := by decide
theorem v6 : a 6 = 41 := by decide
theorem v7 : a 7 = 63 := by decide
theorem v8 : a 8 = 90 := by decide
theorem v9 : a 9 = 120 := by decide
theorem v10 : a 10 = 154 := by decide
theorem v11 : a 11 = 192 := by decide
theorem v12 : a 12 = 233 := by decide
theorem v13 : a 13 = 278 := by decide

theorem recD (m : ℕ) : (-1 : ℤ) * (a (m + 14) : ℤ) + (3 : ℤ) * (a (m + 13) : ℤ) + (-4 : ℤ) * (a (m + 12) : ℤ) + (4 : ℤ) * (a (m + 11) : ℤ) + (-3 : ℤ) * (a (m + 10) : ℤ) + (1 : ℤ) * (a (m + 9) : ℤ) = 0 := by
  have A14 := closedA (m + 5)
  have A13 := closedA (m + 4)
  have A12 := closedA (m + 3)
  have A11 := closedA (m + 2)
  have A10 := closedA (m + 1)
  have A9 := closedA m
  have e1 := t_add2 (m + 12)
  have e2 := t_add2 (m + 11)
  have e3 := t_add2 (m + 10)
  have e4 := t_add2 (m + 9)
  rw [show m + 5 + 9 = m + 14 by omega] at A14
  rw [show m + 4 + 9 = m + 13 by omega] at A13
  rw [show m + 3 + 9 = m + 12 by omega] at A12
  rw [show m + 2 + 9 = m + 11 by omega] at A11
  rw [show m + 1 + 9 = m + 10 by omega] at A10
  rw [show m + 12 + 2 = m + 14 by omega] at e1
  rw [show m + 11 + 2 = m + 13 by omega] at e2
  rw [show m + 10 + 2 = m + 12 by omega] at e3
  rw [show m + 9 + 2 = m + 11 by omega] at e4
  push_cast at A14 A13 A12 A11 A10 A9
  have h4 : 4 * ((-1 : ℤ) * (a (m + 14) : ℤ) + (3 : ℤ) * (a (m + 13) : ℤ) + (-4 : ℤ) * (a (m + 12) : ℤ) +
      (4 : ℤ) * (a (m + 11) : ℤ) + (-3 : ℤ) * (a (m + 10) : ℤ) + (1 : ℤ) * (a (m + 9) : ℤ)) = 0 := by
    linear_combination (-1 : ℤ) * A14 + 3 * A13 - 4 * A12 + 4 * A11 - 3 * A10 + A9 - e1 + 3 * e2 - 3 * e3 + e4
  linarith

theorem gf : PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) ^ 3 * (X ^ 2 + 1)) = (-X * (X ^ 12 - 2 * X ^ 10 - X ^ 8 + 2 * X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X ^ 2 + 1) : PowerSeries ℤ) := by
  have el : ∀ S : PowerSeries ℤ, S * ((X - 1) ^ 3 * (X ^ 2 + 1)) = C (-1 : ℤ) * (S * X ^ 0) + C (3 : ℤ) * (S * X ^ 1) + C (-4 : ℤ) * (S * X ^ 2) + C (4 : ℤ) * (S * X ^ 3) + C (-3 : ℤ) * (S * X ^ 4) + C (1 : ℤ) * (S * X ^ 5) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (-X * (X ^ 12 - 2 * X ^ 10 - X ^ 8 + 2 * X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X ^ 2 + 1) : PowerSeries ℤ) = (X ^ 1 : PowerSeries ℤ) * C (-1 : ℤ) + (X ^ 3 : PowerSeries ℤ) * C (-2 : ℤ) + (X ^ 4 : PowerSeries ℤ) * C (-1 : ℤ) + (X ^ 5 : PowerSeries ℤ) * C (-2 : ℤ) + (X ^ 6 : PowerSeries ℤ) * C (-2 : ℤ) + (X ^ 7 : PowerSeries ℤ) * C (-2 : ℤ) + (X ^ 9 : PowerSeries ℤ) * C (1 : ℤ) + (X ^ 11 : PowerSeries ℤ) * C (2 : ℤ) + (X ^ 13 : PowerSeries ℤ) * C (-1 : ℤ) := by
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

end OMA_A253895_Proof

open OMA.S_oeis_a253895 OMA_A253895_Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a253895.main := by
  refine ⟨fun n hn => ?_, gf⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
  have hA := closedA m
  have hT := tI (m + 9)
  rw [eq_div_iff (by norm_num : (4 : ℂ) ≠ 0)]
  have hA' : ((4 * (a (m + 9) : ℤ) : ℤ) : ℂ) =
      ((8 * ((m : ℤ) + 9) ^ 2 - 18 * ((m : ℤ) + 9) - 4 + t (m + 9) : ℤ) : ℂ) := by rw [hA]
  push_cast at hA' ⊢
  linear_combination hA' - hT
