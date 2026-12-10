import OMAReductions.R_oeis_a144135_R1

-- Step oeis-a144135.R1.H2: hypothesis H2 of reduction oeis-a144135.R1
-- Credit: @moopmopper
-- H2 := X * mk a * (X^2 - 16X + 1)^2 = X in ℚ⟦X⟧, where a n = C_n^(2)(8).
-- It suffices that mk a * (X^2 - 16X + 1)^2 = 1, and (X^2 - 16X + 1)^2 = 1 - 32X + 258X^2 - 32X^3 + X^4.
-- Coefficients 0..3 are checked from a(0..3) = 1, 32, 766, 16288; coefficient k ≥ 4 vanishes by the
-- recurrence a k = 32 a(k-1) - 258 a(k-2) + 32 a(k-3) - a(k-4). That recurrence comes from the
-- three-term relation of the definition, R(n): (n+2) a(n+2) = 16 (n+3) a(n+1) - (n+4) a n, because
-- R(m+2) - 16 R(m+1) + R(m) is exactly (m+4) (a(m+4) - 32 a(m+3) + 258 a(m+2) - 32 a(m+1) + a m) = 0.

namespace OMA.P_oeis_a144135_R1_H2

open OMA.S_oeis_a144135

theorem a_rec (n : ℕ) :
    ((n : ℚ) + 2) * a (n + 2) = 16 * ((n : ℚ) + 3) * a (n + 1) - ((n : ℚ) + 4) * a n := by
  have h : (n : ℚ) + 2 ≠ 0 := by positivity
  have e : a (n + 2) = (2 * 8 * ((n : ℚ) + 1 + 2) * a (n + 1) - ((n : ℚ) + 2 * 2) * a n) /
      ((n : ℚ) + 2) := by
    rfl
  rw [eq_div_iff h] at e
  linear_combination e

theorem recur (m : ℕ) :
    a (m + 4) = 32 * a (m + 3) - 258 * a (m + 2) + 32 * a (m + 1) - a m := by
  have h2 : ((m : ℚ) + 2) * a (m + 2) =
      16 * ((m : ℚ) + 3) * a (m + 1) - ((m : ℚ) + 4) * a m := a_rec m
  have h3 : ((m : ℚ) + 3) * a (m + 3) =
      16 * ((m : ℚ) + 4) * a (m + 2) - ((m : ℚ) + 5) * a (m + 1) := by
    have h := a_rec (m + 1)
    rw [show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega] at h
    push_cast at h
    linear_combination h
  have h4 : ((m : ℚ) + 4) * a (m + 4) =
      16 * ((m : ℚ) + 5) * a (m + 3) - ((m : ℚ) + 6) * a (m + 2) := by
    have h := a_rec (m + 2)
    rw [show m + 2 + 2 = m + 4 by omega, show m + 2 + 1 = m + 3 by omega] at h
    push_cast at h
    linear_combination h
  have hne : (m : ℚ) + 4 ≠ 0 := by positivity
  have key : ((m : ℚ) + 4) *
      (a (m + 4) - (32 * a (m + 3) - 258 * a (m + 2) + 32 * a (m + 1) - a m)) = 0 := by
    linear_combination h4 - 16 * h3 + h2
  have hz := (mul_eq_zero.mp key).resolve_left hne
  linear_combination hz

theorem recur_sub (n : ℕ) (hn : 4 ≤ n) :
    a n = 32 * a (n - 1) - 258 * a (n - 2) + 32 * a (n - 3) - a (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
    show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
  exact recur m

theorem a_zero : a 0 = 1 := by
  rfl

theorem a_one : a 1 = 32 := by
  have e : a 1 = 2 * 2 * 8 := by
    rfl
  rw [e]
  norm_num

theorem a_two : a 2 = 766 := by
  have h := a_rec 0
  have h0 := a_zero
  have h1 := a_one
  norm_num at h
  linarith

theorem a_three : a 3 = 16288 := by
  have h := a_rec 1
  have h1 := a_one
  have h2 := a_two
  norm_num at h
  linarith

end OMA.P_oeis_a144135_R1_H2

open OMA.P_oeis_a144135_R1_H2 OMA.S_oeis_a144135 PowerSeries in
theorem OMA.solution : OMA.R_oeis_a144135_R1.H2 := by
  have ha0 := a_zero
  have ha1 := a_one
  have ha2 := a_two
  have ha3 := a_three
  have hD : ((X ^ 2 - 16 * X + 1) ^ 2 : PowerSeries ℚ) =
      1 - C 32 * X ^ 1 + C 258 * X ^ 2 - C 32 * X ^ 3 + C 1 * X ^ 4 := by
    simp only [map_ofNat, map_one]
    ring
  have hone : mk a * (X ^ 2 - 16 * X + 1) ^ 2 = (1 : PowerSeries ℚ) := by
    rw [hD]
    ext k
    have hc : ∀ (c : ℚ) (j : ℕ), coeff k (mk a * (C c * X ^ j)) =
        c * (if j ≤ k then a (k - j) else 0) := by
      intro c j
      rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow', coeff_mk]
    simp only [mul_sub, mul_add, mul_one, map_sub, map_add, hc, coeff_mk, coeff_one]
    rcases Nat.lt_or_ge k 4 with hk | hk
    · interval_cases k <;> norm_num [ha0, ha1, ha2, ha3]
    · have h1 : 1 ≤ k := by omega
      have h2 : 2 ≤ k := by omega
      have h3 : 3 ≤ k := by omega
      have h4 : 4 ≤ k := by omega
      have n0 : k ≠ 0 := by omega
      simp only [h1, h2, h3, h4, n0, ↓reduceIte]
      have := recur_sub k h4
      linarith
  unfold OMA.R_oeis_a144135_R1.H2
  rw [mul_assoc, hone, mul_one]
