import OMAReductions.R_oeis_a007390_R1

-- Step oeis-a007390.R1.H1: hypothesis H1 of reduction oeis-a007390.R1
-- Credit: @moopmopper
-- H1 := (1-X)^2 (1+X)^2 (1-X-X^2) * mk a = X^4 (4 + X - 2X^2 - X^3), where a n = lucas n - b n,
-- lucas n = 2 fib(n+1) - fib n, b = 2, 1, then 3 (n even), n + 1 (n odd).
-- The denominator equals 1 - X - 3X^2 + 2X^3 + 3X^4 - X^5 - X^6 = (1 - 2X^2 + X^4)(1 - X - X^2).
-- Coefficient k ≥ 8 of the product vanishes by the linear recurrence
-- a n = a(n-1) + 3 a(n-2) - 2 a(n-3) - 3 a(n-4) + a(n-5) + a(n-6) for 7 < n (the factor 1 - X - X^2
-- kills lucas, the factor 1 - 2X^2 + X^4 kills b from index 2 on), and coefficients 0..7 are checked
-- from a(0..7) = 0, 0, 0, 0, 4, 5, 15, 21.

namespace OMA.P_oeis_a007390_R1_H1

open OMA.S_oeis_a007390

theorem lucas_rec (k : ℕ) : lucas (k + 2) = lucas (k + 1) + lucas k := by
  have h1 : (Nat.fib (k + 3) : ℤ) = Nat.fib (k + 1) + Nat.fib (k + 2) := by
    exact_mod_cast Nat.fib_add_two (n := k + 1)
  have h2 : (Nat.fib (k + 2) : ℤ) = Nat.fib k + Nat.fib (k + 1) := by
    exact_mod_cast Nat.fib_add_two (n := k)
  show 2 * (Nat.fib (k + 3) : ℤ) - (Nat.fib (k + 2) : ℤ) =
    2 * (Nat.fib (k + 2) : ℤ) - (Nat.fib (k + 1) : ℤ) +
      (2 * (Nat.fib (k + 1) : ℤ) - (Nat.fib k : ℤ))
  linarith

theorem b_rec (k : ℕ) (hk : 2 ≤ k) : b (k + 4) = 2 * b (k + 2) - b k := by
  have e40 : ¬(k + 4 = 0) := by omega
  have e41 : ¬(k + 4 = 1) := by omega
  have e20 : ¬(k + 2 = 0) := by omega
  have e21 : ¬(k + 2 = 1) := by omega
  have e00 : ¬(k = 0) := by omega
  have e01 : ¬(k = 1) := by omega
  unfold b
  rw [if_neg e40, if_neg e41, if_neg e20, if_neg e21, if_neg e00, if_neg e01]
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have h4 : (k + 4) % 2 = 0 := by omega
    have h2 : (k + 2) % 2 = 0 := by omega
    rw [if_pos h4, if_pos h2, if_pos h]
    omega
  · have h4 : ¬((k + 4) % 2 = 0) := by omega
    have h2 : ¬((k + 2) % 2 = 0) := by omega
    have h0 : ¬(k % 2 = 0) := by omega
    rw [if_neg h4, if_neg h2, if_neg h0]
    omega

theorem recur (n : ℕ) (hn : 7 < n) :
    a n = a (n - 1) + 3 * a (n - 2) - 2 * a (n - 3) - 3 * a (n - 4) + a (n - 5) + a (n - 6) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  rw [show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega,
    show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega,
    show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega]
  have hL8 : lucas (m + 8) = lucas (m + 7) + lucas (m + 6) := lucas_rec (m + 6)
  have hL6 : lucas (m + 6) = lucas (m + 5) + lucas (m + 4) := lucas_rec (m + 4)
  have hL4 : lucas (m + 4) = lucas (m + 3) + lucas (m + 2) := lucas_rec (m + 2)
  have hb8 : b (m + 8) = 2 * b (m + 6) - b (m + 4) := b_rec (m + 4) (by omega)
  have hb7 : b (m + 7) = 2 * b (m + 5) - b (m + 3) := b_rec (m + 3) (by omega)
  have hb6 : b (m + 6) = 2 * b (m + 4) - b (m + 2) := b_rec (m + 2) (by omega)
  unfold a
  linarith

theorem a_small : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 4 = 4 ∧ a 5 = 5 ∧ a 6 = 15 ∧
    a 7 = 21 := by
  decide

end OMA.P_oeis_a007390_R1_H1

open OMA.P_oeis_a007390_R1_H1 OMA.S_oeis_a007390 PowerSeries in
theorem OMA.solution : OMA.R_oeis_a007390_R1.H1 := by
  obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩ := a_small
  have hD : ((1 - X) ^ 2 * (1 + X) ^ 2 * (1 - X - X ^ 2) : PowerSeries ℤ) =
      1 - C 1 * X ^ 1 - C 3 * X ^ 2 + C 2 * X ^ 3 + C 3 * X ^ 4 - C 1 * X ^ 5 - C 1 * X ^ 6 := by
    simp only [map_ofNat, map_one]
    ring
  have hN : (X ^ 4 * (4 + X - 2 * X ^ 2 - X ^ 3) : PowerSeries ℤ) =
      C 4 * X ^ 4 + C 1 * X ^ 5 - C 2 * X ^ 6 - C 1 * X ^ 7 := by
    simp only [map_ofNat, map_one]
    ring
  unfold OMA.R_oeis_a007390_R1.H1
  rw [hD, hN, mul_comm _ (mk a)]
  ext k
  have hc : ∀ (c : ℤ) (j : ℕ), coeff k (mk a * (C c * X ^ j)) =
      c * (if j ≤ k then a (k - j) else 0) := by
    intro c j
    rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  have hc' : ∀ (c : ℤ) (j : ℕ), coeff k (C c * X ^ j : PowerSeries ℤ) =
      c * (if k = j then 1 else 0) := by
    intro c j
    rw [coeff_C_mul, coeff_X_pow]
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, hc, hc', coeff_mk]
  rcases Nat.lt_or_ge k 8 with hk | hk
  · interval_cases k <;> norm_num [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]
  · have h1 : 1 ≤ k := by omega
    have h2 : 2 ≤ k := by omega
    have h3 : 3 ≤ k := by omega
    have h4 : 4 ≤ k := by omega
    have h5 : 5 ≤ k := by omega
    have h6 : 6 ≤ k := by omega
    have n4 : k ≠ 4 := by omega
    have n5 : k ≠ 5 := by omega
    have n6 : k ≠ 6 := by omega
    have n7 : k ≠ 7 := by omega
    simp only [h1, h2, h3, h4, h5, h6, n4, n5, n6, n7, ↓reduceIte]
    have := recur k (by omega)
    linarith
