import OMAStatements.S_oeis_a230548
import Mathlib

/-!
Proof of the conjectured g.f. of OEIS A230548.

The program's counters are `col n = n / 2` and `row n = n / 3` for n >= 2, so
a(n) = (n/2) * (n/3) + [gcd(n, 6) = 1]. Multiplying by the denominator
(1+x^3)(1-x^3)^2(1-x^2) = 1 - x^2 - x^3 + x^5 - x^6 + x^8 + x^9 - x^11, the claim is that
a(n) - a(n-2) - a(n-3) + a(n-5) - a(n-6) + a(n-8) + a(n-9) - a(n-11) is the n-th
coefficient of x^12 + x^10 + 2x^7 + 3x^6 + 2x^5 + 2x^4 + x^3. For n < 13 this is a finite
check; for n >= 13 all arguments are at least 2 and the combination vanishes, which is
checked by writing n - 11 = 6q + r and splitting on r.
-/

namespace OMA.A230548Proof

open OMA.S_oeis_a230548 PowerSeries

theorem col_eq : ∀ n, 2 ≤ n → col n = n / 2 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    rw [col]
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · interval_cases n <;> first | omega | decide
    · rw [ih h2]
      split_ifs with h3 <;> omega

theorem row_eq : ∀ n, row n = n / 3 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [row, ih]
    split_ifs with h3 <;> omega

/-- The closed form, valid for n >= 2. -/
def g (n : ℕ) : ℚ := ((n / 2 * (n / 3) : ℕ) : ℚ) + if n % 2 * (n % 3) ≠ 0 then 1 else 0

theorem a_eq (n : ℕ) (h : 2 ≤ n) : (a n : ℚ) = g n := by
  unfold a g
  rw [if_neg (by omega), col_eq n h, row_eq]
  push_cast
  split_ifs <;> simp

theorem g_shift (q i : ℕ) :
    g (6 * q + i) = ((3 * q + i / 2) * (2 * q + i / 3) : ℕ) +
      if i % 2 * (i % 3) ≠ 0 then 1 else 0 := by
  unfold g
  rw [show (6 * q + i) / 2 = 3 * q + i / 2 by omega, show (6 * q + i) / 3 = 2 * q + i / 3 by omega,
    show (6 * q + i) % 2 = i % 2 by omega, show (6 * q + i) % 3 = i % 3 by omega]

theorem key (m : ℕ) :
    g (m + 11) - g (m + 9) - g (m + 8) + g (m + 6) - g (m + 5) + g (m + 3) + g (m + 2) - g m
      = 0 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 6 ∧ m = 6 * q + r := ⟨m / 6, m % 6, Nat.mod_lt _ (by norm_num),
    (Nat.div_add_mod m 6).symm⟩
  simp only [add_assoc, g_shift]
  interval_cases r <;> norm_num <;> push_cast <;> ring

theorem den_eq : ((1 + X ^ 3) * (1 - X ^ 3) ^ 2 * (1 - X ^ 2) : PowerSeries ℚ) =
    1 - X ^ 2 - X ^ 3 + X ^ 5 - X ^ 6 + X ^ 8 + X ^ 9 - X ^ 11 := by ring

theorem num_eq : (X ^ 2 * (X ^ 10 + X ^ 8 + 2 * X ^ 5 + 3 * X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + X) :
    PowerSeries ℚ) = X ^ 12 + X ^ 10 + C 2 * X ^ 7 + C 3 * X ^ 6 + C 2 * X ^ 5 + C 2 * X ^ 4 +
      X ^ 3 := by
  simp only [map_ofNat]
  ring

end OMA.A230548Proof

open OMA.S_oeis_a230548 OMA.A230548Proof PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a230548.main := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp), den_eq, num_eq]
  ext n
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow', coeff_C_mul,
    coeff_X_pow, coeff_mk]
  rcases Nat.lt_or_ge n 13 with hn | hn
  · interval_cases n <;> simp [a, col, row] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    have hm : 13 ≤ m + 11 := hn
    simp (disch := omega) only [if_pos, if_neg]
    rw [show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega,
      show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega,
      show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega,
      show m + 11 - 11 = m by omega]
    rw [a_eq _ (by omega), a_eq _ (by omega), a_eq _ (by omega), a_eq _ (by omega),
      a_eq _ (by omega), a_eq _ (by omega), a_eq _ (by omega), a_eq _ (by omega)]
    simpa using key m
