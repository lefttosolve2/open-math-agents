import OMAStatements.S_mo_435891
import Mathlib

/-!
# Formal identities for factorial and quadratic-exponent power series

Proves `OMA.S_mo_435891.main` by comparing coefficients on both sides of each identity in `ℚ⟦X⟧`:
1. For `f = ∑ n! X^n`, `[X^0] (X * d/dX (X * f)) = 0 = [X^0] (f - 1)`, and for `m + 1`,
   `[X^(m+1)] (X * d/dX (X * f)) = [X^m] (d/dX (X * f)) = (m + 1) * [X^(m+1)] (X * f) = (m + 1) * m! = (m + 1)!`.
2. For `g = ∑ 2^(n^2) X^n`, `[X^0] (2 * X * rescale 4 g) = 0 = [X^0] (g - 1)`, and for `m + 1`,
   `[X^(m+1)] (2 * X * rescale 4 g) = 2 * [X^m] (rescale 4 g) = 2 * 4^m * 2^(m^2) = 2^((m + 1)^2)`.
-/

open OMA.S_mo_435891

namespace OMA.P_mo_435891

open PowerSeries

private lemma coeff_one_eq (n : ℕ) :
    coeff n (1 : PowerSeries ℚ) = if n = 0 then 1 else 0 := by
  rw [← map_one (C (R := ℚ)), coeff_C]

end OMA.P_mo_435891

open OMA.S_mo_435891 OMA.P_mo_435891 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_435891.main := by
  constructor
  · let f : PowerSeries ℚ := mk fun n => (n.factorial : ℚ)
    change X * d⁄dX ℚ (X * f) = f - 1
    ext n
    rw [map_sub, coeff_one_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [coeff_zero_X_mul, coeff_mk]
      norm_num
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [coeff_succ_X_mul, coeff_derivative, coeff_succ_X_mul, coeff_mk, coeff_mk,
        if_neg (Nat.succ_ne_zero m), sub_zero]
      rw [Nat.factorial_succ]
      push_cast
      ring
  · let g : PowerSeries ℚ := mk fun n => (2 : ℚ) ^ (n ^ 2)
    change 2 * X * rescale (4 : ℚ) g = g - 1
    ext n
    rw [mul_assoc, two_mul (X * rescale (4 : ℚ) g), map_add, map_sub, coeff_one_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [coeff_zero_X_mul, coeff_mk]
      norm_num
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [coeff_succ_X_mul, coeff_rescale, coeff_mk, coeff_mk,
        if_neg (Nat.succ_ne_zero m), sub_zero]
      have h4 : (4 : ℚ) ^ m = (2 : ℚ) ^ (2 * m) := by
        rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]
      rw [h4]
      calc
        (2 : ℚ) ^ (2 * m) * (2 : ℚ) ^ (m ^ 2) + (2 : ℚ) ^ (2 * m) * (2 : ℚ) ^ (m ^ 2)
            = 2 * ((2 : ℚ) ^ (2 * m) * (2 : ℚ) ^ (m ^ 2)) := by ring
        _ = (2 : ℚ) ^ 1 * (2 : ℚ) ^ (2 * m + m ^ 2) := by rw [pow_one, ← pow_add]
        _ = (2 : ℚ) ^ (1 + (2 * m + m ^ 2)) := by rw [← pow_add]
        _ = (2 : ℚ) ^ ((m + 1) ^ 2) := by
            congr 1
            ring
