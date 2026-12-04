import OMAStatements.S_mo_435891
import Mathlib

-- Credit: @Oceanswave

/-!
Formal functional equations for `f(X) = ∑ n! Xⁿ` and `g(X) = ∑ 2^(n²) Xⁿ` in `ℚ⟦X⟧`
(`mo-435891`).

Both identities are proved coefficientwise via `PowerSeries.ext`:
1. The constant term of `X * d⁄dX ℚ (X * f)` is `0 = 0! - 1`, and its `(n + 1)`-st
   coefficient is `(n + 1) * n! = (n + 1)!`.
2. The constant term of `2 * X * rescale 4 g` is `0 = 2^(0²) - 1`, and its `(n + 1)`-st
   coefficient is `2 * 4ⁿ * 2^(n²) = 2^(1 + 2n + n²) = 2^((n + 1)²)`.
-/

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_435891.main := by
  constructor
  · ext n
    cases n with
    | zero =>
      rw [coeff_zero_X_mul, map_sub, coeff_mk, coeff_one, if_pos rfl,
        Nat.factorial_zero, Nat.cast_one, sub_self]
    | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative, coeff_succ_X_mul, coeff_mk, map_sub, coeff_mk,
        coeff_one, if_neg (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ]
      push_cast
      ring
  · rw [mul_assoc, two_mul]
    ext n
    cases n with
    | zero =>
      rw [map_add, coeff_zero_X_mul, add_zero, map_sub, coeff_mk, coeff_one, if_pos rfl]
      norm_num
    | succ n =>
      rw [map_add, coeff_succ_X_mul, coeff_rescale, coeff_mk, map_sub, coeff_mk, coeff_one,
        if_neg (Nat.succ_ne_zero n), sub_zero]
      calc
        (4 : ℚ) ^ n * (2 : ℚ) ^ (n ^ 2) + (4 : ℚ) ^ n * (2 : ℚ) ^ (n ^ 2)
            = (2 : ℚ) ^ 1 * (((2 : ℚ) ^ 2) ^ n * (2 : ℚ) ^ (n ^ 2)) := by norm_num; ring
        _ = (2 : ℚ) ^ (1 + (2 * n + n ^ 2)) := by rw [← pow_mul, ← pow_add, ← pow_add]
        _ = (2 : ℚ) ^ ((n + 1) ^ 2) := by congr 1; ring
