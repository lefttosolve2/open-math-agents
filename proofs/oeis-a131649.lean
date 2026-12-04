import OMAStatements.S_oeis_a131649
import Mathlib

/-! Proof. Write `f k = a (k + 3)` and expand `(X - 1)^3 = X^3 - 3X^2 + 3X - 1`. The coefficient of
`X^n` on the left is `f(n-3) - 3 f(n-2) + 3 f(n-1) - f(n)` (terms with negative index absent). For
`n ≥ 5` all four indices are at least `2`, where `f` is the quadratic `3(k+3)^2 - 17(k+3) + 26`,
whose third difference vanishes; the right side `2X^4 - 4X^3 - 4X^2 + 4X - 4` has no such
coefficients either. The coefficients of `X^0, …, X^4` are checked directly. -/

namespace OMA.P_a131649
open OMA.S_oeis_a131649 PowerSeries

theorem result : type_of% @OMA.S_oeis_a131649.main := by
  set f : PowerSeries ℤ := PowerSeries.mk (fun k => a (k + 3)) with hf
  have hL : f * (X - 1) ^ 3 = f * X ^ 3 - (3 : ℤ) • (f * X ^ 2) + (3 : ℤ) • (f * X ^ 1) - f := by
    simp only [zsmul_eq_mul]; push_cast; ring
  have hR : (4 * (X - 1) ^ 3 + 2 * X * ((X - 2) ^ 2 * X - 4) : PowerSeries ℤ) =
      (2 : ℤ) • X ^ 4 - (4 : ℤ) • X ^ 3 - (4 : ℤ) • X ^ 2 + (4 : ℤ) • X - (4 : ℤ) • 1 := by
    simp only [zsmul_eq_mul]; push_cast; ring
  rw [hL, hR]
  ext n
  simp only [map_sub, map_add, map_zsmul, smul_eq_mul, coeff_mul_X_pow', coeff_X_pow,
    coeff_X, coeff_one, hf, coeff_mk]
  rcases n with _ | _ | _ | _ | _ | m <;> simp [a] <;> ring

end OMA.P_a131649

theorem OMA.solution : type_of% @OMA.S_oeis_a131649.main := OMA.P_a131649.result
