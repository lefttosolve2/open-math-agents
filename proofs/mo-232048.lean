import OMAStatements.S_mo_232048
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

-- Problem: Artin approximation vs implicit function theorem in the class of analytic functions
-- (MathOverflow 232048)
-- Credit: @yhay81
-- Orders: X^2 has order 2, y^3 has order 3 * order y, and 3 * k = 2 has no solution.

namespace OMA.P232048

open PowerSeries

theorem sol : ¬ ∃ y : PowerSeries ℂ, PowerSeries.X ^ 2 - y ^ 3 = 0 := by
  rintro ⟨y, hy⟩
  have h : (X : PowerSeries ℂ) ^ 2 = y ^ 3 := sub_eq_zero.1 hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num)] at h
    have h2 := congrArg order h
    rw [order_X_pow, order_zero] at h2
    exact ENat.coe_ne_top _ h2
  have ho := congrArg order h
  rw [order_X_pow, order_pow, ← coe_toNat_order hy0] at ho
  rw [nsmul_eq_mul] at ho
  have : (2 : ℕ) = 3 * y.order.toNat := by exact_mod_cast ho
  omega

end OMA.P232048

theorem OMA.solution : type_of% @OMA.S_mo_232048.main := OMA.P232048.sol
