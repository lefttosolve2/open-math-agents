import OMAStatements.S_mo_232048
import Mathlib

-- Proof against a statement another account has sent (pull request 137165); not merged yet.
-- Orders: ord(X^2) = 2 while ord(y^3) = 3 ord(y), and 3 m = 2 has no solution.

theorem OMA.solution : type_of% @OMA.S_mo_232048.main := by
  rintro ⟨y, hy⟩
  have h : y ^ 3 = PowerSeries.X ^ 2 := (sub_eq_zero.mp hy).symm
  have hy0 : y ≠ 0 := by
    rintro rfl
    have := congrArg (PowerSeries.coeff 2) h
    simp at this
  have ho := congrArg PowerSeries.order h
  rw [pow_succ, pow_succ, pow_one, PowerSeries.order_mul, PowerSeries.order_mul,
    PowerSeries.order_X_pow] at ho
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (PowerSeries.order_eq_top.not.mpr hy0)
  rw [← hm] at ho
  have : m + m + m = 2 := by exact_mod_cast ho
  omega
