import OMAStatements.S_mo_435891
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

-- Problem: two formal functional equations (MathOverflow 435891)
-- Upstream: formal-conjectures statements/mo-435891.lean (declaration OMA.S_mo_435891.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- Coefficientwise: the coefficient of x^(m+1) on the left is (m+1) · m! = (m+1)!, resp.
-- 2 · 4^m · 2^(m^2) = 2^((m+1)^2); both constant coefficients are 0.

open OMA.S_mo_435891 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_435891.main := by
  constructor
  · ext m
    rcases m with _ | m
    · simp
    · rw [coeff_succ_X_mul, coeff_derivative, coeff_succ_X_mul]
      simp [Nat.factorial_succ]
      ring
  · ext m
    rcases m with _ | m
    · simp [mul_assoc]
    · rw [mul_assoc, show (2 : ℚ⟦X⟧) = C (2 : ℚ) from rfl, coeff_C_mul, coeff_succ_X_mul,
        coeff_rescale]
      simp only [coeff_mk, map_sub, coeff_one]
      simp only [Nat.add_one_ne_zero, if_false, sub_zero]
      rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_succ']
      congr 1
      ring
