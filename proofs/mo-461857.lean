import OMAStatements.S_mo_461857
import Mathlib

/-!
On even quartics a + b X^2 + c X^4 the operator L = X d - d^2 acts by
L(1) = 0, L(X^2) = 2X^2 - 2, L(X^4) = 4X^4 - 12X^2, so the flow of -L^2 is explicit.
Take F t = 3 + 6 e^(-4t) (X^2 - 1) + e^(-16t) (X^4 - 6X^2 + 3), with F 0 = X^4 nonnegative.
At t = log(10/9)/4 we have e^(-4t) = 9/10 and F t at 0 equals 3 - 6(9/10) + 3(9/10)^4 < 0.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_461857.main := by
  have key : ∀ a b c x : ℝ, (OMA.S_mo_461857.operator (OMA.S_mo_461857.operator
      (C a + C b * X ^ 2 + C c * X ^ 4))).eval x
      = (-4 * b + 24 * c) + (4 * b - 72 * c) * x ^ 2 + 16 * c * x ^ 4 := by
    intro a b c x
    simp [OMA.S_mo_461857.operator]
    ring
  refine ⟨fun t => C (3 - 6 * Real.exp (-4 * t) + 3 * Real.exp (-16 * t))
      + C (6 * Real.exp (-4 * t) - 6 * Real.exp (-16 * t)) * X ^ 2
      + C (Real.exp (-16 * t)) * X ^ 4, ?_, ?_, ?_, ?_⟩
  · intro t
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
    · exact (natDegree_C _).trans_le (Nat.zero_le _)
    · exact (natDegree_C_mul_X_pow_le _ _).trans (by norm_num)
    · exact natDegree_C_mul_X_pow_le _ _
  · intro x
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, mul_zero, Real.exp_zero]
    nlinarith [pow_two_nonneg (x ^ 2)]
  · intro t x
    rw [key]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    have h4 := ((hasDerivAt_id' (x := t)).const_mul (-4)).exp
    have h16 := ((hasDerivAt_id' (x := t)).const_mul (-16)).exp
    have hall := ((((h4.const_mul 6).const_sub 3).add (h16.const_mul 3)).add
      (((h4.const_mul 6).sub (h16.const_mul 6)).mul_const (x ^ 2))).add (h16.mul_const (x ^ 4))
    beta_reduce at hall
    refine hall.congr_deriv ?_
    ring
  · refine ⟨Real.log (10 / 9) / 4, 0, ?_, ?_⟩
    · exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
    · have hE : Real.exp (-4 * (Real.log (10 / 9) / 4)) = 9 / 10 := by
        rw [show -4 * (Real.log (10 / 9) / 4) = Real.log (9 / 10) by
          rw [show (9 / 10 : ℝ) = (10 / 9)⁻¹ by norm_num, Real.log_inv]; ring]
        exact Real.exp_log (by norm_num)
      have hE16 : Real.exp (-16 * (Real.log (10 / 9) / 4)) = (9 / 10) ^ 4 := by
        rw [show -16 * (Real.log (10 / 9) / 4) = -4 * (Real.log (10 / 9) / 4)
          + -4 * (Real.log (10 / 9) / 4) + -4 * (Real.log (10 / 9) / 4)
          + -4 * (Real.log (10 / 9) / 4) by ring, Real.exp_add, Real.exp_add, Real.exp_add, hE]
        norm_num
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, hE, hE16]
      norm_num
