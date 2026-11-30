import OMAStatements.S_mo_370503
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

-- Problem: an ODE with a claimed exact solution (MathOverflow 370503)
-- Credit: @yhay81
-- h = 2, k = 1, C = 1, x = 0: f'(0) = 2i, so i·2·f'(0) + f(0) = -4 + 1 ≠ 0.

open OMA.S_mo_370503 Complex

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370503.main) := by
  intro H
  have hH := H 2 1 (Or.inl rfl) 1 0
  have e : f 2 1 1 = fun x : ℝ => exp (((2 * (x ^ 3 / 3 + x) : ℝ) : ℂ) * I) := by
    funext x; simp only [f]; push_cast; ring_nf
  have hd : HasDerivAt (fun x : ℝ => (((2 * (x ^ 3 / 3 + x) : ℝ) : ℂ)))
      (((2 * (0 ^ 2 + 1) : ℝ) : ℂ)) 0 := by
    have : HasDerivAt (fun x : ℝ => 2 * (x ^ 3 / 3 + x)) (2 * (0 ^ 2 + 1)) 0 := by
      have h0 := HasDerivAt.const_mul (2 : ℝ) (HasDerivAt.add
        (HasDerivAt.div_const (hasDerivAt_pow 3 (0 : ℝ)) 3) (hasDerivAt_id (0 : ℝ)))
      exact HasDerivAt.congr_deriv h0 (by norm_num)
    exact HasDerivAt.ofReal_comp this
  have hd2 := HasDerivAt.cexp (HasDerivAt.mul_const hd I)
  rw [e, HasDerivAt.deriv hd2] at hH
  simp at hH
  have e2 : I * 2 * (2 * I) + 1 = (-3 : ℂ) := by
    linear_combination (4 : ℂ) * Complex.I_mul_I
  rw [e2] at hH
  norm_num at hH
