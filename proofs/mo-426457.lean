import OMAStatements.S_mo_426457
import Mathlib

/-!
Take u x y = x^2 - y^2: a polynomial, hence smooth, with second derivatives 2 and -2.
The points (1/2, 0) and (-1/2, 0) have value 1/4, while their midpoint (0, 0) has value 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_426457.main := by
  refine ⟨fun x y => x ^ 2 - y ^ 2, (contDiff_fst.pow 2).sub (contDiff_snd.pow 2), ?_, ?_⟩
  · intro x y
    show deriv (deriv (fun t => t ^ 2 - y ^ 2)) x + deriv (deriv (fun t => x ^ 2 - t ^ 2)) y = 0
    have h1 : deriv (fun t : ℝ => t ^ 2 - y ^ 2) = fun t => 2 * t := by
      funext t
      exact ((hasDerivAt_pow 2 t).sub_const (y ^ 2)).deriv.trans (by norm_num)
    have h2 : deriv (fun t : ℝ => x ^ 2 - t ^ 2) = fun t => -(2 * t) := by
      funext t
      exact ((hasDerivAt_pow 2 t).const_sub (x ^ 2)).deriv.trans (by norm_num)
    rw [h1, h2]
    simp
  · refine ⟨(1 / 2, 0), (-1 / 2, 0), ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
