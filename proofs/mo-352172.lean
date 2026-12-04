import OMAStatements.S_mo_352172
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_352172.main := by
  intro t x
  refine ⟨?_, ?_, ?_, by ring⟩
  · have h : HasDerivAt (fun z : ℝ => x ^ 3 - 3 * z * x) (-(3 * 1 * x)) t :=
      (((hasDerivAt_id' t).const_mul (3 : ℝ)).mul_const x).const_sub (x ^ 3)
    exact h.congr_deriv (by ring)
  · have h : HasDerivAt (fun z : ℝ => z ^ 3 - 3 * t * z)
        (((3 : ℕ) : ℝ) * x ^ (3 - 1) - 3 * t * 1) x :=
      (hasDerivAt_pow 3 x).sub ((hasDerivAt_id' x).const_mul (3 * t))
    exact h.congr_deriv (by norm_num)
  · have h : HasDerivAt (fun z : ℝ => 3 * z ^ 2 - 3 * t)
        (3 * (((2 : ℕ) : ℝ) * x ^ (2 - 1))) x :=
      ((hasDerivAt_pow 2 x).const_mul (3 : ℝ)).sub_const (3 * t)
    exact h.congr_deriv (by norm_num; ring)
