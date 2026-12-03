import OMAStatements.S_mo_441973
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_441973.main := by
  refine ⟨by norm_num, ?_, ?_, fun x y => by ring⟩
  · have h : HasDerivAt (fun x : ℝ => (0 : ℝ)^2 - x^2 * (x - 1))
        (0 - ((2:ℕ) * (0:ℝ)^(2-1) * 1 * (0 - 1) + (0:ℝ)^2 * 1)) 0 :=
      ((hasDerivAt_pow 2 (0:ℝ)).mul ((hasDerivAt_id 0).sub_const 1)).const_sub _ |>.congr_deriv (by simp)
    simpa using h
  · have h := ((hasDerivAt_pow 2 (0:ℝ)).sub_const ((0 : ℝ)^2 * (0 - 1)))
    simpa using h

