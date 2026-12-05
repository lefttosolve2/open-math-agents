import OMAStatements.S_mo_232888
import Mathlib

open OMA.S_mo_232888 in
theorem OMA.solution : type_of% @OMA.S_mo_232888.main := by
  intro u v x hu hv
  have e : (fun ε : ℝ => (u x + ε * v x) * deriv (fun y => u y + ε * v y) x) =
      fun ε : ℝ => (u x + ε * v x) * (deriv u x + ε * deriv v x) := by
    funext ε
    congr 1
    rw [deriv_fun_add hu (hv.const_mul ε), deriv_const_mul ε hv]
  rw [e]
  have h : HasDerivAt (fun ε : ℝ => (u x + ε * v x) * (deriv u x + ε * deriv v x))
      ((0 + 1 * v x) * (deriv u x + 0 * deriv v x) + (u x + 0 * v x) * (0 + 1 * deriv v x)) 0 := by
    apply HasDerivAt.mul
    · exact (((hasDerivAt_id (0:ℝ)).mul_const (v x)).const_add (u x)).congr_deriv (by simp)
    · exact (((hasDerivAt_id (0:ℝ)).mul_const (deriv v x)).const_add (deriv u x)).congr_deriv (by simp)
  rw [h.deriv]; ring
