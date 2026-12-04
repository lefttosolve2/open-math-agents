import OMAStatements.S_mo_191179
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_191179.main := by
  intro A B C hA
  refine ⟨?_, ?_, ?_, by ring, ?_⟩
  · simp only [OMA.S_mo_191179.u]
    fun_prop
  · intro x y
    simp only [OMA.S_mo_191179.u]
    constructor
    · refine (((hasDerivAt_pow 2 x).const_mul C).sub_const (A * y ^ 2)).congr_deriv ?_
      norm_num <;> ring
    · refine (((hasDerivAt_pow 2 y).const_mul A).const_sub (C * x ^ 2)).congr_deriv ?_
      norm_num <;> ring
  · intro x y
    refine ⟨?_, ?_, ?_⟩
    · exact ((hasDerivAt_id' x).const_mul (2 * C)).congr_deriv (by ring)
    · exact hasDerivAt_const y (2 * C * x)
    · exact ((hasDerivAt_id' y).const_mul (-2 * A)).congr_deriv (by ring)
  · simp only [OMA.S_mo_191179.u]
    intro h
    apply hA
    linear_combination (-1 / 2 : ℝ) * h
