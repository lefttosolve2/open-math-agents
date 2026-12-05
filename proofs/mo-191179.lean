import OMAStatements.S_mo_191179
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_191179.main := by
  intro A B C hA
  have e1 : (2 - 1 : ℕ) = 1 := rfl
  refine ⟨?_, ?_, ?_, by ring, ?_⟩
  · unfold OMA.S_mo_191179.u
    fun_prop
  · intro x y
    constructor
    · have h1 : HasDerivAt (fun t : ℝ => C * t ^ 2 - A * y ^ 2)
          (C * (((2:ℕ):ℝ) * x ^ (2 - 1))) x :=
        ((hasDerivAt_pow 2 x).const_mul C).sub_const _
      refine h1.congr_deriv ?_
      rw [e1]
      push_cast
      ring
    · have h1 : HasDerivAt (fun t : ℝ => C * x ^ 2 - A * t ^ 2)
          (-(A * (((2:ℕ):ℝ) * y ^ (2 - 1)))) y :=
        ((hasDerivAt_pow 2 y).const_mul A).const_sub _
      refine h1.congr_deriv ?_
      rw [e1]
      push_cast
      ring
  · intro x y
    refine ⟨?_, hasDerivAt_const y _, ?_⟩
    · have h1 : HasDerivAt (fun t : ℝ => 2 * C * t) (2 * C * 1) x :=
        (hasDerivAt_id' x).const_mul (2 * C)
      exact h1.congr_deriv (mul_one _)
    · have h1 : HasDerivAt (fun t : ℝ => -2 * A * t) (-2 * A * 1) y :=
        (hasDerivAt_id' y).const_mul (-2 * A)
      exact h1.congr_deriv (mul_one _)
  · unfold OMA.S_mo_191179.u
    intro h
    apply hA
    linarith
