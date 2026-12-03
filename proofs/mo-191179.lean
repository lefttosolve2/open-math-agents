import OMAStatements.S_mo_191179

open OMA.S_mo_191179
theorem OMA.solution : type_of% @OMA.S_mo_191179.main := by
  intro A B C hA
  refine ⟨by unfold u; fun_prop, ?_, ?_, by ring, ?_⟩
  · intro x y
    constructor
    · apply ((((hasDerivAt_id x).pow 2).const_mul C).sub_const (A*y^2)).congr_deriv
      simp [id] <;> ring
    · apply ((((hasDerivAt_id y).pow 2).const_mul A).const_sub (C*x^2)).congr_deriv
      simp [id] <;> ring
  · intro x y
    exact ⟨by simpa using (hasDerivAt_id x).const_mul (2*C), hasDerivAt_const _ _,
      by simpa using (hasDerivAt_id y).const_mul (-2*A)⟩
  · unfold u
    intro h
    apply hA
    linarith
