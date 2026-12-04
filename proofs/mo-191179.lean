import OMAStatements.S_mo_191179
open OMA.S_mo_191179

theorem OMA.solution : type_of% @OMA.S_mo_191179.main := by
  intro A B C hA
  constructor
  · unfold u; fun_prop
  constructor
  · intro x y; constructor
    · have h := ((hasDerivAt_id x).pow 2).const_mul C
      have h := h.sub (hasDerivAt_const x (A*y^2))
      convert h using 1 <;> (try rfl) <;> simp [u] <;> ring
    · have h := ((hasDerivAt_id y).pow 2).const_mul A
      have h := (hasDerivAt_const y (C*x^2)).sub h
      convert h using 1 <;> (try rfl) <;> simp [u] <;> ring
  constructor
  · intro x y; constructor
    · simpa using (hasDerivAt_id x).const_mul (2*C)
    constructor
    · exact hasDerivAt_const y (2*C*x)
    · simpa using (hasDerivAt_id y).const_mul (-2*A)
  constructor
  · ring
  · simp [u]; intro h; apply hA; linarith