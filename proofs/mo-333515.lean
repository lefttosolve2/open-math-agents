-- Credit: @longvvy
import OMAStatements.S_mo_333515

theorem OMA.solution : type_of% @OMA.S_mo_333515.main := by
  intro R _ _ φ x
  constructor
  · intro hx n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (MulEquiv.irreducible_iff φ.toMulEquiv).2 ih
  · intro h
    simpa using h 0
