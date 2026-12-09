-- Credit: @longvvy
import OMAStatements.S_mo_135078

theorem OMA.solution : type_of% @OMA.S_mo_135078.main := by
  constructor
  · intro a ha T
    have := integral_exp_mul_complex (a := 0) (b := T) ha
    simpa using this
  · intro T
    simp
