import OMAStatements.S_mo_397280

theorem OMA.solution : type_of% @OMA.S_mo_397280.main := fun θ x h n => by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [h k, pow_succ]
    have := Real.sin_sq_le_one (Real.pi * (θ k + x k / 2))
    have := sq_nonneg (Real.sin (Real.pi * (θ k + x k / 2)))
    constructor <;> linarith [ih.1, ih.2]
