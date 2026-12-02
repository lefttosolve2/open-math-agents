import OMAStatements.S_mo_280607

theorem OMA.solution : type_of% @OMA.S_mo_280607.main := by
  intro n h
  cases n with
  | zero =>
    have h1 := congrArg (Polynomial.eval (1 : ℚ)) h
    norm_num at h1
  | succ k =>
    have hm1 := congrArg (Polynomial.eval (-1 : ℚ)) h
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_ofNat] at hm1
    norm_num at hm1
