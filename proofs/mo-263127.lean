import OMAStatements.S_mo_263127

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_263127.main := by
  intro t z ht hz
  have hfac : (z - t) * (z + t) = 0 := by linear_combination hz
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have : z = t := sub_eq_zero.mp h1
    rw [this, ht]
  · have : z = -t := eq_neg_of_add_eq_zero_left h2
    rw [this, Complex.neg_im, ht, neg_zero]
