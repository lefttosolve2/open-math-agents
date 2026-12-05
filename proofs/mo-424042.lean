import OMAStatements.S_mo_424042

-- Problem: mo-424042
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_424042.main := by
  intro n u v w hu hv hw h
  have key : ∑ i, ((u i - v i)^2 + (v i - w i)^2 + (u i - w i)^2) = 0 := by
    have e : ∀ i, (u i - v i)^2 + (v i - w i)^2 + (u i - w i)^2 = 3 * (u i)^2 + 3 * (v i)^2 + 3 * (w i)^2 - (u i + v i + w i)^2 := fun i => by ring
    simp_rw [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hu, hv, hw, h]
    norm_num
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 key
  constructor
  · funext i
    have h0 := hz i (Finset.mem_univ i)
    have h1 : (u i - v i)^2 = 0 := by linarith [sq_nonneg (u i - v i), sq_nonneg (v i - w i), sq_nonneg (u i - w i)]
    exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1)
  · funext i
    have h0 := hz i (Finset.mem_univ i)
    have h1 : (v i - w i)^2 = 0 := by linarith [sq_nonneg (u i - v i), sq_nonneg (v i - w i), sq_nonneg (u i - w i)]
    exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1)
