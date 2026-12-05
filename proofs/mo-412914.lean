import OMAStatements.S_mo_412914

-- Problem: The covariance of certain random variable
-- Upstream: formal-conjectures statements/mo-412914.lean:0 (declaration OMA.S_mo_412914.main)
-- Credit: @sdphadke (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_412914.main := by
  intro n hn x c
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  -- Mean of (c - x) is c minus the mean of x.
  have hmean : (∑ j, (c - x j)) / n = c - (∑ j, x j) / n := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  -- The covariance sum equals minus the variance sum.
  have hsum : (∑ k, (x k - (∑ j, x j) / n) * ((c - x k) - (∑ j, (c - x j)) / n)) / n =
      -((∑ k, (x k - (∑ j, x j) / n) ^ 2) / n) := by
    rw [← neg_div, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [hmean]
    ring
  refine ⟨hsum, ?_⟩
  rw [hsum, neg_nonpos]
  apply div_nonneg
  · exact Finset.sum_nonneg (fun k _ => sq_nonneg _)
  · exact Nat.cast_nonneg n
