import OMAStatements.S_mo_214942

-- Proof against a statement another account has sent (pull request 154099); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_214942.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_214942.main := by
  intro t ht m
  have h1 := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1 / (4 * t)) (by positivity) (m : ℝ)
  have h2 := h1.div_const (Real.sqrt (4 * Real.pi * t))
  rw [zero_div] at h2
  refine h2.congr' (Filter.Eventually.of_forall fun x => ?_)
  have e : -(1 / (4 * t)) * x ^ 2 = -x ^ 2 / (4 * t) := by ring
  simp only
  rw [Real.rpow_natCast, e, mul_div_assoc]
