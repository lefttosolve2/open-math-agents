import OMAStatements.S_mo_129138

-- Problem: mo-129138
-- Upstream: formal-conjectures statements/mo-129138.lean (declaration OMA.S_mo_129138.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. tsum_geometric_of_norm_lt_one for the series; cross-multiplying z/(1-z)=w/(1-w) gives z=w.
-/

theorem OMA.solution : type_of% @OMA.S_mo_129138.main := by
  refine ⟨fun z hz => ?_, fun z w hz hw h => ?_⟩
  · simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hz, div_eq_mul_inv]
  · have h1 : 1 - z ≠ 0 := by
      intro h0
      have : z = 1 := by linear_combination -h0
      rw [this] at hz; simp at hz
    have h2 : 1 - w ≠ 0 := by
      intro h0
      have : w = 1 := by linear_combination -h0
      rw [this] at hw; simp at hw
    rw [div_eq_div_iff h1 h2] at h
    linear_combination h
