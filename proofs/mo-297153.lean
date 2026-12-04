import OMAStatements.S_mo_297153

-- Problem: mo-297153
-- Upstream: formal-conjectures statements/mo-297153.lean (declaration OMA.S_mo_297153.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Split off the i = 0 term; beta^(2^(i+1)) = (beta^2)^(2^i).
-/

theorem OMA.solution : type_of% @OMA.S_mo_297153.main := by
  intro β n
  have h : ∀ i ∈ Finset.range n, β ^ 2 ^ (i + 1) = (β ^ 2) ^ 2 ^ i := fun i _ => by
    rw [show 2 ^ (i + 1) = 2 * 2 ^ i from pow_succ' 2 i, pow_mul]
  rw [Finset.sum_range_succ', Finset.sum_congr rfl h, pow_zero, pow_one]
  exact add_comm _ _
