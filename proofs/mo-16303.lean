import OMAStatements.S_mo_16303

-- Problem: mo-16303
-- Upstream: formal-conjectures statements/mo-16303.lean (declaration OMA.S_mo_16303.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. k^2 + (k+a)^2 = 2 (k + a/2)^2 + a^2/2, then exp_add.
-/

theorem OMA.solution : type_of% @OMA.S_mo_16303.main := by
  intro n k a T hT
  rw [← Real.exp_add]
  congr 1
  have e : ∑ i, ((k i) ^ 2 + (k i + a i) ^ 2) = 2 * ∑ i, (k i + a i / 2) ^ 2 + (∑ i, (a i) ^ 2) / 2 := by
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  field_simp
  ring
