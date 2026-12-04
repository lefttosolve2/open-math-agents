import OMAStatements.S_mo_309177

-- Problem: mo-309177
-- Upstream: formal-conjectures statements/mo-309177.lean (declaration OMA.S_mo_309177.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. z^2-1 <= x iff z^2 <= x+1 iff -sqrt(x+1) <= z <= sqrt(x+1) (Real.sq_le); empty when x < -1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_309177.main := by
  intro x
  split_ifs with h
  · ext z
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
    nlinarith [sq_nonneg z]
  · ext z
    simp only [Set.mem_setOf_eq, Set.mem_Icc]
    rw [show z ^ 2 - 1 ≤ x ↔ z ^ 2 ≤ x + 1 by constructor <;> intro <;> linarith]
    exact Real.sq_le (by linarith)
