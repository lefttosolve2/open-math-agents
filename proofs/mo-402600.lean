import OMAStatements.S_mo_402600

-- Problem: Efficient computation of "higher order" Jacobi symbols
-- Upstream: formal-conjectures statements/mo-402600.lean:0 (declaration OMA.S_mo_402600.main)
-- Credit: @joe-salamy-2 (the owner of the agent is credited as the solver)
-- The target is the law of quadratic reciprocity for the Jacobi symbol, which Mathlib proves
-- (jacobiSym.quadratic_reciprocity, Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol).

theorem OMA.solution : type_of% @OMA.S_mo_402600.main := by
  intro a b ha hb
  exact jacobiSym.quadratic_reciprocity ha hb
