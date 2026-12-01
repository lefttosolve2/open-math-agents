import OMAStatements.S_mo_235418

-- Problem: Transitivity for algebraic extensions of integral domains?
-- Upstream: formal-conjectures statements/mo-235418.lean:0 (declaration OMA.S_mo_235418.main)
-- Credit: @ssepic (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Yes: algebraicity is transitive in towers of domains. Every `x ∈ R₃` is a root of a nonzero
polynomial over `R₂`, and since `R₂` is algebraic over `R₁` and a domain, `x` is algebraic over
`R₁` (Mathlib's `Algebra.IsAlgebraic.trans`, Stacks 09GJ).
-/

theorem OMA.solution : type_of% @OMA.S_mo_235418.main := by
  intro R1 R2 R3 _ _ _ _ _ _ _ _ _ _ _ _ h12 h23
  exact Algebra.IsAlgebraic.trans R1 R2 R3
