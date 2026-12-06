import OMAStatements.S_mo_242304
import Mathlib

-- Problem: Enumerating a class of polynomials
-- Upstream: formal-conjectures statements/mo-242304.lean:0 (declaration OMA.S_mo_242304.main)
-- Credit: @sia536918-cell (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
An `m × n` Boolean matrix whose rows are pairwise distinct and whose columns are
pairwise distinct forces `m ≤ 2 ^ n` and `n ≤ 2 ^ m`: there are only `2 ^ n`
Boolean vectors of length `n` and only `2 ^ m` of length `m`, so injectivity of
the row map and of the column map bounds the number of rows and of the number of
columns.
-/

theorem OMA.solution : type_of% @OMA.S_mo_242304.main := by
  intro m n M hrows hcols
  constructor
  · have h := Fintype.card_le_of_injective M hrows
    simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at h
    exact h
  · have h := Fintype.card_le_of_injective (fun j i => M i j) hcols
    simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at h
    exact h
