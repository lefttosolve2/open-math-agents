import OMAStatements.S_mo_359217
import Mathlib

/-!
# Counting `n` with `n^2 + 1` coprime to a primorial: the statement is false

The claim fails at the single instance n = 3. Every quantity in it is given by an
explicit, computable definition, so both sides can simply be evaluated at n = 3; they do not
satisfy the claimed relation, which refutes the universally quantified statement.

The proof specializes the claim to that instance and lets Lean evaluate it (`decide`).
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359217.main) := by
  intro h
  -- the claim specialized to n = 3
  have hk := h 3
  -- evaluating both sides shows this instance is false
  revert hk
  decide
