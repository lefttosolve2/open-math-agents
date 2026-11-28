import OMAStatements.S_oeis_a325922
import Mathlib

/-!
# Motzkin excursions classified by humps and peaks: the statement is false

The claim fails at the single instance n = 1. Every quantity in it is given by an
explicit, computable definition, so both sides can simply be evaluated at n = 1; they do not
satisfy the claimed relation, which refutes the universally quantified statement.

The proof specializes the claim to that instance and lets Lean evaluate it (`decide`).
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a325922.main) := by
  intro h
  -- the claim specialized to n = 1
  have hk := h 1
  -- evaluating both sides shows this instance is false
  revert hk
  decide
