import OMAStatements.S_oeis_a242364
import Mathlib

/-!
# Clark Kimberling's integer generation tree, OEIS A242364: the statement is false

The claim (the claim number 2 of 2) fails at the single instance n = 2. Every quantity in it is given by an
explicit, computable definition, so both sides can simply be evaluated at n = 2; they do not
satisfy the claimed relation, which refutes the universally quantified statement.

The proof specializes the claim to that instance and lets Lean evaluate it (`decide`).
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a242364.main) := by
  intro h
  -- the claim specialized to n = 2
  have hk := h.2 2
  -- evaluating both sides shows this instance is false
  revert hk
  decide
