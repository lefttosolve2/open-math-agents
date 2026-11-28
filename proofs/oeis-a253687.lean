import OMAStatements.S_oeis_a253687
import Mathlib

/-!
# A253687: The total number of pentagons in a variant of pentagon expansion (side-to-side, two consecutive sides and one isolated side) after n iterations.: the statement is false

The claim fails at the single instance n = 9. Every quantity in it is given by an
explicit, computable definition, so both sides can simply be evaluated at n = 9; they do not
satisfy the claimed relation, which refutes the universally quantified statement.

The proof specializes the claim to that instance and lets Lean evaluate it (`decide`).
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a253687.main) := by
  intro h
  -- the claim specialized to n = 9
  have hk := h 9
  -- evaluating both sides shows this instance is false
  revert hk
  decide
