import OMAStatements.S_oeis_a178791
import Mathlib

/-!
# A178791: arithmetic mean of (2k+1)(-1)^k A_k, where A_k are the Apéry numbers A005259: the statement is false

The claim (the claim number 2 of 4) fails at the single instance n = 5. Every quantity in it is given by an
explicit, computable definition, so both sides can simply be evaluated at n = 5; they do not
satisfy the claimed relation, which refutes the universally quantified statement.

The proof specializes the claim to that instance and lets Lean evaluate it (`decide`).
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a178791.main) := by
  intro h
  -- the claim specialized to n = 5
  have hk := h.2.1 5
  -- evaluating both sides shows this instance is false
  revert hk
  decide
