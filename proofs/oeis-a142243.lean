import OMAStatements.S_oeis_a142243
import Mathlib

/-!
# A142243: Triangle T(n,k) = binomial(2*n,k) *binomial(2*n-2*k,n-k), read by rows; 0<=k<=n.: the statement is false

The claim fails at the single instance n = 3. Every quantity in it is given by an
explicit, computable definition, so both sides can simply be evaluated at n = 3; they do not
satisfy the claimed relation, which refutes the universally quantified statement.

The proof specializes the claim to that instance and lets Lean evaluate it (`decide`).
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a142243.main) := by
  intro h
  -- the claim specialized to n = 3
  have hk := h 3
  -- evaluating both sides shows this instance is false
  revert hk
  decide
