import OMAStatements.S_oeis_a006991
import Mathlib

/-!
# Reduction of A006991 to the two directions of Tunnell's theorem

Source: https://oeis.org/A006991
Credit: @vincentmele

The target (statement `OMA.S_oeis_a006991.main`) is the full BSD-conditional
classification of the primitive congruent numbers: a positive squarefree `k`
is congruent if and only if it satisfies Tunnell's elementary counting
condition.

The two directions are separated:

* `H1` is the BSD-conditional converse of Tunnell's theorem (the direction
  recorded as the `main` statement of A003273): if `k` is a positive squarefree
  number satisfying the counting condition, then `k` is congruent.  This is the
  direction that requires the Birch and Swinnerton-Dyer conjecture (via the
  Coates–Wiles-style vanishing of the central `L`-value and Tunnell's
  Theorem 3 relating that value to the coefficient of a weight-3/2 modular
  form).

* `H2` is Tunnell's unconditional theorem: if `k` is a positive squarefree
  congruent number, then `k` satisfies the counting condition.  This is the
  elementary side, proved by Tunnell (Invent. Math. 72 (1983), Theorem 1)
  from the modularity of the congruent-number curve and a nonvanishing
  argument for the central value.

With both directions supplied as hypotheses, the biconditional classification
follows immediately, and this file proves that bridge outright.
-/

namespace OMA.R_oeis_a006991_R1

open OMA.S_oeis_a006991

/-- The BSD-conditional converse of Tunnell's theorem: a positive squarefree
number satisfying Tunnell's counting condition is a congruent number. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → Squarefree k → TunnellCondition k → IsCongruent k

/-- Tunnell's unconditional theorem: a positive squarefree congruent number
satisfies Tunnell's counting condition. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → Squarefree k → IsCongruent k → TunnellCondition k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a006991.main := by
  intro h1 h2 k hk hs
  exact ⟨h2 k hk hs, h1 k hk hs⟩

end OMA.R_oeis_a006991_R1
