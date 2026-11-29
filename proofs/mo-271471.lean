import OMAStatements.S_mo_271471
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Disproof of MO 271471 (maximum of a sum of two binomial tails)

We refute the conjectured inequality by evaluating both sides at `n = 4`,
`d = 1 / 10`, and `p = 1 / 5`. At these parameters:

* `score 4 (1 / 5) (1 / 10) = 12421 / 10000 = 1.2421`,
* `score 4 ((1 - 1 / 10) / 2) (1 / 10) = score 4 (9 / 20) (1 / 10) = 97443 / 80000 = 1.2180375`.

Since `12421 / 10000 > 97443 / 80000`, the symmetric midpoint `p = (1 - d) / 2`
does not maximize `score n p d` for even `n`.
-/

open OMA.S_mo_271471

/-- The counterexample `n = 4`, `d = 1 / 10`, `p = 1 / 5` violates the conjectured
upper bound `score n p d ≤ score n ((1 - d) / 2) d`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_271471.main) := by
  intro h
  have hle :=
    h 4 ⟨2, rfl⟩ (1 / 10) (by norm_num) (by norm_num) (1 / 5) (by norm_num) (by norm_num)
  norm_num [score, mass, Finset.sum_range_succ, Nat.choose] at hle
