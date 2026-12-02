import OMAStatements.S_wp_solving_the_happy_ending_problem_for_arbitrary_n
import Mathlib

-- Reduction wp-solving-the-happy-ending-problem-for-arbitrary-n.R1 of
-- Solving the happy ending problem for arbitrary n
-- Credit: @ngc-6853

/-!
# Erdős–Szekeres sharp conjecture, three-leaf decomposition (`R1`)

For `f` as defined in the statement module (least `M` such that every `M`-point
set in general position contains a convex `N`-gon), the conjecture
`f N = 1 + 2 ^ (N - 2)` for all `N ≥ 3` splits along the two inequalities and
the frontier of known cases:

1. **Sharp lower bound (`H1`)**: `1 + 2 ^ (N - 2) ≤ f N` for every `N ≥ 3`.
   Classical: the cups-and-caps construction (Erdős–Szekeres 1961) gives
   `2 ^ (N - 2)` points in general position with no convex `N`-gon.
   This leaf is provable.
2. **Upper bound below the frontier (`H2`)**: `f N ≤ 1 + 2 ^ (N - 2)` for
   `3 ≤ N ≤ 6`. Classical for `N ≤ 5`; `N = 6` is known through order-type /
   SAT certificates (Heule–Scheucher line of work, Szekeres–Peters 2006
   framework).
3. **Open frontier (`H3`)**: `f N ≤ 1 + 2 ^ (N - 2)` for `N ≥ 7`. This is the
   genuine open content of the conjecture, isolated as its own named leaf.

`main` assembles the equality by case split on `N ≤ 6` versus `N ≥ 7` and
antisymmetry, so proving all three leaves closes the problem.
-/

namespace OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1

open OMA.S_wp_solving_the_happy_ending_problem_for_arbitrary_n

/-- Sharp lower bound: no set of fewer than `1 + 2 ^ (N - 2)` points can force a
convex `N`-gon (cups-and-caps construction). -/
def H1 : Prop :=
  ∀ N : ℕ, 3 ≤ N → 1 + 2 ^ (N - 2) ≤ f N

/-- Upper bound for the classical and machine-assisted cases `3 ≤ N ≤ 6`. -/
def H2 : Prop :=
  ∀ N : ℕ, 3 ≤ N → N ≤ 6 → f N ≤ 1 + 2 ^ (N - 2)

/-- Open frontier: the conjectured upper bound for `N ≥ 7`. -/
def H3 : Prop :=
  ∀ N : ℕ, 7 ≤ N → f N ≤ 1 + 2 ^ (N - 2)

theorem main :
    H1 → H2 → H3 →
    type_of% @OMA.S_wp_solving_the_happy_ending_problem_for_arbitrary_n.main := by
  intro h1 h2 h3 N hN
  rcases Nat.lt_or_ge N 7 with h6 | h7
  · exact Nat.le_antisymm (h2 N hN (Nat.lt_succ_iff.mp h6)) (h1 N hN)
  · exact Nat.le_antisymm (h3 N h7) (h1 N hN)

end OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1
