import OMAReductions.R_oeis_a402155_R1
import Mathlib

/-!
# Step `oeis-a402155.R1.H2.R1`: split off the empty range `N = 0`

`H2` of that reduction counts signs in the initial segment:

    ∀ N : ℕ, #(n ∈ Icc 1 N with a n < 0) ≤ #(n ∈ Icc 1 N with 0 < a n)

The split is by `N = 0` versus `N ≥ 1`, and `N = 0` is genuinely special because the range collapses:

* `H1` — `N = 0`. Then `Icc 1 0 = ∅`, so both filtered cardinalities are `0` and the claim reduces to `0 ≤ 0`.
  This branch holds for a purely set-theoretic reason and says nothing about `a`.
* `H2` — `N ≥ 1`. Here the range is nonempty and the claim has arithmetic content: it is the statement that in
  every nonempty initial segment the count of negative terms does not exceed the count of positive terms — i.e.
  that the sequence does not spend more time below zero than above it.

The branches are exhaustive and decidable, and the trivial branch is exactly the empty-range case, which the
general counting argument cannot address. `main` supplies the case by `by_cases`.
-/

-- Reduction oeis-a402155.R1.H2.R1 of step oeis-a402155.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a402155_R1_H2_R1

open OMA.S_oeis_a402155

/-- The empty range `N = 0`. -/
def H1 : Prop :=
  ∀ N : ℕ, N = 0 →
    ((Finset.Icc 1 N).filter (fun n => a n < 0)).card ≤
      ((Finset.Icc 1 N).filter (fun n => 0 < a n)).card

/-- The nonempty ranges `N ≥ 1`. -/
def H2 : Prop :=
  ∀ N : ℕ, N ≠ 0 →
    ((Finset.Icc 1 N).filter (fun n => a n < 0)).card ≤
      ((Finset.Icc 1 N).filter (fun n => 0 < a n)).card

theorem main : H1 → H2 → OMA.R_oeis_a402155_R1.H2 := by
  intro h1 h2 N
  by_cases h : N = 0
  · exact h1 N h
  · exact h2 N h

end OMA.R_oeis_a402155_R1_H2_R1
