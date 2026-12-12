import OMAStatements.S_oeis_a354727

-- Reduction oeis-a354727.R1 of A354727: a(1) = 1; for n > 1, a(n) is the smallest positive number that has not yet appeared that shares a factor with a(n-1) and the difference a(n) - a(n-1) is distinct from all previous differences
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The two Shannon conjectures of A354727, separated

The OEIS entry states two independent claims about the sequence of A354727, and the pinned
statement (`OMA.S_oeis_a354727.main`) is their conjunction:

* `H1` — the sequence is a permutation of the positive integers (Shannon, Jun 2022). This is a
  global surjectivity statement about the greedy rule: every positive integer is eventually taken.
* `H2` — the fixed points are among `1, 2, 15, 32, 100, 115, 300, 720`. This is a classification of
  the solutions of `a n = n`; in the first 100000 terms those are exactly the fixed points, and the
  entry says it is plausible that no more exist.

The two claims are logically independent: `H1` says nothing about `a n = n`, and `H2` is vacuous for
a sequence that is not injective on the positive integers (it only constrains the indices where the
value happens to repeat the index). Splitting them lets the global `BijOn` claim and the fixed-point
classification be attacked, and refuted, separately.
-/

namespace OMA.R_oeis_a354727_R1

open OMA.S_oeis_a354727

/-- Shannon's conjecture: A354727 is a permutation of the positive integers. -/
def H1 : Prop :=
  Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- The fixed points of A354727 are among the eight found in the first 100000 terms. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → a n = n → n ∈ ({1, 2, 15, 32, 100, 115, 300, 720} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354727.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a354727_R1
