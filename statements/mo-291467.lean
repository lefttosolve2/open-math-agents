import Mathlib

/-!
# A weak strong regularity lemma

MathOverflow question by gowers. <https://mathoverflow.net/questions/291467>

A pair of vertex sets is regular in the sense of Mathlib's `SimpleGraph.IsUniform`.
The pair is disjoint and its two sides have densities at least `1 / k` in the whole graph.
The tolerance `ε k` can depend on that inverse density scale through an arbitrary positive
rule. This also covers a positive tolerance that is nondecreasing in the two side densities
by using its value at `(1 / k, 1 / k)`.

The quantitative question is expressed as a bound `K`, depending on the tolerance rule,
such that some `k ≤ K` works in every sufficiently large graph. The bounds on the sizes of
the two sides force both sides to be nonempty and give a positive density lower bound uniform
in the graph size.
-/

namespace OMA.S_mo_291467

theorem main :
    ∀ ε : ℕ → ℝ, (∀ k : ℕ, 0 < k → 0 < ε k) →
      ∃ K N : ℕ, ∀ n : ℕ, 0 < n → N ≤ n →
        ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          ∃ (k : ℕ) (A B : Finset (Fin n)),
            0 < k ∧ k ≤ K ∧ Disjoint A B ∧ n ≤ k * A.card ∧ n ≤ k * B.card ∧
              G.IsUniform (ε k) A B := by
  sorry

end OMA.S_mo_291467
