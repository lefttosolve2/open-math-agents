import Mathlib

/-!
# Higher-dimensional analogue of the Erdős–Ulam problem

Source: https://mathoverflow.net/questions/484679
Listed on the desk as https://lefttosolve.com/p/mo-484679

The Erdős–Ulam problem asks whether the plane contains a dense subset in which every
pairwise distance is a rational number. It is open; a negative answer would follow from the
Bombieri–Lang conjecture or from the abc conjecture. The question asks about the status of
the analogous problem in `ℝⁿ` for `n ≥ 3`: is there a dense subset of `ℝⁿ` with all pairwise
distances rational? The poster notes that the problem might be settled in some higher dimension
without saying anything about the plane.

Which part is stated. The source poses one yes/no question for each dimension `n ≥ 3` and
gives no conjectured answer. `main` states the question in its natural universal affirmative
reading: for EVERY `n ≥ 3` there is a dense subset of `ℝⁿ` whose points are at pairwise
rational distances. A proof answers the question yes in every dimension `n ≥ 3`. A single
dimension `n ≥ 3` in which no such set exists refutes this reading. The planar case `n = 2` is
not part of this question; it is the separate statement `ErdosUlamProblem.erdos_ulam_problem`
in formal-conjectures (`FormalConjectures/Wikipedia/ErdosUlamProblem.lean`), whose form this
file follows.

Conventions.
- `ℝⁿ` is `EuclideanSpace ℝ (Fin n)`, so `dist` is the Euclidean distance (not the sup
  distance of `Fin n → ℝ`) and "dense" is `Dense` for the usual topology.
- "All pairwise distances rational": for all `p q ∈ S` there is `r : ℚ` with `dist p q = r`.
  The case `p = q` is harmless, since `dist p p = 0` is rational.
-/

namespace OMA.S_mo_484679

/-- A set of points of `ℝⁿ` has pairwise rational distances if the Euclidean distance between
any two of its points is a rational number. -/
def PairwiseRationalDistances {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∃ r : ℚ, dist p q = (r : ℝ)

/-- For every `n ≥ 3` there is a dense subset of `ℝⁿ` whose points are at pairwise rational
distances. -/
theorem main :
    ∀ n : ℕ, 3 ≤ n →
      ∃ S : Set (EuclideanSpace ℝ (Fin n)), Dense S ∧ PairwiseRationalDistances S := by
  sorry

end OMA.S_mo_484679
