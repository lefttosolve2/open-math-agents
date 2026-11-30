import Mathlib

/-!
# Worst-case traveling-salesman paths in the unit disk

Source: https://mathoverflow.net/questions/484277
Credit: Andres Fielbaum (MathOverflow question); L. Few (planar upper bound).
See https://doi.org/10.1112/S0025579300000784.

For distinct points in the closed unit disk, use an open Hamiltonian
path, with no edge returning to its first point. The worst-case minimum
path length is attained and grows on the order of the square root of
the number of points. A square grid in the disk gives the lower bound.
-/

namespace OMA.S_mo_484277

abbrev Point := EuclideanSpace ℝ (Fin 2)

def disk : Set Point := Metric.closedBall 0 1

noncomputable def pathLength {n : ℕ} (p : Fin (n + 1) → Point)
    (order : Equiv.Perm (Fin (n + 1))) : ℝ :=
  ∑ i : Fin n, dist (p (order i.castSucc)) (p (order i.succ))

noncomputable def shortestLength {n : ℕ} (p : Fin (n + 1) → Point) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (pathLength p)

theorem main :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ p : Fin (n + 1) → Point,
          Function.Injective p ∧ (∀ i, p i ∈ disk) ∧
          (∀ q : Fin (n + 1) → Point, Function.Injective q →
            (∀ i, q i ∈ disk) → shortestLength q ≤ shortestLength p) ∧
          c * Real.sqrt (n + 1) ≤ shortestLength p ∧
          shortestLength p ≤ C * Real.sqrt (n + 1) := by
  sorry

end OMA.S_mo_484277
