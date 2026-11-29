import Mathlib

/-!
# Farthest pairs and the smallest enclosing circle

Source: https://mathoverflow.net/questions/500240
Credit: @marcusbuffett

Question (MathOverflow 500240). Conjecture: among all pairs of points of a finite set in the
Euclidean plane that are at maximal distance, there is at least one pair with both points on the
smallest enclosing circle of the set.

`main` states this conjecture.

Conventions:
* The plane is `EuclideanSpace ℝ (Fin 2)` with its Euclidean distance.
* A smallest enclosing circle of `S` is a circle (centre `c`, radius `r`) whose closed disc
  contains `S` and whose radius is at most that of every closed disc containing `S`.
* A pair `p, q ∈ S` is at maximal distance if `dist x y ≤ dist p q` for all `x, y ∈ S`.
-/

namespace OMA.S_mo_500240

/-- The circle with centre `c` and radius `r` is a smallest enclosing circle of `S`. -/
def IsSmallestEnclosingCircle (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Prop :=
  (∀ x ∈ S, dist x c ≤ r) ∧
    ∀ (c' : EuclideanSpace ℝ (Fin 2)) (r' : ℝ), (∀ x ∈ S, dist x c' ≤ r') → r ≤ r'

/-- The conjecture: some farthest pair of a finite nonempty planar set has both points on its
smallest enclosing circle. -/
theorem main : ∀ (S : Finset (EuclideanSpace ℝ (Fin 2))), S.Nonempty →
    ∀ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), IsSmallestEnclosingCircle S c r →
    ∃ p ∈ S, ∃ q ∈ S, (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ dist p q) ∧ dist p c = r ∧ dist q c = r := by
  sorry

end OMA.S_mo_500240
