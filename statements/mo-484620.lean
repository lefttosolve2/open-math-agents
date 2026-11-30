import Mathlib

/-!
# Orders of points over powers of the Legendre parameter

Source: aya, https://mathoverflow.net/questions/484620 (22 December 2024).
The explicit yes/no question is whether all the indicated orders on an ordinary
Legendre curve are prime to its odd characteristic. We use the equivalent
characterization of ordinary elliptic curves over an algebraically closed field
of characteristic `p`: there is a nonzero geometric point killed by `p`.
The ramified double cover is the x-coordinate; both signs are included.
-/

namespace OMA.S_mo_484620

open scoped Classical

def legendre {K : Type*} [Field K] (l : K) : WeierstrassCurve K :=
  ⟨0, -(1+l), 0, l, 0⟩

theorem main : ∀ (p : ℕ) [hp : Fact p.Prime], p ≠ 2 →
    ∀ (l : AlgebraicClosure (ZMod p)), l ≠ 0 → l ≠ 1 →
    (∃ T : (legendre l).toAffine.Point, T ≠ 0 ∧ p • T = 0) →
    ∀ (n : ℕ) (x y : AlgebraicClosure (ZMod p))
      (h : (legendre l).toAffine.Nonsingular x y),
      (x = l ^ n ∨ x = -(l ^ n)) →
      Nat.Coprime p (addOrderOf (WeierstrassCurve.Affine.Point.some x y h)) := by
  sorry

end OMA.S_mo_484620
