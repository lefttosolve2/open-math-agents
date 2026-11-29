import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.GroupTheory.OrderOfElement

namespace OMA.S_mo_366714

-- MathOverflow 366714. For an integral short Weierstrass model and a rational point P of
-- infinite order, d(P) is the positive integer in the lowest-terms form x = u / d^2 of the
-- affine x-coordinate. The question is whether d(nP) is a quadratic nonresidue modulo all
-- but finitely many primes.
def curve (a b : ℤ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := (a : ℚ), a₆ := (b : ℚ) }

def denom {a b : ℤ} (P : WeierstrassCurve.Affine.Point (curve a b)) : ℕ :=
  match P with
  | .zero => 0
  | .some x _ _ => Nat.sqrt x.den

theorem main :
    ∀ a b : ℤ, ∀ P : WeierstrassCurve.Affine.Point (curve a b), addOrderOf P = 0 →
      ∃ S : Finset ℕ, ∀ p : ℕ, ∀ hp : Nat.Prime p, p ∉ S →
        ∃ n : ℕ, @legendreSym p ⟨hp⟩ (denom (n • P)) = -1 := by
  sorry

end OMA.S_mo_366714
