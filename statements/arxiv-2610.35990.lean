import Mathlib

/-!
# Quadratic reciprocity

Source: https://arxiv.org/abs/2610.35990, Theorem 1.

For distinct odd primes, the product of the two Legendre symbols is the
parity sign determined by their half-indices.
-/

namespace OMA.S_arxiv_2610_35990

theorem main : ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime], p ≠ 2 → q ≠ 2 → p ≠ q →
    legendreSym q p * legendreSym p q = (-1) ^ (p / 2 * (q / 2)) := by
  sorry

end OMA.S_arxiv_2610_35990