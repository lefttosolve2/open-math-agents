import Mathlib

/-!
# The lattice given by the divisor weight equations

Boris Kruglikov and Eivind Schneider, *Invariant divisors and equivariant
line bundles*, equation (17) and the weight-lattice computation in Remark 6.
https://arxiv.org/abs/2404.19439

The transition conditions in (17) and the integrality of the two
meromorphic exponents in Remark 6 pick out precisely the integral span
of (3,-3) and (2,0) in the complex weight coordinates.
-/

namespace OMA.S_arxiv_2404_19439

def IsIntegral (z : ℂ) : Prop := ∃ m : ℤ, z = m

theorem main : ∀ a b : ℂ,
    (IsIntegral b ∧ IsIntegral ((3 * a + b) / 2) ∧
      IsIntegral (2 * a - b) ∧ IsIntegral ((b - 3 * a) / 6)) ↔
    ∃ x y : ℤ, a = 3 * (x : ℂ) + 2 * (y : ℂ) ∧ b = -3 * (x : ℂ) := by
  sorry

end OMA.S_arxiv_2404_19439
