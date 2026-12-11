import Mathlib

/-!
# Degree-weighted divisor sum for the genus-three boundary computation

Carl Lian, *d-elliptic loci in genus 2 and 3*, displayed arithmetic identity
at the end of the proof of Proposition 6.4.
https://arxiv.org/abs/2004.06768

The contributions indexed by positive factorizations of the degree are
weighted by the second factor. Their sum is expressed using the sums of
the cubes and the first powers of the divisors of the degree.
-/

namespace OMA.S_arxiv_2004_06768

theorem main : ∀ d : ℕ, 0 < d →
    (∑ p ∈ d.divisorsAntidiagonal, 48 * ((p.1 : ℤ) ^ 4 - 1) * (p.2 : ℤ)) =
      48 * ((d : ℤ) * (ArithmeticFunction.sigma 3 d : ℤ) -
        (ArithmeticFunction.sigma 1 d : ℤ)) := by
  sorry

end OMA.S_arxiv_2004_06768
