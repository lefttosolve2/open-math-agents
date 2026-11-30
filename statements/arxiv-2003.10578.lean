import Mathlib

/-!
# Fujita and Strauss exponent comparison

Ning-An Lai, Nico Michele Schiavone, and Hiroyuki Takamura,
*Heat-like and wave-like lifespan estimates for solutions of semilinear damped wave
equations via a Kato's type lemma*, Section 3.4, positive initial functional case.
https://arxiv.org/abs/2003.10578

The comparison of the two growth polynomials determines the wave-like to heat-like
transition. The two alternatives distinguish whether the discriminant's square root
has already reached the spatial dimension.
-/

namespace OMA.S_arxiv_2003_10578

def gammaF (p d : ℝ) : ℝ := 2 - d * (p - 1)

def gammaS (p d : ℝ) : ℝ := 2 + (d + 1) * p - (d - 1) * p ^ 2

theorem main :
    ∀ (n : ℕ) (_ : 0 < n) (μ δ p : ℝ) (_ : 0 ≤ μ) (_ : 0 ≤ δ) (_ : 1 < p),
    gammaS p ((n : ℝ) + μ) < 2 * p * gammaF p ((n : ℝ) + (μ - 1 - √δ) / 2) ↔
      (n : ℝ) ≤ √δ ∨
        ((n : ℝ) - 2 < √δ ∧ √δ < (n : ℝ) ∧ p < 2 / ((n : ℝ) - √δ)) := by
  sorry

end OMA.S_arxiv_2003_10578
