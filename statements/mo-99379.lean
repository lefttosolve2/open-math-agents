import Mathlib

/-! Source: https://mathoverflow.net/questions/99379 -/

namespace OMA.S_mo_99379

open Polynomial

/-- The Taylor series of a Gaussian hypergeometric function at the argument lz. -/
noncomputable def gauss (a b c l : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => ordinaryHypergeometricCoefficient a b c n * l ^ n

/-- The Taylor series of a generalized hypergeometric function at the argument lz. -/
noncomputable def generalized {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (l : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n =>
    (∏ i, (ascPochhammer ℂ n).eval (a i)) /
      ((n.factorial : ℂ) * ∏ j, (ascPochhammer ℂ n).eval (b j)) * l ^ n

/-- The product has explicit Cauchy coefficients and in general is no single generalized hypergeometric series at a rescaled argument. -/
theorem main : (∀ (a b c d e f l μ : ℂ) (n : ℕ),
    PowerSeries.coeff n (gauss a b c l * gauss d e f μ) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        (ordinaryHypergeometricCoefficient a b c ij.1 * l ^ ij.1) *
        (ordinaryHypergeometricCoefficient d e f ij.2 * μ ^ ij.2)) ∧
  ¬ (∀ (a b c d e f l μ : ℂ),
      (∀ n : ℕ, c ≠ -(n : ℂ) ∧ f ≠ -(n : ℂ)) → l ≠ 0 → μ ≠ 0 →
      ∃ (p q : ℕ) (u : Fin p → ℂ) (v : Fin q → ℂ) (κ : ℂ),
        gauss a b c l * gauss d e f μ = generalized u v κ) := by sorry

end OMA.S_mo_99379
