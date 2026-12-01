import Mathlib

open Polynomial Filter Finset
open scoped BigOperators Topology

/-!
MathOverflow 316816 asks for Richardson extrapolation of inverse-power and inverse-log terms.
After clearing the common log denominator, a geometric sequence of sample scales produces
polynomials times geometric sequences. The stated polynomial in the sample shift eliminates
all mixed terms through the chosen orders and is normalized on the leading coefficient.
See https://mathoverflow.net/questions/316816/.
-/

namespace OMA.S_mo_316816

abbrev Sequence := ℕ → ℝ

noncomputable def rate (ρ : ℕ) (k : ℕ) : ℝ := ((ρ : ℝ)⁻¹)^k

noncomputable def remainingFactors (ρ N T : ℕ) : ℝ[X] :=
  ∏ k ∈ Icc 1 N, (X - C (rate ρ k))^(T+1)

/-- Polynomial whose coefficients are the finite sampling weights before normalization. -/
noncomputable def filterPolynomial (ρ N T : ℕ) : ℝ[X] :=
  (X-1)^T * remainingFactors ρ N T

/-- Evaluation of the filter on the constant term after multiplication by `log(g)^T`. -/
noncomputable def normalization (ρ N T : ℕ) : ℝ :=
  (Real.log (ρ : ℝ))^T * (T.factorial : ℝ) * (remainingFactors ρ N T).eval 1

/-- The portion of the mixed expansion through inverse power `N` and inverse log power `T`. -/
noncomputable def model (N T : ℕ) (s : ℕ → ℕ → ℝ) (g : ℕ) : ℝ :=
  ∑ k ∈ range (N+1), ∑ t ∈ range (T+1),
    s k t / (g:ℝ)^k / (Real.log (g:ℝ))^t

noncomputable def sample (ρ T : ℕ) (b : Sequence) (g : ℕ) : Sequence :=
  fun j => (Real.log ((g * ρ^j : ℕ) : ℝ))^T * b (g * ρ^j)

/-- The extrapolation, using finitely many geometrically spaced values of `b`. -/
noncomputable def extrapolate (ρ N T : ℕ) (b : Sequence) (g : ℕ) : ℝ :=
  (∑ j ∈ (filterPolynomial ρ N T).support, (filterPolynomial ρ N T).coeff j * sample ρ T b g j) /
    normalization ρ N T

/-- Explicit propagated error for a pointwise input error bounded by `C/g^(N+1)`. -/
noncomputable def errorWeight (ρ N T g : ℕ) : ℝ :=
  (∑ j ∈ (filterPolynomial ρ N T).support,
    |(filterPolynomial ρ N T).coeff j| *
      (Real.log ((g * ρ^j : ℕ) : ℝ))^T / ((g * ρ^j : ℕ) : ℝ)^(N+1)) /
    normalization ρ N T

/-- Arbitrary-order logarithmic Richardson extrapolation, with a fully explicit finite
sampling scheme and a propagated remainder that tends to zero. -/
theorem main :
    ∀ (ρ N T g0 : ℕ), 1 < ρ → 2 ≤ g0 → ∀ (b : Sequence) (s : ℕ → ℕ → ℝ) (C : ℝ),
      (∀ g ≥ g0, |b g - model N T s g| ≤ C / (g:ℝ)^(N+1)) →
      (∀ g ≥ g0, |extrapolate ρ N T b g - s 0 0| ≤ C * errorWeight ρ N T g) ∧
      Tendsto (extrapolate ρ N T b) atTop (𝓝 (s 0 0)) := by
  sorry

end OMA.S_mo_316816
