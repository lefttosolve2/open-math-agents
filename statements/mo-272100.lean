import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Reduction of the Ellipsoidal Geodesic Area Integral to Elliptic Integrals

Source: https://mathoverflow.net/questions/272100

For an oblate ellipsoid with second eccentricity `e'` and geodesic parameter `k = e' cos α₀`
satisfying `0 < k ≤ e'`, Charles Karney's indefinite integral for the area between a geodesic
segment and the equator is

`∫ ((t(e'^2) - t(k^2 sin^2 σ)) / (e'^2 - k^2 sin^2 σ)) * (sin σ / 2) dσ`,

where `t(x) = x + √(x⁻¹ + 1) * arsinh(√x)`.

Following Liouville and Singer–Saunders–Caviness (`EL`-elementary extensions), we define the class
`IsEllipticElementaryOn s` of complex-valued functions on an open interval `s ⊆ ℝ` generated from
all complex constants and the variable `σ` under field operations, arbitrary algebraic functions,
exponentials, logarithms, and Legendre incomplete elliptic integrals of the first, second, and
third kinds (with arbitrary complex parameters and arbitrarily nested arguments from the class),
and ask whether Karney's integral admits such an antiderivative on any nonempty open subinterval
of `(0, π)` for any parameters `0 < k ≤ e'`.
-/

namespace OMA.S_mo_272100

/-- Karney's auxiliary function `t(x) = x + √(x⁻¹ + 1) * arsinh(√x)`. -/
noncomputable def karneyT (x : ℝ) : ℝ :=
  x + Real.sqrt (x⁻¹ + 1) * Real.arsinh (Real.sqrt x)

/-- The integrand `((t(e'^2) - t(k^2 sin^2 σ)) / (e'^2 - k^2 sin^2 σ)) * (sin σ / 2)` of the
geodesic area integral on an oblate ellipsoid. -/
noncomputable def geodesicAreaIntegrand (e' k σ : ℝ) : ℝ :=
  (karneyT (e' ^ 2) - karneyT (k ^ 2 * Real.sin σ ^ 2)) /
    (e' ^ 2 - k ^ 2 * Real.sin σ ^ 2) * (Real.sin σ / 2)

/-- Functions `ℝ → ℂ` on `s ⊆ ℝ` expressible by a finite tower of field operations, algebraic
extensions, exponentials, logarithms, and Legendre incomplete elliptic integrals of the first,
second, and third kinds (in Jacobi form, which also encompasses trigonometric Legendre forms via
`u = sin φ`, as well as real-valued expressions via coercion `ℝ → ℂ`). -/
inductive IsEllipticElementaryOn (s : Set ℝ) : (ℝ → ℂ) → Prop
  | const (c : ℂ) : IsEllipticElementaryOn s (fun _ => c)
  | var : IsEllipticElementaryOn s (fun σ => (σ : ℂ))
  | add {f g : ℝ → ℂ} :
      IsEllipticElementaryOn s f → IsEllipticElementaryOn s g →
      IsEllipticElementaryOn s (fun σ => f σ + g σ)
  | neg {f : ℝ → ℂ} :
      IsEllipticElementaryOn s f → IsEllipticElementaryOn s (fun σ => -f σ)
  | mul {f g : ℝ → ℂ} :
      IsEllipticElementaryOn s f → IsEllipticElementaryOn s g →
      IsEllipticElementaryOn s (fun σ => f σ * g σ)
  | inv {f : ℝ → ℂ} :
      IsEllipticElementaryOn s f → (∀ σ ∈ s, f σ ≠ 0) →
      IsEllipticElementaryOn s (fun σ => (f σ)⁻¹)
  | alg {d : ℕ} {coeff : Fin (d + 1) → ℝ → ℂ} {f : ℝ → ℂ} :
      (∀ j, IsEllipticElementaryOn s (coeff j)) →
      (∀ a b : ℝ, a < b → Set.Ioo a b ⊆ s → ∃ σ ∈ Set.Ioo a b, ∃ j, coeff j σ ≠ 0) →
      ContinuousOn f s →
      (∀ σ ∈ s, ∑ j : Fin (d + 1), coeff j σ * f σ ^ (j : ℕ) = 0) →
      IsEllipticElementaryOn s f
  | exp {u : ℝ → ℂ} :
      IsEllipticElementaryOn s u →
      IsEllipticElementaryOn s (fun σ => Complex.exp (u σ))
  | log {u u' f : ℝ → ℂ} :
      IsEllipticElementaryOn s u →
      (∀ σ ∈ s, u σ ≠ 0) →
      (∀ σ ∈ s, HasDerivAt u (u' σ) σ) →
      (∀ σ ∈ s, HasDerivAt f (u' σ / u σ) σ) →
      IsEllipticElementaryOn s f
  | ellipticFirst (m : ℂ) {u u' w f : ℝ → ℂ} :
      IsEllipticElementaryOn s u →
      (∀ σ ∈ s, w σ ^ 2 = (1 - u σ ^ 2) * (1 - m * u σ ^ 2)) →
      (∀ σ ∈ s, w σ ≠ 0) →
      (∀ σ ∈ s, HasDerivAt u (u' σ) σ) →
      (∀ σ ∈ s, HasDerivAt f (u' σ / w σ) σ) →
      IsEllipticElementaryOn s f
  | ellipticSecond (m : ℂ) {u u' w f : ℝ → ℂ} :
      IsEllipticElementaryOn s u →
      (∀ σ ∈ s, w σ ^ 2 = (1 - u σ ^ 2) * (1 - m * u σ ^ 2)) →
      (∀ σ ∈ s, w σ ≠ 0) →
      (∀ σ ∈ s, HasDerivAt u (u' σ) σ) →
      (∀ σ ∈ s, HasDerivAt f ((1 - m * u σ ^ 2) * u' σ / w σ) σ) →
      IsEllipticElementaryOn s f
  | ellipticThird (n m : ℂ) {u u' w f : ℝ → ℂ} :
      IsEllipticElementaryOn s u →
      (∀ σ ∈ s, w σ ^ 2 = (1 - u σ ^ 2) * (1 - m * u σ ^ 2)) →
      (∀ σ ∈ s, w σ ≠ 0) →
      (∀ σ ∈ s, 1 - n * u σ ^ 2 ≠ 0) →
      (∀ σ ∈ s, HasDerivAt u (u' σ) σ) →
      (∀ σ ∈ s, HasDerivAt f (u' σ / ((1 - n * u σ ^ 2) * w σ)) σ) →
      IsEllipticElementaryOn s f

/-- The indefinite integral of `geodesicAreaIntegrand e' k` is expressible in terms of elementary
functions and incomplete elliptic integrals on some nonempty open subinterval `(a, b) ⊆ (0, π)`. -/
def HasEllipticIntegralAntiderivative (e' k : ℝ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ Real.pi ∧
    ∃ F : ℝ → ℂ, IsEllipticElementaryOn (Set.Ioo a b) F ∧
      ∀ σ ∈ Set.Ioo a b, HasDerivAt F (geodesicAreaIntegrand e' k σ : ℂ) σ

/-- Whether Karney's indefinite geodesic area integral can be expressed in terms of elementary
functions and incomplete elliptic integrals for some oblate ellipsoid parameters `0 < k ≤ e'`. -/
theorem main :
    ∃ e' k : ℝ, 0 < k ∧ k ≤ e' ∧ HasEllipticIntegralAntiderivative e' k := by
  sorry

end OMA.S_mo_272100
