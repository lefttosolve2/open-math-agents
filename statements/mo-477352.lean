import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The extra-coordinate diagonal of a product resolvent

Source https://mathoverflow.net/questions/477352
Question by zarathustra. Argument and formalization by @siddsg7.

Use the self-adjoint functional calculus reading of the question. Fix any
self-adjoint realization A of the base wave operator and take the product
realization with d²/dy². A realization matters on an incomplete manifold.
The spectral theorem represents A by multiplication by a real variable r,
with arbitrary spectral measure and multiplicity. Fourier transformation
in y then represents the product shift by r - z - ξ². We give the identities
of multipliers on the entire real line, so no discrete spectrum is needed.

K r t is the multiplier of the operator-valued kernel at t = y - y'.
The partial Fourier transform condition identifies it as the kernel of
the inverse. The continuous, uniformly bounded family gives unambiguous
slices as bounded base operators, hence as distribution kernels in x,x'.
The base inverse is minus four times the composition of the equal-y slice
with itself. This uses the product inverse only to the first power.
For comparison the slice of the product inverse squared involves *convolution*
in the extra variable, and has a different multiplier, computed below.
No pointwise restriction of a singular distribution to x = x' is intended.
-/

namespace OMA.S_mo_477352

open MeasureTheory

noncomputable def root (z : ℂ) (r : ℝ) : ℂ := (z - r) ^ (2⁻¹ : ℂ)

/-- Angular-frequency convention in the added coordinate. -/
noncomputable def wave (ξ t : ℝ) : ℂ := Complex.exp (-Complex.I * ξ * t)

/-- Composition with the multiplier m in a spectral representation. -/
noncomputable def act {X : Type*} (s : X → ℝ) (m : ℝ → ℂ) (v : X → ℂ) (x : X) : ℂ :=
  m (s x) * v x

/-- Weak kernel statement, tested on every scalar spectral measure.
Take μ(B) = ⟨v,E_A(B)v⟩ and polarize for general matrix coefficients.
At ξ = 0 this also proves the first integral formula in the question. -/
def WeakRelation (z : ℂ) (K : ℝ → ℝ → ℂ) : Prop :=
  ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
    Continuous (fun t => ∫ r, K r t ∂μ) ∧
    ∀ ξ : ℝ, Integrable (fun t => (∫ r, K r t ∂μ) * wave ξ t) ∧
      (∫ t : ℝ, (∫ r, K r t ∂μ) * wave ξ t) =
        ∫ r : ℝ, ((r : ℂ) - z - (ξ : ℂ) ^ 2)⁻¹ ∂μ

def Claim : Prop :=
  ∀ z : ℂ, 0 < z.im → ∃ K : ℝ → ℝ → ℂ,
    Continuous (Function.uncurry K) ∧
    (∀ r t, K r t = -1 / (2 * root z r) * Complex.exp (-root z r * |t| : ℂ)) ∧
    (∀ r t, ‖K r t‖ ≤ 1 / (2 * Real.sqrt z.im)) ∧
    (∀ r ξ, Integrable (fun t => K r t * wave ξ t) ∧
      (∫ t : ℝ, K r t * wave ξ t) = ((r : ℂ) - z - (ξ : ℂ) ^ 2)⁻¹) ∧
    WeakRelation z K ∧
    (∀ r, (∫ t : ℝ, K r t) = ((r : ℂ) - z)⁻¹) ∧
    (∀ (X : Type) (s : X → ℝ) (v : X → ℂ),
      let D := act s (fun r => K r 0)
      act s (fun r => ((r : ℂ) - z)⁻¹) v = (-4 : ℂ) • D (D v)) ∧
    (∀ r, (∫ t : ℝ, K r t * K r (-t)) = 1 / (4 * root z r ^ 3) ∧
      (∫ t : ℝ, K r t * K r (-t)) ≠ (K r 0) ^ 2)

theorem main : Claim := by
  sorry

end OMA.S_mo_477352
