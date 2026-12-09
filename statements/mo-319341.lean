/-
Source: https://mathoverflow.net/questions/319341
Orthonormal bases of multi-dimensional Sobolev spaces of different orders without reproducing
kernel: existence of aligned rescaled orthonormal bases on every bounded open domain in ℝ^d
(for all s₁, s₂ ≥ 0, including the non-reproducing-kernel regime s ≤ d / 2), together with
impossibility on unbounded ℝ^d whenever s₁ ≠ s₂.
-/

import Mathlib

open MeasureTheory Filter Topology
open scoped FourierTransform ComplexInnerProductSpace ENNReal SchwartzMap

namespace OMA.S_mo_319341

/-- `d`-dimensional Euclidean space `ℝ^d`. -/
abbrev Rd (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The Bessel-potential Fourier weight `(1 + ‖ξ‖^2)^s`. -/
noncomputable def sobWeight (d : ℕ) (s : ℝ) (ξ : Rd d) : ℝ :=
  (1 + ‖ξ‖ ^ 2) ^ s

/-- The weighted Lebesgue measure `(1 + ‖ξ‖^2)^s dξ` on frequency space `ℝ^d`. -/
noncomputable def sobMeasure (d : ℕ) (s : ℝ) : Measure (Rd d) :=
  volume.withDensity (fun ξ => ENNReal.ofReal (sobWeight d s ξ))

/-- The fractional Sobolev Hilbert space `H^s(ℝ^d)` in Fourier coordinates. -/
abbrev SobolevRd (d : ℕ) (s : ℝ) : Type :=
  Lp (α := Rd d) ℂ 2 (sobMeasure d s)

/-- Elements of `H^s(ℝ^d)` whose physical-space inverse Fourier transform vanishes a.e. on `Ω`. -/
def vanishSet (d : ℕ) (s : ℝ) (Ω : Set (Rd d)) : Set (SobolevRd d s) :=
  {u | ∃ f : Lp (α := Rd d) ℂ 2 volume,
    (u : Rd d → ℂ) =ᵐ[volume] (Lp.fourierTransformₗᵢ (Rd d) ℂ f : Rd d → ℂ) ∧
    (f : Rd d → ℂ) =ᵐ[volume.restrict Ω] (0 : Rd d → ℂ)}

/-- The restriction Sobolev Hilbert space `H^s(Ω)`, realized as the orthogonal complement
of functions vanishing a.e. on `Ω` (canonically isometric to `H^s(ℝ^d) / Z_s(Ω)`). -/
abbrev SobolevOpen (d : ℕ) (s : ℝ) (Ω : Set (Rd d)) : Type :=
  (Submodule.span ℂ (vanishSet d s Ω))ᗮ

/-- `H^{s₁}(Ω)` and `H^{s₂}(Ω)` possess aligned orthonormal bases differing only by positive
real rescaling of magnitudes in `L^2(Ω)`. -/
def HasAlignedSobolevBases (d : ℕ) (Ω : Set (Rd d)) (s₁ s₂ : ℝ) : Prop :=
  ∃ (ι : Type) (e₁ : HilbertBasis ι ℂ (SobolevOpen d s₁ Ω))
    (e₂ : HilbertBasis ι ℂ (SobolevOpen d s₂ Ω)) (c : ι → ℝ),
    (∀ i, 0 < c i) ∧
    ∀ i, ∃ (f₁ f₂ : Lp (α := Rd d) ℂ 2 volume),
      ((e₁ i : SobolevRd d s₁) : Rd d → ℂ) =ᵐ[volume]
        (Lp.fourierTransformₗᵢ (Rd d) ℂ f₁ : Rd d → ℂ) ∧
      ((e₂ i : SobolevRd d s₂) : Rd d → ℂ) =ᵐ[volume]
        (Lp.fourierTransformₗᵢ (Rd d) ℂ f₂ : Rd d → ℂ) ∧
      (f₂ : Rd d → ℂ) =ᵐ[volume.restrict Ω] fun x => (c i : ℂ) * f₁ x


/-- Main statement (MathOverflow 319341): for every dimension `d ≥ 1` and all Sobolev orders
`s₁, s₂ ≥ 0` (without requiring the reproducing-kernel threshold `s > d / 2`), `H^{s₁}(Ω)` and
`H^{s₂}(Ω)` possess aligned rescaled orthonormal bases on every bounded open set `Ω ⊆ ℝ^d`,
whereas on unbounded `Ω = ℝ^d` no such aligned bases exist whenever `s₁ ≠ s₂`. -/
theorem main :
    (∀ (d : ℕ), 1 ≤ d → ∀ (Ω : Set (Rd d)), IsOpen Ω → Bornology.IsBounded Ω →
      ∀ (s₁ s₂ : ℝ), 0 ≤ s₁ → 0 ≤ s₂ → HasAlignedSobolevBases d Ω s₁ s₂) ∧
    (∀ (d : ℕ), 1 ≤ d → ∀ (s₁ s₂ : ℝ), 0 ≤ s₁ → 0 ≤ s₂ → s₁ ≠ s₂ →
      ¬ HasAlignedSobolevBases d Set.univ s₁ s₂) := by sorry

end OMA.S_mo_319341
