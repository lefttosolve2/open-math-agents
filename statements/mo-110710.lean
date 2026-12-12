import Mathlib

/-!
# `ũ = 0` a.e. on `Γ`?

Source: https://mathoverflow.net/questions/110710
Credit: @SirMacke

The question: let `Ω ⊂ ℝⁿ` be a bounded domain, `u ∈ H¹₀(Ω)` and `ũ ∈ L²(Ω)` with
`∫_Ω ∇u · ∇v = ∫_Ω ũ v` for every `v ∈ C₀^∞(Ω)`. If `Γ` is a set of positive measure with `∇u = 0`
a.e. on `Γ`, show that `ũ = 0` a.e. on `Γ`.

READING CHOICES (every choice made turning the source into Lean, one per line):
- `main` states the claim of the main question (the linear case, `p = 2`). The p-Laplacian and
  Φ-Laplacian variants in the edits are motivation and are not stated. The request to avoid
  `ũ = -Δu` concerns the method of proof, not the statement.
- `ℝⁿ` is `EuclideanSpace ℝ (Fin n)` with Lebesgue measure `volume`, for every `n`.
- A bounded domain is a nonempty open connected bounded set: `IsOpen Ω`, `IsConnected Ω`,
  `Bornology.IsBounded Ω`.
- `C₀^∞(Ω)` (test functions) are the smooth real functions with compact support contained in `Ω`
  (`IsTestFn Ω v`: `ContDiff ℝ ∞ v`, `HasCompactSupport v`, `tsupport v ⊆ Ω`).
- `u ∈ H¹₀(Ω)` with weak gradient `Du` (`MemH01 Ω u Du`): `u` and `Du` are in `L²(Ω)`, `Du` is the weak
  gradient of `u` in `Ω` (integration by parts against every test function, coordinate by
  coordinate), and `u` is the `H¹(Ω)`-limit of test functions (`H¹₀(Ω)` is the closure of `C₀^∞(Ω)`
  in `H¹(Ω)`). The second condition implies the first; both are kept for readability.
  `∇u` in the source is this weak gradient `Du`.
- `ũ ∈ L²(Ω)`: `MemLp ũ 2 (volume.restrict Ω)`. The identity is required for every test function, with
  `∇v` the classical gradient `gradient v` and `∇u · ∇v` the Euclidean inner product.
- `Γ` is a measurable subset of `Ω` (the source implicitly works in `Ω`, where `ũ` is defined) with
  `0 < volume Γ`. "a.e. `x ∈ Γ`" is almost everywhere for `volume.restrict Γ`.
-/

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace OMA.S_mo_110710

/-- `v ∈ C₀^∞(Ω)`: smooth with compact support contained in `Ω`. -/
def IsTestFn {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    Prop :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ Ω

/-- `u ∈ H¹₀(Ω)` with weak gradient `Du`. -/
def MemH01 {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧ MemLp Du 2 (volume.restrict Ω) ∧
  -- `Du` is the weak gradient of `u` in `Ω`
  (∀ φ, IsTestFn Ω φ → ∀ i : Fin n,
    ∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) = -∫ x in Ω, Du x i * φ x) ∧
  -- `u` is the `H¹(Ω)`-limit of test functions
  (∃ φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ, (∀ k, IsTestFn Ω (φ k)) ∧
    Filter.Tendsto (fun k => eLpNorm (fun x => φ k x - u x) 2 (volume.restrict Ω))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k => eLpNorm (fun x => gradient (φ k) x - Du x) 2 (volume.restrict Ω))
      Filter.atTop (nhds 0))

/-- If `∫_Ω ∇u · ∇v = ∫_Ω ũ v` for all test functions `v`, and `∇u = 0` a.e. on a set `Γ` of positive
measure, then `ũ = 0` a.e. on `Γ`. -/
theorem main :
    ∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))), IsOpen Ω → IsConnected Ω →
      Bornology.IsBounded Ω →
    ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (ũ : EuclideanSpace ℝ (Fin n) → ℝ),
      MemH01 Ω u Du → MemLp ũ 2 (volume.restrict Ω) →
      (∀ v, IsTestFn Ω v → ∫ x in Ω, ⟪Du x, gradient v x⟫ = ∫ x in Ω, ũ x * v x) →
    ∀ Γ : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet Γ → Γ ⊆ Ω → 0 < volume Γ →
      (∀ᵐ x ∂(volume.restrict Γ), Du x = 0) →
      ∀ᵐ x ∂(volume.restrict Γ), ũ x = 0 := by
  sorry

end OMA.S_mo_110710
