import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace OMA.S_mo_59448

open MeasureTheory

universe u

/-- Weighted Lebesgue measure `w(x) dx` restricted to a planar domain `Ω`. -/
noncomputable def weightedMeasure (Ω : Set (Fin 2 → ℝ)) (w : (Fin 2 → ℝ) → ℝ) :
    Measure (Fin 2 → ℝ) :=
  (volume.restrict Ω).withDensity fun x => ENNReal.ofReal (w x)

/-- Euclidean Laplacian `∂₀² u + ∂₁² u` of a complex-valued function on `ℝ²`. -/
noncomputable def laplacian (u : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) : ℂ :=
  ∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ u y (Pi.single i 1)) x (Pi.single i 1)

/-- Euclidean distance between two points of `ℝ²`. -/
noncomputable def euclidDist (x y : Fin 2 → ℝ) : ℝ :=
  Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)

/-- Corner-distance weight `dist(x, S)^(2β)` (with respect to the Euclidean distance on `ℝ²`). -/
noncomputable def cornerWeight (S : Finset (Fin 2 → ℝ)) (β : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (sInf (euclidDist x '' (S : Set (Fin 2 → ℝ)))) ^ (2 * β)

/-- Existence of an orthonormal basis of `L²_w(Ω; ℂ)` consisting of distributional
eigenfunctions of the Laplacian `Δ` corresponding to a bounded linear inverse `T = Δ⁻¹`
on `L²_w(Ω; ℂ)` (satisfying `T (Δ u) = u` on `C^∞_c(Ω)` and `T e_k = λ_k⁻¹ • e_k`). -/
def HasWeightedLaplacianONB (Ω : Set (Fin 2 → ℝ)) (w : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∃ (T : Lp ℂ 2 (weightedMeasure Ω w) →L[ℂ] Lp ℂ 2 (weightedMeasure Ω w))
    (ι : Type u)
    (e : HilbertBasis ι ℂ (Lp ℂ 2 (weightedMeasure Ω w)))
    (lam : ι → ℂ),
    (∀ (u : (Fin 2 → ℝ) → ℂ)
      (hu : MemLp u 2 (weightedMeasure Ω w))
      (hΔ : MemLp (laplacian u) 2 (weightedMeasure Ω w)),
      ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u → tsupport u ⊆ Ω →
      T (hΔ.toLp (laplacian u)) = hu.toLp u) ∧
    (∀ k : ι, lam k ≠ 0 ∧ T (e k) = (lam k)⁻¹ • e k ∧
      ∀ φ : (Fin 2 → ℝ) → ℂ,
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        ∫ x in Ω, (e k : (Fin 2 → ℝ) → ℂ) x * laplacian φ x =
          lam k * ∫ x in Ω, (e k : (Fin 2 → ℝ) → ℂ) x * φ x)

/-- Same as `HasWeightedLaplacianONB`, requiring all eigenvalues to be real (as holds for
the Dirichlet Laplacian on a bounded domain). -/
def HasRealWeightedLaplacianONB (Ω : Set (Fin 2 → ℝ)) (w : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∃ (T : Lp ℂ 2 (weightedMeasure Ω w) →L[ℂ] Lp ℂ 2 (weightedMeasure Ω w))
    (ι : Type u)
    (e : HilbertBasis ι ℂ (Lp ℂ 2 (weightedMeasure Ω w)))
    (lam : ι → ℝ),
    (∀ (u : (Fin 2 → ℝ) → ℂ)
      (hu : MemLp u 2 (weightedMeasure Ω w))
      (hΔ : MemLp (laplacian u) 2 (weightedMeasure Ω w)),
      ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u → tsupport u ⊆ Ω →
      T (hΔ.toLp (laplacian u)) = hu.toLp u) ∧
    (∀ k : ι, lam k ≠ 0 ∧ T (e k) = ((lam k : ℂ)⁻¹) • e k ∧
      ∀ φ : (Fin 2 → ℝ) → ℂ,
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        ∫ x in Ω, (e k : (Fin 2 → ℝ) → ℂ) x * laplacian φ x =
          (lam k : ℂ) * ∫ x in Ω, (e k : (Fin 2 → ℝ) → ℂ) x * φ x)

/-- Disproof target for MathOverflow 59448 (orthonormal basis of eigenvectors for the Laplacian
on a concave polygon in a weighted `L²_w` space).

Does there exist a planar domain `Ω ⊆ ℝ²` and a non-trivial corner/Kondratiev weight `w` such
that the weighted space `L²_w(Ω; ℂ)` admits an orthonormal basis of distributional Laplacian
eigenfunctions for a bounded linear inverse `T = Δ⁻¹`? We formulate the three-way disjunction:
1. A corner-distance weight `dist(x, S)^(2β)` on any nonempty open `Ω` with nonempty finite
   `S ⊆ Ωᶜ` and `β ≠ 0`.
2. A smooth (`C^∞`) measurable strictly positive weight `w` on any bounded connected open `Ω`
   vanishing toward the boundary (`∀ ε > 0, ∃ x ∈ Ω, w x < ε`), covering Kondratiev product
   weights and smoothed corner weights.
3. A non-constant smooth measurable strictly positive weight `w` on any connected open `Ω` with
   real eigenvalues (`HasRealWeightedLaplacianONB`). -/
theorem main :
    (∃ (Ω : Set (Fin 2 → ℝ)) (S : Finset (Fin 2 → ℝ)) (β : ℝ),
      IsOpen Ω ∧ Ω.Nonempty ∧ S.Nonempty ∧ (S : Set (Fin 2 → ℝ)) ⊆ Ωᶜ ∧ β ≠ 0 ∧
      HasWeightedLaplacianONB.{u} Ω (cornerWeight S β)) ∨
    (∃ (Ω : Set (Fin 2 → ℝ)) (w : (Fin 2 → ℝ) → ℝ),
      IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
      Measurable w ∧ ContDiffOn ℝ (⊤ : ℕ∞) w Ω ∧
      (∀ x ∈ Ω, 0 < w x) ∧ (∀ ε > 0, ∃ x ∈ Ω, w x < ε) ∧
      HasWeightedLaplacianONB.{u} Ω w) ∨
    (∃ (Ω : Set (Fin 2 → ℝ)) (w : (Fin 2 → ℝ) → ℝ),
      IsOpen Ω ∧ IsConnected Ω ∧ Measurable w ∧ ContDiffOn ℝ (⊤ : ℕ∞) w Ω ∧
      (∀ x ∈ Ω, 0 < w x) ∧ (∃ x ∈ Ω, ∃ y ∈ Ω, w x ≠ w y) ∧
      HasRealWeightedLaplacianONB.{u} Ω w) := by sorry

end OMA.S_mo_59448
