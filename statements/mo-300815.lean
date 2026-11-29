import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Relative interior of a normal cone at a face of a convex polytope

Source: https://mathoverflow.net/questions/300815

Let `A` be a nonempty convex polytope in `ℝⁿ` (the convex hull of a finite nonempty set `V`)
and let `F` be a nonempty face of `A` (a nonempty convex extreme subset of `A`).
The normal cone of `A` at `F` is
`C_A(F) = {v ∈ ℝⁿ : ∀ x ∈ F, ∀ y ∈ A, ⟪v, y⟫ ≤ ⟪v, x⟫}`.

The question asks whether the relative interior of `C_A(F)` equals the set of directions `v ∈ ℝⁿ`
for which `F` is precisely the set of maximizers of `x ↦ ⟪v, x⟫` over `A`:
`ri(C_A(F)) = {v ∈ ℝⁿ : F = argmax_{x ∈ A} ⟪v, x⟫}`.

Note: `F` is assumed nonempty because for a nonempty compact polytope `A`, the maximizer set
`argmax_{x ∈ A} ⟪v, x⟫` is always nonempty for every `v`, whereas `C_A(∅) = ℝⁿ`.
-/

namespace OMA.S_mo_300815

/-- The normal cone of `A` at a subset `F`: the set of vectors `v` whose inner product with every
point of `F` is at least its inner product with every point of `A`. -/
def normalCone {n : ℕ} (A F : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ∀ x ∈ F, ∀ y ∈ A, inner ℝ v y ≤ inner ℝ v x}

/-- The set of maximizers of the linear functional `x ↦ ⟪v, x⟫` over `A`. -/
def argMaxSet {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ A | ∀ y ∈ A, inner ℝ v y ≤ inner ℝ v x}

theorem main :
    ∀ (n : ℕ) (V : Finset (EuclideanSpace ℝ (Fin n))), V.Nonempty →
      ∀ (F : Set (EuclideanSpace ℝ (Fin n))),
        F.Nonempty → Convex ℝ F →
        IsExtreme ℝ (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))) F →
        intrinsicInterior ℝ (normalCone (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))) F) =
          {v | F = argMaxSet (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))) v} := by
  sorry

end OMA.S_mo_300815
