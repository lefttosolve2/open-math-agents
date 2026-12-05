import Mathlib

/-!
# A metric on isotropic convex bodies modulo the orthogonal group

Source: https://mathoverflow.net/questions/331587

Use volume-one isotropic position, with centroid zero and scalar covariance.
Give the space of bodies the Hausdorff metric. The distance between two
orthogonal equivalence classes is the least Hausdorff distance between their
representatives, and an orthogonal map attains this minimum. The projection
onto classes is continuous, open and a quotient map. This answers the
question about a natural topology.

For the literature on affine equivalence classes, see S. Antonyan and
N. Jonard-Pérez, “Affine group acting on hyperspaces of compact convex
subsets of Rⁿ”, Fundamenta Mathematicae 223 (2013), 99–136.
https://www.impan.pl/en/publishing-house/journals-and-series/fundamenta-mathematicae/all/223/2/88268/affine-group-acting-on-hyperspaces-of-compact-convex-subsets-of-mathbb-r-n

The construction represents each class by its compact set of orthogonal
images. These orbit sets lie in a second Hausdorff metric space. The proof
identifies that distance with optimal alignment of representatives.
-/

noncomputable section
open Set TopologicalSpace Metric MeasureTheory
open scoped RealInnerProductSpace
namespace OMA.S_mo_331587

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

abbrev Body (E : Type*) [TopologicalSpace E] := NonemptyCompacts E

def rotate (g : E ≃ₗᵢ[ℝ] E) (A : Body E) : Body E := A.map g g.continuous


abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Volume-one isotropic position: centered, with a scalar positive covariance form. -/
def IsIsotropic {n : ℕ} (A : Body (Space n)) : Prop :=
  Convex ℝ (A : Set (Space n)) ∧ (interior (A : Set (Space n))).Nonempty ∧
  volume (A : Set (Space n)) = 1 ∧
  (∀ u : Space n, (∫ x in (A : Set (Space n)), ⟪u,x⟫) = 0) ∧
  ∃ c : ℝ, 0 < c ∧ ∀ u : Space n,
    (∫ x in (A : Set (Space n)), ⟪u,x⟫ ^ 2) = c * ‖u‖^2

abbrev Normalized (n : ℕ) := {A : Body (Space n) // IsIsotropic A}

theorem main : ∀ n : ℕ, ∃ (Q : Type) (_ : MetricSpace Q) (q : Normalized n → Q),
    Topology.IsQuotientMap q ∧ IsOpenMap q ∧
    (∀ A B, q A = q B ↔ ∃ g : Space n ≃ₗᵢ[ℝ] Space n, rotate g B.val = A.val) ∧
    (∀ A B, ∃ g : Space n ≃ₗᵢ[ℝ] Space n, dist (q A) (q B) = dist A.val (rotate g B.val)) ∧
    (∀ A B (g : Space n ≃ₗᵢ[ℝ] Space n), dist (q A) (q B) ≤ dist A.val (rotate g B.val)) := by
  sorry

end OMA.S_mo_331587
