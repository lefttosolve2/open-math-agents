import Mathlib

/-!
# Hausdorff Measure on the Affine Grassmannian

Source: https://mathoverflow.net/questions/489505/hausdorff-measure-on-the-affine-grassmannian
Credit: @bufoproover

An affine k-plane in ℝⁿ has a unique representation as V + a, where V is a
k-dimensional linear subspace and a belongs to Vᗮ. The source uses this
decomposition to write the invariant measure as the invariant measure on the
linear Grassmannian times (n - k)-dimensional Hausdorff measure in the fiber.
Motivated by the top-dimensional case, it asks whether, for
0 < s < (k + 1)(n - k), the s-dimensional Hausdorff measure on the affine
Grassmannian is a constant multiple of the product of t₁-dimensional Hausdorff
measure on the linear Grassmannian and t₂-dimensional Hausdorff measure on
ℝⁿ⁻ᵏ, with t₁ + t₂ = s, t₁ ≤ k(n - k), and t₂ ≤ n - k. The source expects
that this does not hold in general. ([mathoverflow.net](https://mathoverflow.net/questions/489505/hausdorff-measure-on-the-affine-grassmannian))

Here n and k are natural numbers with k ≤ n, and the real exponents t₁ and t₂
are nonnegative, with zero allowed. Euclidean coordinates are indexed by
`Fin n`. The metric on the linear Grassmannian is the operator-norm distance
between orthogonal projections. On the affine Grassmannian the distance is
the maximum of that distance and the Euclidean distance between the two
orthogonal translation vectors.

A product formula means equality of Borel measures after transporting a
product measure through a Borel equivalence that fixes the base and identifies
each copy of ℝⁿ⁻ᵏ linearly and isometrically with the corresponding orthogonal
complement. The constant must be positive and finite. A product measure is
a Borel measure whose value on every Borel rectangle is the product of the
two factor values, with zero times infinity equal to zero. No σ-finiteness
or uniqueness of that measure is assumed. The statement negates the general
assertion that such a split and formula exist for every permitted n, k, and s.
-/

namespace OMA.S_mo_489505

open MeasureTheory
open scoped ENNReal

abbrev Euclid (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev Grassmannian (n k : ℕ) :=
  {P : Euclid n →L[ℝ] Euclid n //
    ∃ V : Submodule ℝ (Euclid n), Module.finrank ℝ V = k ∧ P = V.starProjection}

abbrev AffineGrassmannian (n k : ℕ) :=
  {p : Grassmannian n k × Euclid n // p.1.val p.2 = 0}

def HasProductFormula (n k : ℕ) (s t₁ t₂ : ℝ) : Prop :=
  ∃ (e : (Grassmannian n k × Euclid (n - k)) ≃ᵐ AffineGrassmannian n k)
    (F : ∀ P : Grassmannian n k,
      Euclid (n - k) ≃ₗᵢ[ℝ] ↥(LinearMap.ker P.val.toLinearMap))
    (μ : Measure (Grassmannian n k × Euclid (n - k))) (c : ℝ≥0∞),
    (∀ (P : Grassmannian n k) (x : Euclid (n - k)),
      (e (P, x)).val = (P, (F P x).val)) ∧
    (∀ (U : Set (Grassmannian n k)) (W : Set (Euclid (n - k))),
      MeasurableSet U → MeasurableSet W →
        μ (U.prod W) = Measure.hausdorffMeasure t₁ U * Measure.hausdorffMeasure t₂ W) ∧
    0 < c ∧ c < ⊤ ∧
    (Measure.hausdorffMeasure s : Measure (AffineGrassmannian n k)) =
      c • Measure.map (fun z => e z) μ

theorem main :
    ¬ (∀ (n k : ℕ), k ≤ n → ∀ s : ℝ,
      0 < s → s < (↑((k + 1) * (n - k)) : ℝ) →
      ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ t₁ + t₂ = s ∧
        t₁ ≤ (↑(k * (n - k)) : ℝ) ∧ t₂ ≤ (↑(n - k) : ℝ) ∧
        HasProductFormula n k s t₁ t₂) := by
  sorry

end OMA.S_mo_489505
