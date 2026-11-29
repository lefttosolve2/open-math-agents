import Mathlib

/-!
# Extending a positive linear functional on ternary quartics to a Borel probability measure

Source: https://mathoverflow.net/questions/266811

Question: Let `T` be a linear functional on the real vector space `ℝ[x, y, z]_4` of ternary
quartics (homogeneous polynomials of degree `4` in three variables `x, y, z`). Suppose that
`T(g) > 0` whenever `0 ≠ g ∈ ℝ[x, y, z]_4` is nonnegative on `ℝ³`, and that
`T(x⁴ + y⁴ + z⁴) = 1`. Does there exist a Borel probability measure `μ` on the hypersurface
`X = {(x, y, z) ∈ ℝ³ | x⁴ + y⁴ + z⁴ = 1}` such that `∫_X g dμ = T(g)` for every ternary quartic
`g ∈ ℝ[x, y, z]_4`?

Conventions:
* `TernaryQuartics` is `MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4`.
* `QuarticSurface` is the hypersurface `{v : Fin 3 → ℝ | v 0 ^ 4 + v 1 ^ 4 + v 2 ^ 4 = 1}`,
  equipped with its subspace topology and induced Borel measurable space.
* `main` asserts the affirmative answer.
-/

namespace OMA.S_mo_266811

open MeasureTheory MvPolynomial

/-- The real vector space `ℝ[x, y, z]_4` of homogeneous ternary quartics. -/
noncomputable abbrev TernaryQuartics := MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4

/-- The hypersurface `X = {(x, y, z) ∈ ℝ³ | x⁴ + y⁴ + z⁴ = 1}`. -/
def QuarticSurface : Set (Fin 3 → ℝ) :=
  {v | v 0 ^ 4 + v 1 ^ 4 + v 2 ^ 4 = 1}

/-- The ternary quartic `x⁴ + y⁴ + z⁴`. -/
noncomputable def quarticNormPoly : TernaryQuartics :=
  ⟨(X 0 : MvPolynomial (Fin 3) ℝ) ^ 4 + (X 1) ^ 4 + (X 2) ^ 4, by
    change IsHomogeneous _ 4
    exact ((isHomogeneous_X ℝ (0 : Fin 3)).pow 4 |>.add
      ((isHomogeneous_X ℝ (1 : Fin 3)).pow 4)).add
      ((isHomogeneous_X ℝ (2 : Fin 3)).pow 4)⟩

/-- Every strictly positive linear functional `T` on ternary quartics normalized by
`T(x⁴ + y⁴ + z⁴) = 1` is represented by a Borel probability measure on `x⁴ + y⁴ + z⁴ = 1`. -/
theorem main :
    ∀ T : TernaryQuartics →ₗ[ℝ] ℝ,
      (∀ g : TernaryQuartics, g ≠ 0 → (∀ v : Fin 3 → ℝ, 0 ≤ MvPolynomial.eval v g.1) → 0 < T g) →
      T quarticNormPoly = 1 →
      ∃ (μ : Measure QuarticSurface) (_ : IsProbabilityMeasure μ),
        ∀ g : TernaryQuartics, ∫ v : QuarticSurface, MvPolynomial.eval v.1 g.1 ∂μ = T g := by
  sorry

end OMA.S_mo_266811
