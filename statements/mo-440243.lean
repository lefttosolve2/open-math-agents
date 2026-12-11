import Mathlib

/-!
# Finite homology of a homogeneous space

Source: https://mathoverflow.net/questions/440243 (William of Baskerville, 6 February 2023)
Credit: @zhoubobby

Let `Γ` be a cocompact lattice in `SL(2, ℝ)` and `X = SL(2, ℝ)/Γ` the underlying homogeneous
space. The question:

  Can the homology group `H₁(X, ℤ)` be finite?

The statement below is the affirmative answer: there is a cocompact lattice `Γ` for which
`H₁(SL(2, ℝ)/Γ, ℤ)` is finite.

Formalization. `SL(2, ℝ)` is `Matrix.SpecialLinearGroup (Fin 2) ℝ` with its topology as a
subspace of the `2 × 2` real matrices. A cocompact lattice is a subgroup `Γ` that is discrete
in the subspace topology and whose coset space `SL(2, ℝ)/Γ` (the left cosets `gΓ`, with the
quotient topology) is compact. `H₁(X, ℤ)` is Mathlib's singular homology in degree `1` with
coefficients `ℤ`, computed in the category of abelian groups.
-/

namespace OMA.S_mo_440243

open AlgebraicTopology

/-- `H₁(X, ℤ)`: singular homology of `X` in degree `1` with integer coefficients. -/
noncomputable def H₁ (X : Type) [TopologicalSpace X] : AddCommGrpCat.{0} :=
  ((singularHomologyFunctor AddCommGrpCat.{0} 1).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of X)

/-- Some cocompact lattice `Γ` in `SL(2, ℝ)` has `H₁(SL(2, ℝ)/Γ, ℤ)` finite. -/
theorem main :
    ∃ Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ),
      DiscreteTopology Γ ∧
      CompactSpace (Matrix.SpecialLinearGroup (Fin 2) ℝ ⧸ Γ) ∧
      Finite (H₁ (Matrix.SpecialLinearGroup (Fin 2) ℝ ⧸ Γ)) := by
  sorry

end OMA.S_mo_440243
