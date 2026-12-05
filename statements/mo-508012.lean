import Mathlib

/-!
# The symplectic subspace presentation and alternating forms

This states the question about the natural map from the presented
representation. The ambient space has dimension `2 * g` over a field and
has a nondegenerate alternating bilinear form `B`. A generator is a nonzero
subspace complementary to its orthogonal subspace, which in this setting
is equivalent to having nondegenerate restricted form.

The free vector space is the type of finitely supported scalar functions on
the generators. Its relation subspace is spanned by the orthogonal-sum
relations. The map on a generator evaluates `B` on both arguments after
projection along the orthogonal complement. We express that the induced
map is an isomorphism by asking for this relation subspace to be its exact
kernel and for its range to be exactly the alternating forms. This uses the
alternating-form model of the target instead of converting through the
identification of the symplectic space with its dual.

Source question on [MathOverflow](https://mathoverflow.net/questions/508012).
-/

namespace OMA.S_mo_508012

universe u v

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

abbrev SymplecticSubspace (B : LinearMap.BilinForm K V) :=
  {W : Submodule K V // W ≠ ⊥ ∧ IsCompl W (B.orthogonal W)}

noncomputable def projectedForm (B : LinearMap.BilinForm K V) (W : SymplecticSubspace B) :
    LinearMap.BilinForm K V :=
  let project := W.val.projection (B.orthogonal W.val) W.property.2
  B.comp project project

noncomputable def formMap (B : LinearMap.BilinForm K V) :
    (SymplecticSubspace B →₀ K) →ₗ[K] LinearMap.BilinForm K V :=
  Finsupp.linearCombination K (projectedForm B)

noncomputable def orthogonalSumRelations (B : LinearMap.BilinForm K V) :
    Submodule K (SymplecticSubspace B →₀ K) := by
  classical
  exact Submodule.span K {r | ∃ W W' U : SymplecticSubspace B,
    W'.val ≤ B.orthogonal W.val ∧ U.val = W.val ⊔ W'.val ∧
      r = Finsupp.single W 1 + Finsupp.single W' 1 - Finsupp.single U 1}

theorem main :
    ∀ (g : ℕ) (B : LinearMap.BilinForm K V), Module.Finite K V → Module.finrank K V = 2 * g →
      B.IsAlt → B.Nondegenerate →
        (formMap B).ker = orthogonalSumRelations B ∧
          ∀ F : LinearMap.BilinForm K V, F ∈ (formMap B).range ↔ F.IsAlt := by
  sorry

end OMA.S_mo_508012
