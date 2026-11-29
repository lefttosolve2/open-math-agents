import Mathlib

/-!
# Inclusion of local rings in integral, separated schemes

Source: https://mathoverflow.net/questions/309673
Credit: @thomasfredrickson

Known result: this is a step of Hartshorne, Exercise III.6.8. Jason Starr sketched a proof in the
comments (https://mathoverflow.net/questions/309673#comment771507_309673): take an affine open
containing `y` but not `x`, whose complement is the support of a Cartier divisor.

The post: let `X` be a Noetherian, integral, separated, locally factorial scheme and let `x, y ∈ X`.
If `y ∉ closure {x}`, then `𝒪_y ⊄ 𝒪_x`.

Formalization notes:
* Noetherian, integral and separated are Mathlib's `IsNoetherian X`, `IsIntegral X` and
  `X.IsSeparated` (separated over `Spec ℤ`). Locally factorial means every stalk `𝒪_{X,x}` is a
  unique factorization domain.
* `𝒪_y ⊆ 𝒪_x` is the usual inclusion of local rings inside the function field `K(X)`: each stalk
  is identified with its image under the canonical injective map `𝒪_{X,x} → K(X)` (Mathlib's
  `algebraMap (X.presheaf.stalk x) X.functionField`), and the claim is that the image of `𝒪_y` is
  not contained in the image of `𝒪_x`.
* The parenthetical remark of the post about reducing to closed points `y` is not part of the
  claim and is not included.
-/

universe u

namespace OMA.S_mo_309673

open AlgebraicGeometry

theorem main : ∀ (X : Scheme.{u}) [IsNoetherian X] [IsIntegral X] [X.IsSeparated],
    (∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)) →
    ∀ x y : X, y ∉ closure ({x} : Set X) →
      ¬ (Set.range (algebraMap (X.presheaf.stalk y) X.functionField) ⊆
          Set.range (algebraMap (X.presheaf.stalk x) X.functionField)) := by
  sorry

end OMA.S_mo_309673
