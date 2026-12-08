import Mathlib

/-!
# ℤ-points in a given ℤ̂-isomorphism class

Source: https://mathoverflow.net/questions/406114
Credit: @bufoproover

If a finite type ℤ-scheme X has a ℤ̂-point, must there be a finite type
ℤ-scheme Y with a ℤ-point such that X and Y become isomorphic after base
change to ℤ̂? The theorem states the affirmative answer to this question.

Here ℤ̂ is the product of the rings of p-adic integers indexed by all prime
natural numbers p, with the diagonal map from ℤ. A ℤ-scheme is a scheme over
Spec ℤ, and finite type means that its structure morphism is quasi-compact
and locally of finite type. For R equal to ℤ or ℤ̂, an R-point is a morphism
from Spec R over Spec ℤ, using the identity or the diagonal map, respectively,
to give Spec R its structure over Spec ℤ. The base changes are fiber products
over Spec ℤ, and the isomorphism must commute with their projections to
Spec ℤ̂.
-/

namespace OMA.S_mo_406114

open AlgebraicGeometry CategoryTheory

noncomputable def profiniteIntegers : CommRingCat := by
  letI (p : Nat.Primes) : Fact (Nat.Prime p.val) := ⟨p.property⟩
  exact CommRingCat.of (∀ p : Nat.Primes, PadicInt p.val)

noncomputable def profiniteToInt :
    Spec profiniteIntegers ⟶ Spec (CommRingCat.of ℤ) :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom (profiniteIntegers : Type)))

theorem main :
    ∀ X : Over (Spec (CommRingCat.of ℤ)),
      QuasiCompact X.hom → LocallyOfFiniteType X.hom →
      Nonempty (Over.mk profiniteToInt ⟶ X) →
      ∃ Y : Over (Spec (CommRingCat.of ℤ)),
        QuasiCompact Y.hom ∧ LocallyOfFiniteType Y.hom ∧
        Nonempty ((Over.pullback profiniteToInt).obj X ≅
          (Over.pullback profiniteToInt).obj Y) ∧
        Nonempty (Over.mk (𝟙 (Spec (CommRingCat.of ℤ))) ⟶ Y) := by
  sorry

end OMA.S_mo_406114
