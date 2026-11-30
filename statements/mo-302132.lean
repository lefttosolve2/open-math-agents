import Mathlib

/-!
# Étale morphisms and quasi-affineness

Source: https://mathoverflow.net/questions/302132
Credit: @marcusbuffett

The question asks if an étale morphism of Noetherian schemes with
affine target necessarily has quasi-affine source.
-/

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_302132

theorem main :
    ∀ (X Y : Scheme.{0}) (f : X ⟶ Y),
      IsNoetherian X → IsNoetherian Y → IsAffine Y → Etale f →
        X.IsQuasiAffine := by
  sorry

end OMA.S_mo_302132
