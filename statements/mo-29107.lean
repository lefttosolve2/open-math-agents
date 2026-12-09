import Mathlib

/-!
# Colimit of an etale diagram of schemes

Source: https://mathoverflow.net/questions/29107
Credit: @SirMacke

The category of schemes is not cocomplete. The question: "do diagrams of schemes for which every
morphism is etale have colimits?"

Conventions: a diagram is a functor `F : J ⥤ Scheme` from a small category `J` (in the same
universe as the schemes), every morphism of the diagram `F.map f` is étale, and "has a colimit"
means a colimit in the category of all schemes (`HasColimit F`). The source asks a yes/no
question without conjecturing an answer; we state the positive answer, so a proof or a disproof
of `main` settles it. The source's further question ("is the category of étale schemes over a
given scheme `X` cocomplete?") is a different statement and is not formalized here.
-/

namespace OMA.S_mo_29107

open CategoryTheory Limits AlgebraicGeometry

universe u

theorem main : ∀ (J : Type u) [SmallCategory J] (F : J ⥤ Scheme.{u}),
    (∀ ⦃i j : J⦄ (f : i ⟶ j), Etale (F.map f)) → HasColimit F := by
  sorry

end OMA.S_mo_29107
