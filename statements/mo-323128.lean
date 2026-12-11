import Mathlib

/-!
# Pullback of abelian sheaf cohomology

https://mathoverflow.net/questions/323128

For the exact inverse image on abelian sheaves, the degree-zero transformation on global
sections extends naturally in every cohomological degree and commutes with the connecting maps.
Here global sections are represented by the constant integer sheaf, as in the definition of H.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace OMA.S_mo_323128

universe u

theorem main :
    ∀ {C D : Type u} [Category.{u} C] [Category.{u} D]
      (J : GrothendieckTopology C) (K : GrothendieckTopology D)
      [HasSheafify J AddCommGrpCat.{u}] [HasSheafify K AddCommGrpCat.{u}]
      [HasExt.{u} (Sheaf J AddCommGrpCat.{u})] [HasExt.{u} (Sheaf K AddCommGrpCat.{u})]
      (L : Sheaf J AddCommGrpCat.{u} ⥤ Sheaf K AddCommGrpCat.{u})
      [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
      (α : Sheaf.functorH J 0 ⟶ L ⋙ Sheaf.functorH K 0),
    ∃ β : ∀ n, Sheaf.functorH J n ⟶ L ⋙ Sheaf.functorH K n,
      β 0 = α ∧
      ∀ (S : ShortComplex (Sheaf J AddCommGrpCat.{u})) (hS : S.ShortExact)
        (n : ℕ) (x : S.X₃.H n),
        (β (n + 1)).app S.X₁ (x.comp hS.extClass rfl) =
          ((β n).app S.X₃ x : (L.obj S.X₃).H n).comp
            (hS.map_of_exact L).extClass rfl := by
  sorry

end OMA.S_mo_323128
