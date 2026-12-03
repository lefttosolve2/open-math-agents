import OMAStatements.S_mo_85628

open CategoryTheory

namespace OMA.P_mo_85628
open OMA.S_mo_85628

private def L_fun : PUnit.{1} ⥤ Fin 2 where
  obj _ := 0
  map _ := homOfLE (le_refl 0)

private def R_fun : Fin 2 ⥤ PUnit.{1} where
  obj _ := PUnit.unit
  map _ := 𝟙 PUnit.unit

private def S_fun : PUnit.{1} ⥤ Fin 2 where
  obj _ := 1
  map _ := homOfLE (le_refl 1)

private def adjLR : L_fun ⊣ R_fun :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ d =>
        { toFun := fun _ => 𝟙 PUnit.unit
          invFun := fun _ => homOfLE (Fin.zero_le d)
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ } }

private def adjRS : R_fun ⊣ S_fun :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun d _ =>
        { toFun := fun _ => homOfLE (by omega : d ≤ 1)
          invFun := fun _ => 𝟙 PUnit.unit
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ } }

theorem disproof : ¬ (∀ (C D : Type) [SmallCategory C] [SmallCategory D] (L : C ⥤ D) (R : D ⥤ C)
    (adj : L ⊣ R), L.Faithful → R.IsLeftAdjoint →
    ∀ d : D, Epi (adj.counit.app d) → L.essImage d) := by
  intro H
  have hfaith : L_fun.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  have hleft : R_fun.IsLeftAdjoint := ⟨S_fun, ⟨adjRS⟩⟩
  have hepi : Epi (adjLR.counit.app (1 : Fin 2)) :=
    ⟨fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨_, ⟨iso⟩⟩ := H PUnit.{1} (Fin 2) L_fun R_fun adjLR hfaith hleft (1 : Fin 2) hepi
  have hle : (1 : Fin 2) ≤ (0 : Fin 2) := leOfHom iso.inv
  exact absurd hle (by decide)

end OMA.P_mo_85628

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85628.main) := OMA.P_mo_85628.disproof
