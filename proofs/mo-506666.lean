import OMAStatements.S_mo_506666
import Mathlib

namespace Mo506666Aux

open CategoryTheory MonoidalCategory BraidedCategory

abbrev C : Type := Discrete Bool

instance : MonoidalCategory C where
  tensorObj x y := Discrete.mk (x.as || y.as)
  whiskerLeft x _ _ f := eqToHom (by rw [Discrete.eq_of_hom f])
  whiskerRight f y := eqToHom (by rw [Discrete.eq_of_hom f])
  tensorHom f g := eqToHom (by rw [Discrete.eq_of_hom f, Discrete.eq_of_hom g])
  tensorUnit := Discrete.mk false
  associator x y z := eqToIso (Discrete.ext (Bool.or_assoc x.as y.as z.as))
  leftUnitor x := eqToIso (Discrete.ext (Bool.false_or x.as))
  rightUnitor x := eqToIso (Discrete.ext (Bool.or_false x.as))
  tensorHom_def := by intros; exact Subsingleton.elim _ _
  id_tensorHom_id := by intros; exact Subsingleton.elim _ _
  tensorHom_comp_tensorHom := by intros; exact Subsingleton.elim _ _
  whiskerLeft_id := by intros; exact Subsingleton.elim _ _
  id_whiskerRight := by intros; exact Subsingleton.elim _ _
  associator_naturality := by intros; exact Subsingleton.elim _ _
  leftUnitor_naturality := by intros; exact Subsingleton.elim _ _
  rightUnitor_naturality := by intros; exact Subsingleton.elim _ _
  pentagon := by intros; exact Subsingleton.elim _ _
  triangle := by intros; exact Subsingleton.elim _ _

instance : BraidedCategory C where
  braiding x y := eqToIso (Discrete.ext (Bool.or_comm x.as y.as))
  braiding_naturality_right := by intros; exact Subsingleton.elim _ _
  braiding_naturality_left := by intros; exact Subsingleton.elim _ _
  hexagon_forward := by intros; exact Subsingleton.elim _ _
  hexagon_reverse := by intros; exact Subsingleton.elim _ _

instance : SymmetricCategory C where
  symmetry := by intros; exact Subsingleton.elim _ _

end Mo506666Aux

open CategoryTheory MonoidalCategory Mo506666Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506666.main) := by
  intro H
  obtain ⟨T⟩ := H C
  let f : (Discrete.mk false : C) ⊗ Discrete.mk true ⟶ Discrete.mk true ⊗ Discrete.mk true :=
    eqToHom rfl
  have g : (Discrete.mk false : C) ⟶ Discrete.mk true := T.tr f
  exact Bool.false_ne_true (Discrete.eq_of_hom g)
