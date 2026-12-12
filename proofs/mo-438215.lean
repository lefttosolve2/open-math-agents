import OMAStatements.S_mo_438215

open OMA.S_mo_438215
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace OMA.P_mo_438215

abbrev C := OrderDual ℕ

def val (x : C) : ℕ := OrderDual.ofDual x

def tens (x y : C) : C := OrderDual.toDual (val x + val y)

def res (x y : C) : C := OrderDual.toDual (val y - val x)

def zero : C := OrderDual.toDual 0

def one : C := OrderDual.toDual 1

def arr {x y : C} (h : val y ≤ val x) : x ⟶ y := homOfLE h

theorem arr_le {x y : C} (f : x ⟶ y) : val y ≤ val x := leOfHom f

instance semi : SemiCartesianMonoidalCategory C where
  tensorObj := tens
  whiskerLeft x _ _ f := arr (Nat.add_le_add_left (arr_le f) (val x))
  whiskerRight f y := arr (Nat.add_le_add_right (arr_le f) (val y))
  tensorUnit := zero
  associator x y z := eqToIso (congrArg OrderDual.toDual (Nat.add_assoc (val x) (val y) (val z)))
  leftUnitor x := eqToIso (congrArg OrderDual.toDual (Nat.zero_add (val x)))
  rightUnitor x := eqToIso (congrArg OrderDual.toDual (Nat.add_zero (val x)))
  tensorHom_def := by intros; apply Subsingleton.elim
  id_tensorHom_id := by intros; apply Subsingleton.elim
  tensorHom_comp_tensorHom := by intros; apply Subsingleton.elim
  whiskerLeft_id := by intros; apply Subsingleton.elim
  id_whiskerRight := by intros; apply Subsingleton.elim
  associator_naturality := by intros; apply Subsingleton.elim
  leftUnitor_naturality := by intros; apply Subsingleton.elim
  rightUnitor_naturality := by intros; apply Subsingleton.elim
  pentagon := by intros; apply Subsingleton.elim
  triangle := by intros; apply Subsingleton.elim
  isTerminalTensorUnit := IsTerminal.ofUniqueHom (fun x => arr (Nat.zero_le (val x)))
    (fun _ _ => Subsingleton.elim _ _)
  fst x y := arr (by change val x ≤ val x + val y; omega)
  snd x y := arr (by change val y ≤ val x + val y; omega)
  fst_def := by intros; apply Subsingleton.elim
  snd_def := by intros; apply Subsingleton.elim

instance symm : SymmetricCategory C where
  braiding x y := eqToIso (congrArg OrderDual.toDual (Nat.add_comm (val x) (val y)))
  braiding_naturality_right := by intros; apply Subsingleton.elim
  braiding_naturality_left := by intros; apply Subsingleton.elim
  hexagon_forward := by intros; apply Subsingleton.elim
  hexagon_reverse := by intros; apply Subsingleton.elim
  symmetry := by intros; apply Subsingleton.elim

def rightF (x : C) : C ⥤ C where
  obj := res x
  map f := arr (Nat.sub_le_sub_right (arr_le f) (val x))
  map_id := by intros; apply Subsingleton.elim
  map_comp := by intros; apply Subsingleton.elim

instance closed : MonoidalClosed C where
  closed x :=
    { rightAdj := rightF x
      adj :=
        { unit :=
            { app := fun y => arr (by change val x + val y - val x ≤ val y; omega)
              naturality := by intros; apply Subsingleton.elim }
          counit :=
            { app := fun y => arr (by change val y ≤ val x + (val y - val x); omega)
              naturality := by intros; apply Subsingleton.elim }
          left_triangle_components := by intros; apply Subsingleton.elim
          right_triangle_components := by intros; apply Subsingleton.elim } }

end OMA.P_mo_438215

open OMA.P_mo_438215

theorem OMA.solution : type_of% @OMA.S_mo_438215.main := by
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, one, one, ?_⟩
  rintro ⟨h⟩
  have f : one ⟶ one ⊗ one := h.lift (BinaryFan.mk (𝟙 one) (𝟙 one))
  have hf := arr_le f
  change 2 ≤ 1 at hf
  omega
