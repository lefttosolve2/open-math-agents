import OMAStatements.S_mo_250325

/-! As Karol Szumiło observes at https://mathoverflow.net/questions/250325,
an associator in the discrete category forces equality of its endpoints.
We exhibit unequal parenthesizations of chosen products in the chaotic
category on two objects. -/

open CategoryTheory CategoryTheory.Limits

universe v

local instance : Category.{v} Bool where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

private def limitOfCone {J : Type} [Category J] {F : J ⥤ Bool}
    (c : Cone F) : IsLimit c where
  lift _ := PUnit.unit
  fac _ _ := Subsingleton.elim (α := PUnit) _ _
  uniq _ _ _ := Subsingleton.elim (α := PUnit) _ _

local instance : HasFiniteProducts Bool where
  out _ :=
    { has_limit := fun F => by
        let c : Cone F :=
          { pt := false
            π :=
              { app := fun _ => PUnit.unit
                naturality := fun _ _ _ => Subsingleton.elim (α := PUnit) _ _ } }
        exact ⟨⟨c, limitOfCone c⟩⟩ }

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250325.main) := by
  intro h
  obtain ⟨M, _, tensor_eq⟩ :=
    h Bool (fun X _ => !X) (fun _ _ => PUnit.unit) (fun _ _ => PUnit.unit)
      (fun _ _ => ⟨limitOfCone _⟩)
  let _ : MonoidalCategory (Discrete Bool) := M
  have assoc := Discrete.eq_of_hom
    (MonoidalCategoryStruct.associator (Discrete.mk false) (Discrete.mk false)
      (Discrete.mk false)).hom
  simp only [tensor_eq] at assoc
  exact Bool.noConfusion assoc
