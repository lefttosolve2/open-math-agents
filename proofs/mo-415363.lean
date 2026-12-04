import OMAStatements.S_mo_415363

namespace OMA.P_mo_415363

open OMA.S_mo_415363 CategoryTheory

theorem solution : type_of% @OMA.S_mo_415363.main := by
  constructor
  · intro C _ X h
    let S := Σ Z : C, (Z ⟶ X)
    let Y' := Set S
    obtain ⟨Y, _, i, _, _⟩ := h X Y' (fun _ => 𝟙 X)
    have hinj : Function.Injective (fun p : Set S => (⟨Y, i.symm p⟩ : S)) := by
      intro p₁ p₂ heq
      have h1 : i.symm p₁ = i.symm p₂ := eq_of_heq (Sigma.mk.inj heq).2
      exact i.symm.injective h1
    exact Function.cantor_injective _ hinj
  · intro A Y' f'
    let Y := Opposite.op Y'
    let f : A ⟶ Y := Opposite.op (TypeCat.ofHom (fun y : Y' => (f' y).unop PUnit.unit))
    let i : (Y ⟶ Opposite.op PUnit) ≃ Y' :=
      { toFun := fun a => a.unop PUnit.unit
        invFun := fun y => Opposite.op (TypeCat.ofHom (fun _ : PUnit => y))
        left_inv := fun a => by
          apply Quiver.Hom.unop_inj
          ext x
          cases x
          rfl
        right_inv := fun _ => rfl }
    refine ⟨Y, f, i, ?_, ?_⟩
    · intro a
      apply Quiver.Hom.unop_inj
      ext x
      cases x
      rfl
    · intro Z g v' hv'
      let v : Y ⟶ Z := Opposite.op (TypeCat.ofHom (fun z : Z.unop =>
        (v' (Opposite.op (TypeCat.ofHom (fun _ : PUnit => z)))).unop PUnit.unit))
      have hv_prop : f ≫ v = g ∧ ∀ a : Z ⟶ Opposite.op PUnit, v' a = v ≫ a := by
        constructor
        · apply Quiver.Hom.unop_inj
          ext z
          exact congrArg (fun h => h.unop PUnit.unit)
            (hv' (Opposite.op (TypeCat.ofHom (fun _ : PUnit => z))))
        · intro a
          apply Quiver.Hom.unop_inj
          ext x
          cases x
          have ha : a = Opposite.op (TypeCat.ofHom (fun _ : PUnit => a.unop PUnit.unit)) := by
            apply Quiver.Hom.unop_inj
            ext u
            cases u
            rfl
          conv_lhs => rw [ha]
          rfl
      refine ⟨v, hv_prop, ?_⟩
      rintro w ⟨_, hw⟩
      apply Quiver.Hom.unop_inj
      ext z
      exact (congrArg (fun h => h.unop PUnit.unit)
        (hw (Opposite.op (TypeCat.ofHom (fun _ : PUnit => z))))).symm

end OMA.P_mo_415363

theorem OMA.solution : type_of% @OMA.S_mo_415363.main :=
  OMA.P_mo_415363.solution
