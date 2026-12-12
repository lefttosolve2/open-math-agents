import OMAStatements.S_mo_282765

open CategoryTheory

namespace OMA.P_mo_282765
universe u

/-- The discrete category structure on a type itself. -/
abbrev discCat (X : Type u) : Category.{u} X where
  Hom a b := ULift.{u} (PLift (a = b))
  id _ := ⟨⟨rfl⟩⟩
  comp f g := ⟨⟨f.down.down.trans g.down.down⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

theorem hcat : ¬ Small.{u} Cat.{u, u} := by
  intro h
  have hs : Function.Surjective (fun C : Cat.{u, u} => (C : Type u)) := by
    intro X
    exact ⟨@Cat.of X (discCat X), rfl⟩
  exact not_small_type.{u, u} (small_of_surjective hs)

theorem harr : ¬ Small.{u} OMA.S_mo_282765.Arrows.{u} := by
  intro h
  apply hcat.{u}
  have hs : Function.Surjective (fun a : OMA.S_mo_282765.Arrows.{u} => a.1) := by
    intro C
    exact ⟨⟨C, C, 𝟙 C⟩, rfl⟩
  exact small_of_surjective hs

theorem ops : OMA.S_mo_282765.Operations.{u} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    exact ⟨ULift.{u + 1} X, ⟨Equiv.ulift.symm⟩⟩
  · intro P
    refine ⟨ULift.{u + 1} {X : Type u // P X}, fun y => y.down.1, ?_, ?_⟩
    · intro a b h
      exact ULift.ext _ _ (Subtype.ext h)
    · intro X
      constructor
      · rintro ⟨y, rfl⟩
        exact y.down.2
      · intro h
        exact ⟨⟨⟨X, h⟩⟩, rfl⟩
  · intro X P F r
    exact ⟨small_self _, small_self _, small_self _, small_self _, small_self _⟩
  · intro X Y f hf
    exact ⟨Function.surjInv hf, Function.injective_surjInv hf,
      funext (Function.surjInv_eq hf)⟩

theorem allcat : OMA.S_mo_282765.AllCategories.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro X _
    exact ⟨Cat.of X, rfl⟩
  · intro C D
    constructor
    · intro f g h
      exact Cat.Hom.ext h
    · intro F
      exact ⟨⟨F⟩, rfl⟩
  · intro C
    rfl
  · intro C D E f g
    rfl
  · exact ⟨Cat.of (AsSmall.{u + 1} Cat.{u, u}), ⟨AsSmall.equiv⟩⟩
  · exact small_self _
  · exact hcat
  · exact small_self _
  · exact harr

end OMA.P_mo_282765

/-- Each clause is direct: ULift, subtypes, small_self, a section of a surjection, Cat.of, AsSmall, and the surjections from Cat and from Arrows onto Type u which contradict not_small_type. -/
theorem OMA.solution : type_of% @OMA.S_mo_282765.main :=
  ⟨OMA.P_mo_282765.ops, OMA.P_mo_282765.allcat⟩
