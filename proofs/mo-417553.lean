import OMAStatements.S_mo_417553
import Mathlib

namespace M417553P

open CategoryTheory

theorem lift_iff {X C : Type*} [Category X] [Category C] (K : X ⥤ C) (P : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] :
    Nonempty (Σ H : X ⥤ P.FullSubcategory, H ⋙ P.ι ≅ K) ↔ ∀ x, P (K.obj x) := by
  constructor
  · rintro ⟨H, e⟩ x
    exact P.prop_of_iso (e.app x) (H.obj x).property
  · intro h
    exact ⟨⟨P.lift K h, P.liftCompιIso K h⟩⟩

end M417553P

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_417553.main := by
  intro A B C _ _ _ F G _ _ _ _
  intro U I
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · first | infer_instance | exact { } | (constructor <;> infer_instance)
  · first | infer_instance | exact { } | (constructor <;> infer_instance)
  · constructor
    intro X Y e hX
    rcases hX with hX | hX
    · exact Or.inl (F.essImage.prop_of_iso e hX)
    · exact Or.inr (G.essImage.prop_of_iso e hX)
  · constructor
    intro X Y e hX
    exact ⟨F.essImage.prop_of_iso e hX.1, G.essImage.prop_of_iso e hX.2⟩
  · intro P _
    rw [M417553P.lift_iff, M417553P.lift_iff, M417553P.lift_iff]
    constructor
    · intro h
      exact ⟨fun a => h ⟨F.obj a, Or.inl (F.obj_mem_essImage a)⟩,
        fun b => h ⟨G.obj b, Or.inr (G.obj_mem_essImage b)⟩⟩
    · rintro ⟨hF, hG⟩ ⟨X, hX⟩
      rcases hX with ⟨a, ⟨e⟩⟩ | ⟨b, ⟨e⟩⟩
      · exact P.prop_of_iso e (hF a)
      · exact P.prop_of_iso e (hG b)
  · intro P
    exact le_inf_iff
