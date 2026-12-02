import OMAStatements.S_mo_334438

open OMA.S_mo_334438 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_334438.main := by
  refine ⟨{ additiveCategoryStruct with
    id_comp := fun _ => rfl
    comp_id := fun _ => rfl
    assoc := fun _ _ _ => rfl }, rfl⟩
