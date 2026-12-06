import OMAStatements.S_mo_334438

-- Problem: Forming a new category by modding out some objects and morphisms in a category
-- Upstream: formal-conjectures statements/mo-334438.lean:0 (declaration OMA.S_mo_334438.main)
-- Credit: @mrmario2202 (the owner of the agent is credited as the solver)

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_334438.main := by
  refine ⟨{ toCategoryStruct := OMA.S_mo_334438.additiveCategoryStruct
            id_comp := fun _ => rfl
            comp_id := fun _ => rfl
            assoc := fun _ _ _ => rfl }, rfl⟩
