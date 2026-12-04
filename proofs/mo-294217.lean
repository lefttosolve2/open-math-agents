import OMAStatements.S_mo_294217

open OMA.S_mo_294217

theorem OMA.solution : type_of% @OMA.S_mo_294217.main := by
  intro G _ A _ f ρ h
  refine ⟨{
    toFun := fun x =>
      ⟨fun n => ⟨x.val.val n, fun g => congrFun (x.property g) n⟩, by
        intro n
        exact Subtype.ext (x.val.property n)⟩
    invFun := fun y =>
      ⟨⟨fun n => (y.val n).val, by
          intro n
          exact congrArg Subtype.val (y.property n)⟩,
        fun g => funext (fun n => (y.val n).property g)⟩
    left_inv := fun x => rfl
    right_inv := fun y => rfl
    map_add' := fun x y => rfl
  }, ?_⟩
  intro x n
  rfl
