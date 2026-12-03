import OMAStatements.S_mo_380698
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_380698.main := by
  intro X _
  refine ⟨fun p => rfl, fun p => ?_, ⟨?_⟩⟩
  · obtain ⟨a, b⟩ := p
    simp [Prod.ext_iff, eq_comm]
  · exact
    { toFun := fun x => ⟨(x, x), rfl⟩
      invFun := fun p => p.1.1
      left_inv := fun x => rfl
      right_inv := fun p => by
        obtain ⟨⟨a, b⟩, h⟩ := p
        simp at h
        subst h
        rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
