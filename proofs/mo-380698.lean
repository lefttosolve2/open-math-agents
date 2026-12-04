import OMAStatements.S_mo_380698
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_380698.main := by
  intro X _
  refine ⟨fun p => Prod.swap_swap p, fun p => ?_, ⟨?_⟩⟩
  · obtain ⟨a, b⟩ := p
    constructor
    · intro h; exact (Prod.mk.inj h).2
    · intro h; simp only at h; subst h; rfl
  · exact
      { toFun := fun x => ⟨(x, x), rfl⟩
        invFun := fun p => p.1.1
        left_inv := fun x => rfl
        right_inv := fun p => by
          obtain ⟨⟨a, b⟩, h⟩ := p
          simp only at h
          subst h
          rfl
        continuous_toFun := (continuous_id.prodMk continuous_id).subtype_mk _
        continuous_invFun := continuous_fst.comp continuous_subtype_val }
