import OMAStatements.S_mo_380698
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_380698.main := by
  intro X _
  refine ⟨fun p => Prod.swap_swap p, ?_, ?_⟩
  · rintro ⟨a, b⟩
    constructor
    · intro h
      exact (Prod.mk.inj h).2
    · intro h
      dsimp at h
      subst h
      rfl
  · exact ⟨{ toFun := fun x => ⟨(x, x), rfl⟩
             invFun := fun p => p.1.1
             left_inv := fun x => rfl
             right_inv := by
               rintro ⟨⟨a, b⟩, h⟩
               dsimp at h
               subst h
               rfl
             continuous_toFun := Continuous.subtype_mk (continuous_id.prodMk continuous_id) _
             continuous_invFun := continuous_fst.comp continuous_subtype_val }⟩
