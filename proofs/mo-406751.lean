import OMAStatements.S_mo_406751
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_406751.main := by
  intro n π S
  have h : S.val.map π = (S.image π).val := by
    have := Finset.map_eq_image π.toEmbedding S
    exact congrArg Finset.val this
  rw [h, Multiset.map_id', ← Finset.val_inj]
  exact eq_comm
