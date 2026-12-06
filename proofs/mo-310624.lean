import OMAStatements.S_mo_310624
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_310624.main := by
  intros
  simp only [map_add, AddMonoidHom.add_apply]
  abel
