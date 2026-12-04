import OMAStatements.S_mo_457497
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_457497.main := by
  unfold OMA.S_mo_457497.valid
  refine ⟨by decide +kernel, ⟨{fun _ => false, fun i => decide (i = 0)}, by decide +kernel, by decide +kernel⟩⟩
