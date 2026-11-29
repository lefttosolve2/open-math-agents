import OMAStatements.S_mo_180976
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_180976.main := by
  refine ⟨fun a b c => ?_, by decide, by decide, by decide, by decide⟩
  rw [Matrix.det_fin_two_of]
  ring
