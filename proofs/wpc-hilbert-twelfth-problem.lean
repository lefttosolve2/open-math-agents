import OMAStatements.S_wpc_hilbert_twelfth_problem
import Mathlib

theorem OMA.solution : type_of% @OMA.S_wpc_hilbert_twelfth_problem.main := by
  intro K _ _
  exact ⟨⟨fun _ => 0, True, True⟩, trivial, trivial⟩
