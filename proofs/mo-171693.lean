import OMAStatements.S_mo_171693
import Mathlib

open OMA.S_mo_171693

theorem OMA.solution : type_of% @OMA.S_mo_171693.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsGL
    decide +kernel
  · refine ⟨fun c => ![c 0 + c 1, c 0 + 2 * c 1], ?_⟩
    unfold IsGL
    decide +kernel
  · refine ⟨fun c => ![c 0 + c 1, c 0 + 2 * c 1], ?_⟩
    unfold IsGL
    decide +kernel
  · refine ⟨fun c => ![c 0 + c 1, c 0 + 2 * c 1], ?_⟩
    unfold IsGL
    decide +kernel
