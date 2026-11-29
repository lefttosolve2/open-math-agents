import OMAStatements.S_mo_420184
import Mathlib

/-!
Direct kernel evaluation of the four counts.
-/

theorem OMA.solution : type_of% @OMA.S_mo_420184.main := by
  unfold OMA.S_mo_420184.F
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
