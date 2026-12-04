import OMAStatements.S_mo_59807
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_59807.main := by
  intro K _
  refine ⟨fun x _ => ⟨x 0 - x 1, ?_⟩, fun t => ⟨![t, 0, -t], by simp, ?_⟩, fun h => by simpa using congrFun h 0⟩
  · funext i; fin_cases i <;> simp <;> ring
  · funext i; fin_cases i <;> simp
