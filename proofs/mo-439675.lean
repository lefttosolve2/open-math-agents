import OMAStatements.S_mo_439675
import Mathlib

open OMA.S_mo_439675 in
theorem OMA.solution : type_of% @OMA.S_mo_439675.main := by
  dsimp only
  refine ⟨by decide, by unfold CoprimeFree; decide, by unfold CoprimeFree; decide, ?_⟩
  intro p hp hle
  interval_cases p <;> first | exact absurd hp (by decide) | decide
