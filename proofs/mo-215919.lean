import OMAStatements.S_mo_215919
import Mathlib

/- A finite check of the factorials `0!, …, 4!` modulo `5`. -/
theorem OMA.solution : type_of% @OMA.S_mo_215919.main := by
  exact ⟨by norm_num, by decide⟩
