import OMAStatements.S_mo_301738
import Mathlib

/- The intermediate value theorem on `[a, b]`. -/
theorem OMA.solution : type_of% @OMA.S_mo_301738.main := by
  intro f a b hab hf ha hb
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hab hf ⟨ha, hb⟩
  exact ⟨c, hc, hfc⟩
