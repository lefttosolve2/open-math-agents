import OMAStatements.S_mo_301738
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301738.main := by
  intro f a b hab hc ha hb
  obtain ⟨c, hc', hfc⟩ := intermediate_value_Icc hab hc ⟨ha, hb⟩
  exact ⟨c, hc', hfc⟩
