import OMAStatements.S_mo_227828
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_227828.main := by
  intro μ ν _ s hs hμ
  exact ⟨sᶜ, hs.measurableSet.compl, by simpa using hμ, by rw [compl_compl]; exact hs.measure_zero ν⟩
