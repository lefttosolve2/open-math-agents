import OMAStatements.S_mo_227828
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_227828.main := fun μ ν _ s hs h => ⟨sᶜ, hs.measurableSet.compl, h, by rw [compl_compl]; exact hs.measure_zero ν⟩
