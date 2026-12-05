import OMAReductions.R_Erdos830_erdos_830_parts_i_R2
import Mathlib

-- Credit: @wqty123

open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_Erdos830_erdos_830_parts_i_R2.H1 := by
  refine ⟨(220, 284), ?_⟩
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
