import OMAReductions.R_Erdos830_erdos_830_parts_i_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos830_erdos_830_parts_i_R2.H1 := by
  refine ⟨(220, 284), ?_⟩
  show IsAmicable 220 284
  refine ⟨?_, ?_, by decide⟩
  · rw [ArithmeticFunction.sigma_apply]; decide
  · rw [ArithmeticFunction.sigma_apply]; decide
