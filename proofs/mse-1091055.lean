import OMAStatements.S_mse_1091055
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1091055.main := by
  intro S _
  ext x
  simp only [Subring.mem_top, iff_true]
  simpa using intCast_mem S x
