import OMAStatements.S_mse_2185022
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2185022.main := by
  first
    | exact Nat.isClosedEmbedding_coe_real.isClosed_range
    | exact Nat.closedEmbedding_coe_real.isClosed_range
    | exact Nat.closedEmbedding_coe_real.closed_range
