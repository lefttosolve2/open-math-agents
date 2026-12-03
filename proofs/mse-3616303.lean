import OMAStatements.S_mse_3616303
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3616303.main := by
  intro X _ _ x
  exact CompactSpace.tendsto_subseq x
