import OMAStatements.S_mse_4562
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4562.main := by
  intro A B hA hB h
  exact csSup_le hA (fun a ha => le_csInf hB (fun b hb => (h a ha b hb).le))
