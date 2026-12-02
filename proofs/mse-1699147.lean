import OMAStatements.S_mse_1699147
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1699147.main := by
  rintro A B C D ⟨e⟩ ⟨f⟩
  exact ⟨Equiv.prodCongr e f⟩
