import OMAStatements.S_mse_1429019
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1429019.main := by
  intro α β γ δ f g hf hg
  exact ⟨hf.1.prodMap hg.1, hf.2.prodMap hg.2⟩
