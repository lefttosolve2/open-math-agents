import OMAStatements.S_mse_1733683
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1733683.main := by
  intro E hE hb
  obtain ⟨u, _, h, hm⟩ := exists_seq_tendsto_sSup hE hb
  exact ⟨u, hm, h⟩
