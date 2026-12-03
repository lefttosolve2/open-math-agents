import OMAStatements.S_mse_948587
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_948587.main := by
  intro x ε hε
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - ε / 2 < x by linarith)
  obtain ⟨q', hq1', hq2'⟩ := exists_rat_btwn (show x < x + ε / 2 by linarith)
  exact ⟨q, q', hq2, hq1', by linarith⟩
