import OMAStatements.S_mse_528089
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_528089.main := by
  intro A B hAB hA hBb hBa
  obtain ⟨a, ha⟩ := hA
  refine ⟨csInf_le_csInf hBb ⟨a, ha⟩ hAB, ?_, csSup_le_csSup hBa ⟨a, ha⟩ hAB⟩
  exact (csInf_le (hBb.mono hAB) ha).trans (le_csSup (hBa.mono hAB) ha)
