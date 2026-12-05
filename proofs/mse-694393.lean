import OMAStatements.S_mse_694393
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_694393.main := by
  intro S hne hA hB h
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => ?_⟩⟩
  have h1 := le_csSup hA hy
  have h2 := csInf_le hB hy
  have h3 := le_csSup hA hx
  have h4 := csInf_le hB hx
  linarith
