import OMAStatements.S_mse_2025622
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2025622.main := by
  intro n M hM
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top M (lt_top_iff_ne_top.mpr hM)
  exact ⟨f, hf, fun x hx => LinearMap.mem_ker.mp (hle hx)⟩
