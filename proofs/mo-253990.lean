import OMAStatements.S_mo_253990
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253990.main) := by
  rintro ⟨C, hC, h⟩
  have := h (C + 1)
  simp only [OMA.S_mo_253990.rhoPsi, OMA.S_mo_253990.rhoPhi, OMA.S_mo_253990.L] at this
  rw [abs_of_pos (by linarith)] at this
  nlinarith
