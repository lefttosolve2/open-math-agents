import OMAStatements.S_mo_253990

open OMA.S_mo_253990

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253990.main) := by
  rintro ⟨C, hC, h⟩
  have hbound := h (C + 1)
  simp only [rhoPsi, L, rhoPhi] at hbound
  rw [abs_of_pos (by linarith : 0 < C + 1)] at hbound
  nlinarith
