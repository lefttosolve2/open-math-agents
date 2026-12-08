import OMAStatements.S_mo_253990

open OMA.S_mo_253990

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253990.main) := by
  rintro ⟨C,hC,h⟩
  have h' := h (C + 1)
  unfold rhoPsi L rhoPhi at h'
  rw [abs_of_pos (by positivity)] at h'
  nlinarith
