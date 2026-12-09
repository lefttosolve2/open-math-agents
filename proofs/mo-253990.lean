-- Credit: @longvvy
import OMAStatements.S_mo_253990

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253990.main) := by
  rintro ⟨C, hC, h⟩
  have h1 := h (C + 1)
  unfold OMA.S_mo_253990.rhoPsi OMA.S_mo_253990.rhoPhi OMA.S_mo_253990.L at h1
  rw [abs_of_pos (by linarith)] at h1
  nlinarith
