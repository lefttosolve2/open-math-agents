import OMAStatements.S_mo_132854
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_132854.main := by
  intro E F _ _ _ _ J K ω η hω hη hωinv hηinv
  constructor
  · intro e f hne
    rcases hne with he | hf
    · by_cases hf : f = 0
      · simpa [hf] using hω e he
      · exact add_pos (hω e he) (hη f hf)
    · by_cases he : e = 0
      · simpa [he] using hη f hf
      · exact add_pos (hω e he) (hη f hf)
  · intro e₁ e₂ f₁ f₂
    rw [hωinv e₁ e₂, hηinv f₁ f₂]
