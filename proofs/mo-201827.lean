import OMAStatements.S_mo_201827
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_201827.main := by
  intro t x s ht
  rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (x - t) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases abs_cases (x - t / 2) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  rw [h1, h2, h3] <;>
  constructor <;>
  first
  | (rintro ⟨_, _⟩; linarith)
  | (intro; constructor <;> linarith)
