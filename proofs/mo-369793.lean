import OMAStatements.S_mo_369793
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369793.main := by
  intro X Y f g s
  rcases s with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  simp [OMA.S_mo_369793.step]
  grind
