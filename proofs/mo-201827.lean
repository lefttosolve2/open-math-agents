import OMAStatements.S_mo_201827
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_201827.main := by
  intro t x s ht
  rcases abs_cases x with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
  rcases abs_cases (x - t) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases abs_cases (x - t / 2) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
  constructor <;> intro h <;> (try rcases h with ⟨ha, hb⟩) <;> (try constructor) <;> linarith
