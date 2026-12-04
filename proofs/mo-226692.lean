import OMAStatements.S_mo_226692
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_226692.main := by
  intro G _ H K _ h
  have hdvd : K.index ∣ H.index := Subgroup.index_dvd_of_le h
  have hpos : 0 < H.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  exact ⟨hdvd, Nat.le_of_dvd hpos hdvd⟩
