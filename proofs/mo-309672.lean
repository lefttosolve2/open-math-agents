import OMAStatements.S_mo_309672
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_309672.main := by
  intro a b f hab hmem hinv hmid
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hfa : f a ∈ Set.Icc a b := hmem a ha
  refine ⟨(a + f a) / 2, ⟨by linarith [hfa.1], by linarith [hfa.2]⟩, ?_⟩
  rw [hmid a ha (f a) hfa, hinv a ha, add_comm]
