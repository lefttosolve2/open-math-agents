import OMAStatements.S_mo_309672
import Mathlib

open OMA.S_mo_309672


theorem OMA.solution : type_of% @OMA.S_mo_309672.main := by
  intro a b f hab hmap hinv hmid
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hfa := hmap a ha
  refine ⟨(a + f a)/2, ⟨by linarith [hfa.1], by linarith [hfa.2]⟩, ?_⟩
  rw [hmid a ha (f a) hfa, hinv a ha]; ring
