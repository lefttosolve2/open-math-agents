import OMAStatements.S_mo_309672
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_309672.main := by
  intro a b f hab hpres hinv hmid
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hfa : f a ∈ Set.Icc a b := hpres a ha
  let y : ℝ := (a + f a) / 2
  have hy : y ∈ Set.Icc a b := by
    dsimp [y]
    constructor <;> linarith [hfa.1, hfa.2]
  refine ⟨y, hy, ?_⟩
  have hmidpoint := hmid a ha (f a) hfa
  have hff : f (f a) = a := hinv a ha
  dsimp [y]
  rw [hmidpoint, hff]
  ring
