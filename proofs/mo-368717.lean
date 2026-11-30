import OMAStatements.S_mo_368717
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_368717.main := by
  refine ⟨fun _ y => y, continuous_snd, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
  rintro ⟨h, hinj, hadd⟩
  have h0 : ∀ x, h x = 0 := by
    intro x
    have := hadd x x
    linarith
  have := hinj ((h0 0).trans (h0 1).symm)
  norm_num at this
