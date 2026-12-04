import OMAStatements.S_mse_409062
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_409062.main := by
  intro f
  constructor
  · intro h
    refine ⟨fun x => f x - x, fun x => ?_, fun x => by ring⟩
    have := h x
    show f (1 - x) - (1 - x) = f x - x
    linarith
  · rintro ⟨g, hg, hf⟩ x
    rw [hf, hf, hg]
    ring
