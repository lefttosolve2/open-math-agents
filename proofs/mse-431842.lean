import OMAStatements.S_mse_431842
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_431842.main := by
  intro T G
  constructor
  · intro h
    by_contra hc
    apply h
    intro x hx
    by_contra hg
    exact hc ⟨x, hx, hg⟩
  · rintro ⟨x, hx, hg⟩ h
    exact hg (h x hx)
