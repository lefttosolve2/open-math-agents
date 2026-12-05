import OMAReductions.R_mo_360182_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_360182_R1.H1 := by
  constructor
  · intro a b hab
    dsimp only at hab
    nlinarith
  · intro x _hx
    ring
