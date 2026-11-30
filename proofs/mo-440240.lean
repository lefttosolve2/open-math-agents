import OMAStatements.S_mo_440240
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_440240.main := by
  intro f g x f1 f2 g1 g2 hf hf2 hg hg2
  have h := (hf.mul hg2).sub (hg.mul hf2)
  rw [hf.deriv, hg.deriv] at h
  exact h.congr_deriv (by ring)
