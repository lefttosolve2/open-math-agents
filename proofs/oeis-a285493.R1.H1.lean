import OMAReductions.R_oeis_a285493_R1
import Mathlib

-- Credit: @wqty123

open OMA.S_oeis_a285493

theorem OMA.solution : OMA.R_oeis_a285493_R1.H1 := by
  intro a ha
  constructor
  · intro x hx
    exact (ha x hx).1
  · intro x hx y hy hxy
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exact absurd hxy ((ha y hy).2.1 x hx hlt)
    · exact heq
    · exact absurd hxy.symm ((ha x hx).2.1 y hy hgt)
