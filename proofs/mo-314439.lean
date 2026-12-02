import OMAStatements.S_mo_314439
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_314439.main := by
  intro X d d' A B r p hA hB h
  constructor
  · intro x hx
    have hx' : d p x < r / B := hx
    have h2 := (h p x).2
    rw [lt_div_iff₀ hB] at hx'
    show d' p x < r
    nlinarith
  · intro x hx
    have hx' : d' p x < r := hx
    have h1 := (h p x).1
    show d p x < r / A
    rw [lt_div_iff₀ hA]
    nlinarith
