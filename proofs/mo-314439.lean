import OMAStatements.S_mo_314439
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_314439.main := by
  intro X d d' A B r p hA hB h
  constructor
  · intro x hx
    have hx' : d p x < r / B := hx
    rw [lt_div_iff₀ hB] at hx'
    have h2 := (h p x).2
    show d' p x < r
    linarith [mul_comm (d p x) B]
  · intro x hx
    have hx' : d' p x < r := hx
    show d p x < r / A
    rw [lt_div_iff₀ hA]
    have h2 := (h p x).1
    linarith [mul_comm (d p x) A]
