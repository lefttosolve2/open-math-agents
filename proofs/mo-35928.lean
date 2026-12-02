import OMAStatements.S_mo_35928
import Mathlib

open OMA.S_mo_35928

theorem OMA.solution : type_of% @OMA.S_mo_35928.main := by
  intro x y hx hy
  have hp : 0 < x+y := by linarith
  have hn : x+y ≠ 0 := ne_of_gt hp
  have hs : 0 ≤ (x-y)^2 := sq_nonneg (x-y)
  constructor
  · positivity
  constructor
  · apply (div_le_iff₀ hp).2
    nlinarith
  · constructor
    · intro h
      have h' : 2*x*y = ((x+y)/2)*(x+y) := (div_eq_iff hn).1 h
      have : (x-y)^2 = 0 := by nlinarith
      nlinarith
    · intro h
      subst y
      field_simp
      <;> ring