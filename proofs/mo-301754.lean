import OMAStatements.S_mo_301754
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301754.main := by
  intro a g f w ha
  have h1a : 0 < 1 + a := by linarith
  by_cases h : 0 ≤ f + g
  · rw [if_pos h]
    constructor
    · intro hw
      by_cases h2 : 0 ≤ g + w
      · rw [max_eq_right h2] at hw
        rw [eq_div_iff h1a.ne']
        linarith
      · rw [max_eq_left (not_le.1 h2).le] at hw
        exfalso
        apply h2
        linarith
    · intro hw
      have h3 := (eq_div_iff h1a.ne').1 hw
      have h4 : 0 ≤ g + w := by
        by_contra hneg
        have h5 := not_le.1 hneg
        nlinarith
      rw [max_eq_right h4]
      linarith
  · rw [if_neg h]
    constructor
    · intro hw
      by_cases h2 : 0 ≤ g + w
      · rw [max_eq_right h2] at hw
        exfalso
        apply h
        nlinarith
      · rw [max_eq_left (not_le.1 h2).le] at hw
        linarith
    · intro hw
      rw [hw, max_eq_left (by linarith)]
      ring
