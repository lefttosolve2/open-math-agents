import OMAStatements.S_mo_240464
import Mathlib

/- If both minors vanished then `a * (e*h - f*g) = 0` and `c * (e*h - f*g) = 0`, so `a = c = 0`,
contradicting `a*d - b*c ≠ 0`. -/
theorem OMA.solution : type_of% @OMA.S_mo_240464.main := by
  intro a b c d e f g h h1 h2
  by_contra hcon
  push_neg at hcon
  obtain ⟨h3, h4⟩ := hcon
  have ha : a = 0 := by
    have h5 : a * (e*h - f*g) = 0 := by linear_combination e * h4 - f * h3
    rcases mul_eq_zero.mp h5 with h' | h'
    · exact h'
    · exact absurd h' h2
  have hc : c = 0 := by
    have h5 : c * (e*h - f*g) = 0 := by linear_combination g * h4 - h * h3
    rcases mul_eq_zero.mp h5 with h' | h'
    · exact h'
    · exact absurd h' h2
  apply h1
  rw [ha, hc]
  ring
