import OMAStatements.S_mo_379382
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_379382.main := by
  intro a b c ha
  constructor
  · rintro ⟨r, h1, h2⟩
    linear_combination (-4*a) * h1 + (2*a*r + b) * h2
  · intro h
    have h2a : (2*a) ≠ 0 := mul_ne_zero two_ne_zero ha
    have hr : 2*a*(-b/(2*a)) + b = 0 := by
      field_simp
      ring
    refine ⟨-b/(2*a), ?_, hr⟩
    have h4 : (4*a) * (a*(-b/(2*a))^2+b*(-b/(2*a))+c) = 0 := by
      linear_combination (2*a*(-b/(2*a)) + b) * hr - h
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact absurd h5 (mul_ne_zero (by norm_num) ha)
    · exact h5
