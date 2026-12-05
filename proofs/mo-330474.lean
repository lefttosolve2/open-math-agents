import OMAStatements.S_mo_330474
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_330474.main := by
  intro a b hab
  have hpos : 0 < a^2 + b^2 := by
    rcases hab with ha | hb
    · have : 0 < a^2 := sq_pos_of_ne_zero ha
      nlinarith [sq_nonneg b]
    · have : 0 < b^2 := sq_pos_of_ne_zero hb
      nlinarith [sq_nonneg a]
  refine ⟨?_, ?_, ?_⟩
  · intro m n
    ring
  · intro m n hmn
    have hunit : 1 ≤ m^2 + n^2 := by
      rcases hmn with hm | hn
      · have hsq : 0 < m^2 := sq_pos_of_ne_zero hm
        nlinarith [sq_nonneg n]
      · have hsq : 0 < n^2 := sq_pos_of_ne_zero hn
        nlinarith [sq_nonneg m]
    nlinarith [sq_nonneg (a*m-b*n), sq_nonneg (b*m+a*n)]
  · intro m n h1 h2
    have hid := (show (a*m-b*n)^2+(b*m+a*n)^2=(a^2+b^2)*(m^2+n^2) by ring)
    rw [h1, h2] at hid
    have hz : m^2 + n^2 = 0 := by nlinarith
    have hm2 : m^2 = 0 := by nlinarith [sq_nonneg n]
    have hn2 : n^2 = 0 := by nlinarith [sq_nonneg m]
    constructor
    · exact (sq_eq_zero_iff.mp hm2)
    · exact (sq_eq_zero_iff.mp hn2)
