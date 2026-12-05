import OMAStatements.S_mo_64159
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_64159.main := by
  intro x y h1 h2
  have hx : x = 1 := sub_eq_zero.mp h2
  have hy : y = 0 := by
    have h3 : y ^ 2 = 0 := by
      rw [hx] at h1
      linear_combination h1
    exact (pow_eq_zero_iff two_ne_zero).mp h3
  exact ⟨hx, hy, by rw [hy]; ring⟩
