import OMAStatements.S_mse_2519646
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2519646.main := by
  constructor
  · intro a b
    constructor
    · rintro ⟨c, d, h⟩
      have h0 := h 0
      have h1 := h 1
      have h2 := h (-1)
      have h3 := h 2
      norm_num at h0 h1 h2 h3
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      exact ⟨1, 5, fun z => by ring⟩
  · intro z
    constructor
    · intro h
      have e : z ^ 4 + 7 * z ^ 3 + 20 * z ^ 2 + 39 * z + 45 = (z + 3) ^ 2 * ((z + 1 / 2) ^ 2 + 19 / 4) := by ring
      rw [e] at h
      have hq : 0 < (z + 1 / 2) ^ 2 + 19 / 4 := by positivity
      have h' : (z + 3) ^ 2 = 0 := by
        rcases mul_eq_zero.mp h with h | h
        · exact h
        · linarith
      have : z + 3 = 0 := (pow_eq_zero_iff two_ne_zero).mp h'
      linarith
    · rintro rfl
      norm_num
