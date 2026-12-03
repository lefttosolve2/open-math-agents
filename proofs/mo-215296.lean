import OMAStatements.S_mo_215296
import Mathlib

open OMA.S_mo_215296

theorem OMA.solution : type_of% @OMA.S_mo_215296.main := by
  intro r hr0 hr1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have h1mr : 0 < 1 - r ^ 2 := by nlinarith
    have hid : x ^ 2 + 2 * r * x * y + y ^ 2 = (x + r * y) ^ 2 + (1 - r ^ 2) * y ^ 2 := by ring
    rw [hid]
    rcases hxy with hx | hy
    · by_cases hy0 : y = 0
      · subst hy0; positivity
      · have : 0 < (1 - r ^ 2) * y ^ 2 := mul_pos h1mr (sq_pos_of_ne_zero hy0)
        linarith [sq_nonneg (x + r * y)]
    · have : 0 < (1 - r ^ 2) * y ^ 2 := mul_pos h1mr (sq_pos_of_ne_zero hy)
      linarith [sq_nonneg (x + r * y)]
  · intro x y hxy
    have h1mr : 0 < 1 - r ^ 2 := by nlinarith
    have hid : x ^ 2 - 2 * r * x * y + y ^ 2 = (x - r * y) ^ 2 + (1 - r ^ 2) * y ^ 2 := by ring
    rw [hid]
    rcases hxy with hx | hy
    · by_cases hy0 : y = 0
      · subst hy0; positivity
      · have : 0 < (1 - r ^ 2) * y ^ 2 := mul_pos h1mr (sq_pos_of_ne_zero hy0)
        linarith [sq_nonneg (x - r * y)]
    · have : 0 < (1 - r ^ 2) * y ^ 2 := mul_pos h1mr (sq_pos_of_ne_zero hy)
      linarith [sq_nonneg (x - r * y)]
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [R] at h01
    linarith
  · unfold D
    congr 1
    have h1 : 1 + -r = 1 - r := by ring
    have h2 : 1 - -r = 1 + r := by ring
    rw [h1, h2, add_comm]
