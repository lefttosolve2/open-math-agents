import OMAStatements.S_mo_215296
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_215296.main := by
  intro r hr0 hr1
  have h1 : 0 < 1 - r ^ 2 := by nlinarith
  refine ⟨fun x y h => ?_, fun x y h => ?_, ?_, ?_⟩
  · rcases h with h | h
    · have hx : 0 < x ^ 2 := lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 h))
      nlinarith [sq_nonneg (y + r * x), mul_pos h1 hx]
    · have hy : 0 < y ^ 2 := lt_of_le_of_ne (sq_nonneg y) (Ne.symm (pow_ne_zero 2 h))
      nlinarith [sq_nonneg (x + r * y), mul_pos h1 hy]
  · rcases h with h | h
    · have hx : 0 < x ^ 2 := lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 h))
      nlinarith [sq_nonneg (y - r * x), mul_pos h1 hx]
    · have hy : 0 < y ^ 2 := lt_of_le_of_ne (sq_nonneg y) (Ne.symm (pow_ne_zero 2 h))
      nlinarith [sq_nonneg (x - r * y), mul_pos h1 hy]
  · intro h
    have h2 := congrFun (congrFun h 0) 1
    simp [OMA.S_mo_215296.R] at h2
    linarith
  · have e1 : (1 : ℝ) + -r = 1 - r := by ring
    have e2 : (1 : ℝ) - -r = 1 + r := by ring
    simp only [OMA.S_mo_215296.D, e1, e2]
    rw [add_comm (Real.log (1 + r) ^ 2)]
