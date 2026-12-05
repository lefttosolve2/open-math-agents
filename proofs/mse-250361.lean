import OMAStatements.S_mse_250361
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_250361.main := by
  intro a
  constructor
  · rintro ⟨x, hx⟩
    have e : (2 * (a - 1) * x + 3 * (a + 1)) ^ 2 = -(7 * a ^ 2 - 50 * a + 7) := by
      linear_combination 4 * (a - 1) * hx
    nlinarith [sq_nonneg (2 * (a - 1) * x + 3 * (a + 1))]
  · intro h
    by_cases ha : a = 1
    · subst ha
      exact ⟨0, by ring⟩
    · have ha' : a - 1 ≠ 0 := sub_ne_zero.mpr ha
      have hD : 0 ≤ -(7 * a ^ 2 - 50 * a + 7) := by linarith
      have hs := Real.sq_sqrt hD
      refine ⟨(-3 * (a + 1) + Real.sqrt (-(7 * a ^ 2 - 50 * a + 7))) / (2 * (a - 1)), ?_⟩
      have hx2 : 2 * (a - 1) * ((-3 * (a + 1) + Real.sqrt (-(7 * a ^ 2 - 50 * a + 7))) / (2 * (a - 1))) + 3 * (a + 1) = Real.sqrt (-(7 * a ^ 2 - 50 * a + 7)) := by
        field_simp <;> ring
      have h4 : 4 * (a - 1) * ((a - 1) * ((-3 * (a + 1) + Real.sqrt (-(7 * a ^ 2 - 50 * a + 7))) / (2 * (a - 1))) ^ 2 + 3 * (a + 1) * ((-3 * (a + 1) + Real.sqrt (-(7 * a ^ 2 - 50 * a + 7))) / (2 * (a - 1))) + 4 * (a - 1)) = 0 := by
        linear_combination (2 * (a - 1) * ((-3 * (a + 1) + Real.sqrt (-(7 * a ^ 2 - 50 * a + 7))) / (2 * (a - 1))) + 3 * (a + 1) + Real.sqrt (-(7 * a ^ 2 - 50 * a + 7))) * hx2 + hs
      rcases mul_eq_zero.mp h4 with h0 | h0
      · exfalso
        apply ha'
        linarith
      · exact h0
