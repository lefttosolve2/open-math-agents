import OMAStatements.S_mo_319154
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319154.main := by
  intro C A B hC hA hB
  refine ⟨Real.sqrt (B / (2 * (C * A + 1))), ?_, ?_⟩
  · apply Real.sqrt_pos.mpr; positivity
  · have hD : 0 < C * A + 1 := by positivity
    have hs : Real.sqrt (B / (2 * (C * A + 1))) ^ 2 = B / (2 * (C * A + 1)) :=
      Real.sq_sqrt (by positivity)
    have h4 : Real.sqrt (B / (2 * (C * A + 1))) ^ 4 = (B / (2 * (C * A + 1))) ^ 2 := by
      rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, hs]
    rw [h4, hs]
    have hx : 0 < B / (2 * (C * A + 1)) := by positivity
    have hcx : (C * A) * (B / (2 * (C * A + 1))) < B := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    nlinarith
