import OMAStatements.S_mo_83084
import Mathlib

-- The square of the quotient is b^2 / (a c) <= 1.

theorem OMA.solution : type_of% @OMA.S_mo_83084.main := by
  intro a b c ha hc h
  have hac : 0 < a * c := mul_pos ha hc
  have hsq : (b / (Real.sqrt a * Real.sqrt c)) ^ 2 ≤ 1 := by
    rw [div_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hc.le, div_le_one hac]
    exact h
  exact ⟨(sq_le_one_iff_abs_le_one _).mp hsq, by linarith⟩
