import OMAStatements.S_mo_83084
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_83084.main := by
  intro a b c ha hc h
  have hs2 : (Real.sqrt a * Real.sqrt c) ^ 2 = a * c := by
    rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hc.le]
  have h1 : (b / (Real.sqrt a * Real.sqrt c)) ^ 2 ≤ 1 := by
    rw [div_pow, hs2, div_le_one (mul_pos ha hc)]
    exact h
  generalize b / (Real.sqrt a * Real.sqrt c) = t at h1 ⊢
  exact ⟨abs_le.mpr ⟨by nlinarith [sq_nonneg (t + 1)], by nlinarith [sq_nonneg (t - 1)]⟩,
    by linarith⟩
