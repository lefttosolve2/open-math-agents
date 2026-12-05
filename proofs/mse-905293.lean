import OMAStatements.S_mse_905293
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_905293.main := by
  intro a b h
  constructor
  · intro H
    have ha : 0 < a := by simpa using H 1 0 (by simp)
    refine ⟨ha, ?_⟩
    have hb := H (-h) a (by intro e; simp only [Prod.mk.injEq] at e; linarith [e.2])
    nlinarith [hb, ha]
  · rintro ⟨ha, hd⟩ x y hxy
    by_cases hy : y = 0
    · subst hy
      have hx : x ≠ 0 := by
        intro hx
        apply hxy
        simp [hx]
      have hx2 : 0 < x ^ 2 := lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 hx))
      nlinarith [mul_pos ha hx2]
    · have hy2 : 0 < y ^ 2 := lt_of_le_of_ne (sq_nonneg y) (Ne.symm (pow_ne_zero 2 hy))
      nlinarith [sq_nonneg (a * x + h * y), mul_pos (sub_pos.mpr hd) hy2]
