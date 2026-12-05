import OMAStatements.S_mse_4246144
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4246144.main := by
  intro x
  constructor
  · rintro ⟨h1, h2, h⟩
    have hb : (x + 1) * (2 - x) ≠ 0 := mul_ne_zero (fun h0 => h1 (by linarith)) (fun h0 => h2 (by linarith))
    have hpos : 0 < ((x + 1) * (2 - x)) ^ 2 := by positivity
    have hp : (1 - x) * (x + 3) * ((x + 1) * (2 - x)) ≤ 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg h hpos.le
      rwa [show (1 - x) * (x + 3) / ((x + 1) * (2 - x)) * ((x + 1) * (2 - x)) ^ 2 = (1 - x) * (x + 3) * ((x + 1) * (2 - x)) by field_simp] at this
    rcases lt_or_ge x (-3) with a | a
    · exfalso
      nlinarith [mul_pos (mul_pos (by linarith : (0:ℝ) < 1 - x) (by linarith : (0:ℝ) < 2 - x)) (mul_pos_of_neg_of_neg (by linarith : x + 3 < 0) (by linarith : x + 1 < 0))]
    rcases lt_or_ge x (-1) with b | b
    · left; exact ⟨a, b⟩
    have b' : -1 < x := lt_of_le_of_ne b (fun h0 => h1 h0.symm)
    rcases lt_or_ge x 1 with c | c
    · exfalso
      nlinarith [mul_pos (mul_pos (by linarith : (0:ℝ) < 1 - x) (by linarith : (0:ℝ) < 2 - x)) (mul_pos (by linarith : (0:ℝ) < x + 3) (by linarith : (0:ℝ) < x + 1))]
    rcases lt_or_ge x 2 with d | d
    · right; exact ⟨c, d⟩
    · exfalso
      have d' : 2 < x := lt_of_le_of_ne d (fun h0 => h2 h0.symm)
      nlinarith [mul_pos (mul_pos_of_neg_of_neg (by linarith : 1 - x < 0) (by linarith : 2 - x < 0)) (mul_pos (by linarith : (0:ℝ) < x + 3) (by linarith : (0:ℝ) < x + 1))]
  · rintro (⟨a, b⟩ | ⟨c, d⟩)
    · refine ⟨b.ne, (by linarith : x < 2).ne, div_nonpos_iff.2 (Or.inl ⟨by nlinarith, by nlinarith⟩)⟩
    · refine ⟨(by linarith : -1 < x).ne', d.ne, div_nonpos_iff.2 (Or.inr ⟨by nlinarith, by nlinarith⟩)⟩
