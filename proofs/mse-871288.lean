import OMAStatements.S_mse_871288
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_871288.main := by
  intro a b c ha hb hc
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have hb1 : 0 < 1 - b := by
    by_contra hh
    push_neg at hh
    nlinarith
  have hc1 : 0 < 1 - c := by
    by_contra hh
    push_neg at hh
    nlinarith
  have ha1 : 0 < 1 - a := by
    by_contra hh
    push_neg at hh
    nlinarith
  have p1 : a * (1 - a) ≤ 1 / 4 := by nlinarith [sq_nonneg (a - 1 / 2)]
  have p2 : b * (1 - b) ≤ 1 / 4 := by nlinarith [sq_nonneg (b - 1 / 2)]
  have p3 : c * (1 - c) ≤ 1 / 4 := by nlinarith [sq_nonneg (c - 1 / 2)]
  have q12 : 1 / 16 < (a * (1 - b)) * (b * (1 - c)) := by nlinarith
  have q : 1 / 64 < (a * (1 - b)) * (b * (1 - c)) * (c * (1 - a)) := by nlinarith
  have r12 : (a * (1 - a)) * (b * (1 - b)) ≤ 1 / 16 := by
    nlinarith [mul_pos ha ha1, mul_pos hb hb1]
  have r : (a * (1 - a)) * (b * (1 - b)) * (c * (1 - c)) ≤ 1 / 64 := by
    nlinarith [mul_pos ha ha1, mul_pos hb hb1, mul_pos hc hc1, mul_pos (mul_pos ha ha1) (mul_pos hb hb1)]
  have e : (a * (1 - b)) * (b * (1 - c)) * (c * (1 - a)) = (a * (1 - a)) * (b * (1 - b)) * (c * (1 - c)) := by ring
  linarith
