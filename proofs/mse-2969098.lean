import OMAStatements.S_mse_2969098
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2969098.main := by
  intro c u v hc hu hv hden
  obtain ⟨hu1, hu2⟩ := abs_le.mp hu
  obtain ⟨hv1, hv2⟩ := abs_le.mp hv
  have hc0 : c ≠ 0 := hc.ne'
  have hc2 : 0 < c ^ 2 := by positivity
  have h1 : 0 ≤ (c - u) * (c - v) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (c + u) * (c + v) := mul_nonneg (by linarith) (by linarith)
  have hD : 0 < 1 + u * v / c ^ 2 := by
    have huv : -(c ^ 2) ≤ u * v := by nlinarith [h1, h2]
    have h3 : -1 ≤ u * v / c ^ 2 := by
      rw [le_div_iff₀ hc2]
      linarith
    rcases h3.lt_or_eq with h | h
    · linarith
    · exfalso
      apply hden
      linarith
  rw [abs_div, abs_of_pos hD, div_le_iff₀ hD, abs_le]
  have e : c * (1 + u * v / c ^ 2) = c + u * v / c := by
    field_simp <;> ring
  rw [e]
  have e1 : (c + u) * (c + v) / c = c + u * v / c + (u + v) := by
    field_simp <;> ring
  have e2 : (c - u) * (c - v) / c = c + u * v / c - (u + v) := by
    field_simp <;> ring
  have g1 : 0 ≤ (c + u) * (c + v) / c := div_nonneg h2 hc.le
  have g2 : 0 ≤ (c - u) * (c - v) / c := div_nonneg h1 hc.le
  constructor
  · linarith
  · linarith
