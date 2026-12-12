import OMAStatements.S_mse_2327883
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2327883.main := by
  intro a b c A B C α β δ ha hA h1 h2
  have e0 := h1 0
  have e1 := h1 1
  have e2 := h1 (-1)
  have f0 := h2 0
  have f1 := h2 1
  have f2 := h2 (-1)
  have hb : b = -a * (α + β) / 2 := by linear_combination (1 / 4) * e1 - (1 / 4) * e2
  have hc : c = a * α * β := by linear_combination e0
  have hB : B = -A * (α + β + 2 * δ) / 2 := by linear_combination (1 / 4) * f1 - (1 / 4) * f2
  have hC : C = A * (α + δ) * (β + δ) := by linear_combination f0
  have l : (b ^ 2 - a * c) / a ^ 2 = (α - β) ^ 2 / 4 := by
    rw [hb, hc, div_eq_iff (pow_ne_zero 2 ha)]
    ring
  have r : (B ^ 2 - A * C) / A ^ 2 = (α - β) ^ 2 / 4 := by
    rw [hB, hC, div_eq_iff (pow_ne_zero 2 hA)]
    ring
  rw [l, r]
