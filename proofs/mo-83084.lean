import OMAStatements.S_mo_83084
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_83084.main := by
  intro a b c ha hc hb
  have hs : Real.sqrt a * Real.sqrt c = Real.sqrt (a * c) := (Real.sqrt_mul ha.le c).symm
  have hpos : 0 < Real.sqrt (a * c) := Real.sqrt_pos.2 (mul_pos ha hc)
  have hle : |b| ≤ Real.sqrt (a * c) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hb
  have h1 : |b / (Real.sqrt a * Real.sqrt c)| ≤ 1 := by
    rw [hs, abs_div, abs_of_pos hpos, div_le_one hpos]
    exact hle
  refine ⟨h1, ?_⟩
  have h2 : (b / (Real.sqrt a * Real.sqrt c)) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (b / (Real.sqrt a * Real.sqrt c))]
  linarith
