import OMAStatements.S_mo_83084
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_83084.main := by
  intro a b c ha hc hb
  have hs : 0 < Real.sqrt a * Real.sqrt c := mul_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hc)
  have hsq : (Real.sqrt a * Real.sqrt c) ^ 2 = a * c := by
    rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hc.le]
  have h1 : |b / (Real.sqrt a * Real.sqrt c)| ≤ 1 := by
    rw [abs_div, abs_of_pos hs, div_le_one hs]
    exact abs_le_of_sq_le_sq' (by rw [hsq]; exact hb) hs.le |> fun h => abs_le.2 h
  refine ⟨h1, ?_⟩
  have : (b / (Real.sqrt a * Real.sqrt c)) ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (b / (Real.sqrt a * Real.sqrt c))]
  linarith
