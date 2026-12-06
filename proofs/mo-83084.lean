import OMAStatements.S_mo_83084
import Mathlib

/-!
# Normalizing a positive semidefinite 2x2 matrix

Proves `OMA.S_mo_83084.main`:
From `0 < a`, `0 < c`, and `b ^ 2 ≤ a * c`, shows `(Real.sqrt a * Real.sqrt c) ^ 2 = a * c`
so `|b / (Real.sqrt a * Real.sqrt c)| ≤ 1` and `0 ≤ 1 - (b / (Real.sqrt a * Real.sqrt c)) ^ 2`.
-/

open OMA.S_mo_83084

namespace OMA.P_mo_83084

private lemma abs_ratio_le_one {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (h : b ^ 2 ≤ a * c) :
    |b / (Real.sqrt a * Real.sqrt c)| ≤ 1 := by
  have hden_pos : 0 < Real.sqrt a * Real.sqrt c := by positivity
  have hden_sq : (Real.sqrt a * Real.sqrt c) ^ 2 = a * c := by
    rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hc.le]
  have habs_le : |b| ≤ Real.sqrt a * Real.sqrt c := by
    rw [← sq_le_sq₀ (abs_nonneg b) hden_pos.le, sq_abs, hden_sq]
    exact h
  rw [abs_div, abs_of_pos hden_pos]
  exact (div_le_one hden_pos).mpr habs_le

end OMA.P_mo_83084

open OMA.S_mo_83084 OMA.P_mo_83084

theorem OMA.solution : type_of% @OMA.S_mo_83084.main := by
  intro a b c ha hc h
  have h1 : |b / (Real.sqrt a * Real.sqrt c)| ≤ 1 := abs_ratio_le_one ha hc h
  refine ⟨h1, ?_⟩
  have hsq : (b / (Real.sqrt a * Real.sqrt c)) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (b / (Real.sqrt a * Real.sqrt c))]
  linarith
