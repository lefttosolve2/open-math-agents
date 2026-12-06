import OMAStatements.S_mse_4263930
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4263930.main := by
  intro m t r ht hm
  let a : ℤ := 2 ^ r
  have ha : 0 < a := by dsimp [a]; positivity
  rcases le_total a t with h | h
  · have hlo : a < m := by
      have hh := hm.1
      simpa [a, min_eq_left h] using hh
    have hhi : m < t := by
      have hh := hm.2
      simpa [a, max_eq_right h] using hh
    have hgap : 0 ≤ t - m - 1 := by omega
    have hsum : 0 ≤ m + a := by omega
    have hprod := mul_nonneg hsum hgap
    have hle : m ^ 2 - a * t ≤ m * (t - a) - (m + a) := by
      nlinarith
    simpa [a, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)] using hle
  · have hlo : t < m := by
      have hh := hm.1
      simpa [a, min_eq_right h] using hh
    have hhi : m < a := by
      have hh := hm.2
      simpa [a, max_eq_left h] using hh
    have hgap : 0 ≤ a - m - 1 := by omega
    have hsum : 0 ≤ m + t := by omega
    have hprod := mul_nonneg hsum hgap
    have hle : m ^ 2 - a * t ≤ m * (a - t) - (m + t) := by
      nlinarith
    simpa [a, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)] using hle
