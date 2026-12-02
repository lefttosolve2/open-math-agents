import OMAStatements.S_mo_253840
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_253840.main := by
  intro k alpha y ha hy
  have hS : (k : ℝ) ≤ ∑ i : Fin k, y i := by
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hy i)
    simpa using this
  have hS0 : (0:ℝ) ≤ k := by positivity
  have hpos : 0 < 1 + ∑ i : Fin k, y i := by linarith
  have ht : (1 / (1 + ∑ i : Fin k, y i)) ^ (alpha / 2) ≤ (1 / (1 + (k:ℝ))) ^ (alpha / 2) := by
    apply Real.rpow_le_rpow (by positivity)
    · apply one_div_le_one_div_of_le (by positivity); linarith
    · linarith
  have h0 : 0 ≤ (1 / (1 + ∑ i : Fin k, y i)) ^ (alpha / 2) := by positivity
  unfold OMA.S_mo_253840.f OMA.S_mo_253840.lower
  constructor
  · apply one_div_le_one_div_of_le
    · positivity
    · apply pow_le_pow_left₀ (by positivity); linarith
  · rw [div_le_one (by positivity)]
    apply one_le_pow₀; linarith

