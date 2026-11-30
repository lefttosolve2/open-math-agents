import OMAStatements.S_mo_253840
import Mathlib

open OMA.S_mo_253840 in
theorem OMA.solution : type_of% @OMA.S_mo_253840.main := by
  intro k alpha y ha hy
  have hS : (k : ℝ) ≤ ∑ i : Fin k, y i := by
    have := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) => hy i)
    simpa using this
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hpos : 0 < 1 + ∑ i : Fin k, y i := by linarith
  have h1 : 1 / (1 + ∑ i : Fin k, y i) ≤ 1 / (1 + (k : ℝ)) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have h2 : (1 / (1 + ∑ i : Fin k, y i)) ^ (alpha / 2) ≤ (1 / (1 + (k : ℝ))) ^ (alpha / 2) :=
    Real.rpow_le_rpow (by positivity) h1 (by linarith)
  have h3 : 0 ≤ (1 / (1 + ∑ i : Fin k, y i)) ^ (alpha / 2) := by positivity
  unfold f lower
  constructor
  · apply one_div_le_one_div_of_le
    · positivity
    · exact pow_le_pow_left₀ (by linarith) (by linarith) _
  · rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by linarith)
