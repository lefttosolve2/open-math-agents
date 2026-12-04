import OMAStatements.S_mse_2101260
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2101260.main := by
  intro a ha hs hq
  have t := hq.tendsto_atTop_zero
  have hz := hs.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at t hz
  obtain ⟨N, hN⟩ := t 1 one_pos
  have mono : ∀ k : ℕ, |a N| ≤ |a (N + k)| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hN (N + k) (by omega)
      rw [Real.dist_eq, sub_zero, abs_div] at h1
      have hp : 0 < |a (N + k + 1)| := abs_pos.mpr (ha _)
      rw [div_lt_one hp] at h1
      show |a N| ≤ |a (N + k + 1)|
      linarith
  obtain ⟨M, hM⟩ := hz (|a N|) (abs_pos.mpr (ha N))
  have h2 := hM (N + M) (by omega)
  rw [Real.dist_eq, sub_zero] at h2
  linarith [mono M]
