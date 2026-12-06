import OMAReductions.R_Erdos233_erdos_233_R2
import Mathlib

open Filter Asymptotics in
theorem OMA.solution : OMA.R_Erdos233_erdos_233_R2.H1 := by
  rintro ⟨C, N₀, h⟩
  refine Asymptotics.IsBigO.of_bound (4 * (C : ℝ)) ?_
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hb := h N hN0
  have hbR : ((∑ n ∈ Finset.range N, (primeGap n) ^ 2 : ℕ) : ℝ) ≤
      (C : ℝ) * N * ((Nat.log 2 N : ℕ) : ℝ) ^ 2 := by exact_mod_cast hb
  have hpow : (2 : ℕ) ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hl : ((Nat.log 2 N : ℕ) : ℝ) * Real.log 2 ≤ Real.log N := by
    have := Real.log_le_log (by positivity) (show ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ N by exact_mod_cast hpow)
    simpa [Real.log_pow] using this
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hK0 : (0 : ℝ) ≤ ((Nat.log 2 N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hK : ((Nat.log 2 N : ℕ) : ℝ) ≤ 2 * Real.log N := by nlinarith
  have hsq : ((Nat.log 2 N : ℕ) : ℝ) ^ 2 ≤ 4 * Real.log N ^ 2 := by nlinarith
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ ((∑ n ∈ Finset.range N, (primeGap n) ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast at hbR hs0
  rw [Real.norm_of_nonneg hs0, Real.norm_of_nonneg (by positivity)]
  calc (∑ x ∈ Finset.range N, ((primeGap x : ℕ) : ℝ) ^ 2)
      ≤ (C : ℝ) * N * ((Nat.log 2 N : ℕ) : ℝ) ^ 2 := hbR
    _ ≤ (C : ℝ) * N * (4 * Real.log N ^ 2) := by gcongr
    _ = 4 * (C : ℝ) * (N * Real.log N ^ 2) := by ring
