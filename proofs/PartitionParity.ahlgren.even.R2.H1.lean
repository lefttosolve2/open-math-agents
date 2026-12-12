import OMAReductions.R_PartitionParity_ahlgren_even_R2
import Mathlib

open Nat Real Filter Topology Asymptotics Polynomial

theorem OMA.solution : OMA.R_PartitionParity_ahlgren_even_R2.H1 := by
  intro h2 r t ht
  obtain ⟨K, X₀, h⟩ := h2 r t ht
  refine Asymptotics.IsBigO.of_bound (√(K : ℝ)) ?_
  filter_upwards [eventually_ge_atTop (max X₀ 0)] with X hX
  have hX0 : 0 ≤ X := le_trans (le_max_right _ _) hX
  have hc0 : (0 : ℝ) ≤ ({n : ℕ | n ≤ X ∧ n ≡ r [MOD t] ∧ Even (partitionNumber n)}.ncard : ℝ) := Nat.cast_nonneg _
  have hb := h X (le_trans (le_max_left _ _) hX)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hc0]
  calc √X ≤ √((K : ℝ) * ({n : ℕ | n ≤ X ∧ n ≡ r [MOD t] ∧ Even (partitionNumber n)}.ncard : ℝ) ^ 2) := Real.sqrt_le_sqrt hb
    _ = √(K : ℝ) * ({n : ℕ | n ≤ X ∧ n ≡ r [MOD t] ∧ Even (partitionNumber n)}.ncard : ℝ) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hc0]
