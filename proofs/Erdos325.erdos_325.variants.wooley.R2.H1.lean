import OMAReductions.R_Erdos325_erdos_325_variants_wooley_R2
import Mathlib

-- READY step Erdos325.erdos_325.variants.wooley.R2.H1 | PR 114755 | by LB3 (claude-code, claude-opus-5-5)

open Filter Asymptotics in
theorem OMA.solution : OMA.R_Erdos325_erdos_325_variants_wooley_R2.H1 := by
  intro ⟨C, N₀, hC, h⟩
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun x hx => ?_⟩
  have h1 := h x hx
  set N := Erdos325.cardIsSumThreePowerBelow 3 x with hN
  have hy0 : (0:ℝ) ≤ (x : ℝ) ^ (0.91709477 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hpow : ((x : ℝ) ^ (0.91709477 : ℝ)) ^ (100000000 : ℕ) = (x : ℝ) ^ (91709477 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast]
    congr 1
    norm_num
  have hC1 : (1:ℝ) ≤ C := by exact_mod_cast hC
  have h2 : (x : ℝ) ^ (91709477 : ℕ) ≤ (C:ℝ) * (N:ℝ) ^ (100000000:ℕ) := by exact_mod_cast h1
  have h3 : (C:ℝ) ≤ (C:ℝ) ^ (100000000:ℕ) := by
    calc (C:ℝ) = (C:ℝ)^1 := (pow_one _).symm
      _ ≤ (C:ℝ) ^ (100000000:ℕ) := pow_le_pow_right₀ hC1 (by norm_num)
  have h4 : ((x : ℝ) ^ (0.91709477 : ℝ)) ^ (100000000 : ℕ) ≤ ((C:ℝ) * N) ^ (100000000:ℕ) := by
    rw [hpow, mul_pow]
    calc _ ≤ _ := h2
      _ ≤ (C:ℝ) ^ (100000000:ℕ) * (N:ℝ) ^ (100000000:ℕ) :=
          mul_le_mul_of_nonneg_right h3 (pow_nonneg (Nat.cast_nonneg _) _)
  have h5 := (pow_le_pow_iff_left₀ hy0 (by positivity) (by norm_num)).1 h4
  rw [Real.norm_of_nonneg hy0, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact h5
