import OMAReductions.R_Erdos734_erdos_734_R1

-- Credit: @Oceanswave
/-! Pure-`ℕ` square-root and empty-size bridge (`Erdos734.erdos_734.R1.H1`). -/

open Filter Asymptotics
open scoped Classical

theorem OMA.solution : OMA.R_Erdos734_erdos_734_R1.H1 := by
  rintro ⟨K, N, hmain⟩
  set K' : ℕ := max K 1
  have hK'_pos : (0 : ℝ) < (K' : ℝ) := by exact_mod_cast (by omega : 0 < K')
  refine ⟨Real.sqrt (K' : ℝ), Real.sqrt_pos.mpr hK'_pos, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨H, hPBD, hlt, hbound⟩ := hmain n hn
  refine ⟨H, hPBD, hlt, fun t => ?_⟩
  by_cases htn : t < n
  · have hnat : ({e ∈ H | e.card = t}.card) ^ 2 ≤ K' * n :=
      (hbound t htn).trans (Nat.mul_le_mul_right n (le_max_left K 1))
    have hreal : (({e ∈ H | e.card = t}.card : ℝ)) ^ 2 ≤ (K' : ℝ) * (n : ℝ) := by
      exact_mod_cast hnat
    have hsqrt := Real.sqrt_le_sqrt hreal
    rw [Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_mul hK'_pos.le] at hsqrt
    exact hsqrt
  · have hempty : {e ∈ H | e.card = t} = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e he hcard
      have := hlt e he
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
