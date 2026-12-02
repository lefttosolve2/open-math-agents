import OMAReductions.R_Green43_green_43_variants_alon_peres_R1

-- Step Green43.green_43.variants.alon_peres.R1.H1: bridge p^0.49 < L to p^49 < L^100.

open Filter

theorem OMA.solution : OMA.R_Green43_green_43_variants_alon_peres_R1.H1 := by
  intro h
  filter_upwards [h] with p hp hprime A hA
  obtain ⟨n, hn⟩ := hp hprime A hA
  refine ⟨n, fun L hL => hn L ?_⟩
  have h0 : (0 : ℝ) ≤ (p : ℝ) ^ (0.49 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have key : ((p : ℝ) ^ (0.49 : ℝ)) ^ (100 : ℕ) = (p : ℝ) ^ (49 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), ← Real.rpow_natCast]
    norm_num
  have hlt : ((p : ℝ) ^ (0.49 : ℝ)) ^ (100 : ℕ) < (L : ℝ) ^ (100 : ℕ) :=
    pow_lt_pow_left₀ hL h0 (by norm_num)
  rw [key] at hlt
  exact_mod_cast hlt
