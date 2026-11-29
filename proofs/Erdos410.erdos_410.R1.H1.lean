import OMAReductions.R_Erdos410_erdos_410_R1

-- Credit: @Oceanswave
/-! `rpow`-inversion and exponential-growth bridge (`Erdos410.erdos_410.R1.H1`). -/

open ArithmeticFunction Filter

theorem OMA.solution : OMA.R_Erdos410_erdos_410_R1.H1 := by
  intro h2 n hn
  rw [tendsto_atTop_atTop]
  intro B
  set M : ℕ := max 1 ⌈B⌉₊
  obtain ⟨K, hK⟩ := h2 n (by omega) M
  refine ⟨max K 1, fun k hk => ?_⟩
  have hkK : K ≤ k := (le_max_left _ _).trans hk
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hpow_r : (M : ℝ) ^ k ≤ ((sigma 1)^[k] n : ℝ) := by exact_mod_cast hK k hkK
  have hM_le : (M : ℝ) ≤ ((sigma 1)^[k] n : ℝ) ^ (1 / (k : ℝ)) := by
    have h1 := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg M) k) hpow_r
      (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg M),
      mul_one_div_cancel hk_pos.ne', Real.rpow_one] at h1
    exact h1
  have hBM : B ≤ (M : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast le_max_right 1 _)
  exact hBM.trans hM_le
