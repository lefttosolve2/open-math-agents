import OMAReductions.R_Green86_green_86_R1_H2_R1

open Green86

theorem OMA.solution : OMA.R_Green86_green_86_R1_H2_R1.H1 := by
  intro h c hc _
  set k := max 2 (Nat.ceil (1 / c))
  have hk2 : 2 ≤ k := le_max_left 2 _
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ge : 1 / c ≤ (k : ℝ) := le_trans (Nat.le_ceil (1 / c)) (by exact_mod_cast le_max_right 2 _)
  have hinv_le : (1 : ℝ) / (k : ℝ) ≤ c := by
    rw [div_le_iff₀ hk_pos]
    have h1 := (div_le_iff₀ hc).mp hk_ge
    linarith
  obtain ⟨n₀, hn₀⟩ := h k hk2
  refine ⟨max n₀ 1, ?_⟩
  intro A hA
  have hAn0 : n₀ ≤ A.card := le_trans (le_max_left n₀ 1) hA
  have hA1 : 1 ≤ A.card := le_trans (le_max_right n₀ 1) hA
  have hAge1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA1
  obtain ⟨θ, hθ⟩ := hn₀ A hAn0
  refine ⟨θ, ?_⟩
  intro t
  have hpowR : ((numInInterval A θ t : ℝ)) ^ k ≤ (A.card : ℝ) := by
    exact_mod_cast hθ t
  have hroot := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) k) hpowR
    (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
  have hlhs : (((numInInterval A θ t : ℝ)) ^ k) ^ ((1 : ℝ) / (k : ℝ)) = (numInInterval A θ t : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    simp [hk_pos.ne']
  rw [hlhs] at hroot
  exact le_trans hroot (Real.rpow_le_rpow_of_exponent_le hAge1 hinv_le)
