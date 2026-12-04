import OMAReductions.R_Erdos810_erdos_810_R1_H2_R1

open Filter

theorem OMA.solution : OMA.R_Erdos810_erdos_810_R1_H2_R1.H1 := by
  rintro ⟨C, K, hC, h⟩
  have hCpos : (0:ℝ) < (C:ℝ) := by exact_mod_cast hC
  refine ⟨1 / (C:ℝ), by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop K] with k hk
  obtain ⟨G, color, hle, hcol⟩ := h k hk
  refine ⟨G, color, ?_, hcol⟩
  have h2 : ((2:ℕ) ^ k) ^ 2 = 2 ^ (2 * k) := by
    rw [← pow_mul, mul_comm k 2]
  have h4 : ((2:ℕ) ^ k) ^ 2 ≤ C * G.edgeSet.ncard := by
    rw [h2]
    exact hle
  have h3 : ((2 ^ k : ℕ) : ℝ) ^ 2 ≤ (C:ℝ) * (G.edgeSet.ncard : ℝ) := by
    have h5 := (Nat.cast_le (α := ℝ)).2 h4
    rw [Nat.cast_mul, Nat.cast_pow] at h5
    exact h5
  rw [one_div, inv_mul_le_iff₀ hCpos]
  exact h3
