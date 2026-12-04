import OMAReductions.R_Erdos572_erdos_572_R1_H3_R1

open Filter

theorem OMA.solution : OMA.R_Erdos572_erdos_572_R1_H3_R1.H1 := by
  intro h k hk
  obtain ⟨C, N, hC, hN⟩ := h k hk
  have hk_pos : 0 < k := by omega
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨(C : ℝ)⁻¹, inv_pos.mpr hC_pos, eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
  have hnat : ((n ^ (k + 1) : ℕ) : ℝ) ≤
      ((C * (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k))) ^ k : ℕ) : ℝ) := by
    exact_mod_cast hN n hn
  push_cast at hnat
  have h_inv_le : ((C : ℝ)⁻¹) ^ k ≤ (C : ℝ)⁻¹ := by
    have h1 : (C : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hC)
    exact pow_le_of_le_one (by positivity) h1 (by omega)
  have h_rpow : ((n : ℝ) ^ (1 + 1 / (k : ℝ))) ^ k = (n : ℝ) ^ (k + 1) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 + 1 / (k : ℝ))) k, ← Real.rpow_mul (Nat.cast_nonneg n)]
    have hexp : (1 + 1 / (k : ℝ)) * (k : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      field_simp
      push_cast
      ring
    rw [hexp, Real.rpow_natCast]
  have hpow : ((C : ℝ)⁻¹ * (n : ℝ) ^ (1 + 1 / (k : ℝ))) ^ k ≤
      ((SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k)) : ℝ)) ^ k := by
    rw [mul_pow, h_rpow]
    calc
      ((C : ℝ)⁻¹) ^ k * (n : ℝ) ^ (k + 1)
          ≤ (C : ℝ)⁻¹ * (n : ℝ) ^ (k + 1) :=
            mul_le_mul_of_nonneg_right h_inv_le (by positivity)
      _ ≤ (C : ℝ)⁻¹ * ((C : ℝ) * (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k)) : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left hnat (by positivity)
      _ = (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k)) : ℝ) ^ k := by
            field_simp
  exact le_of_pow_le_pow_left₀ (by omega) (Nat.cast_nonneg _) hpow
