import OMAReductions.R_LennonPittel_lennon_pittel_conjecture_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_LennonPittel_lennon_pittel_conjecture_R2_H2_R1_H2_R1.H1 := by
  rintro ⟨K, hK⟩
  refine ⟨(K : ℝ) * (Real.log 2)⁻¹ ^ 2, fun n => ?_⟩
  have h1 := hK n
  have hpow : (2 : ℕ) ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  have hpow_real : ((2 : ℝ) ^ Nat.log 2 (n + 2)) ≤ (n : ℝ) + 2 := by
    exact_mod_cast hpow
  have hlog_le : Real.log ((2 : ℝ) ^ Nat.log 2 (n + 2)) ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by positivity) hpow_real
  rw [Real.log_pow] at hlog_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnatlog : (Nat.log 2 (n + 2) : ℝ) ≤ (Real.log 2)⁻¹ * Real.log ((n : ℝ) + 2) := by
    rw [inv_mul_eq_div, le_div_iff₀ hlog2_pos]
    exact hlog_le
  have hprod : (((n + 2) * Nat.log 2 (n + 2) : ℕ) : ℝ) ≤
      (Real.log 2)⁻¹ * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) := by
    push_cast
    have hmul := mul_le_mul_of_nonneg_left hnatlog (show (0 : ℝ) ≤ (n : ℝ) + 2 by positivity)
    linarith
  have hsq : (((n + 2) * Nat.log 2 (n + 2) : ℕ) : ℝ) ^ 2 ≤
      ((Real.log 2)⁻¹ * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2))) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hprod 2
  calc
    ∫ p, (StableMarriage.numStableMatchings p : ℝ) ^ 2 ∂(StableMarriage.uniformProfile n).toMeasure
        ≤ (K : ℝ) * (((n + 2) * Nat.log 2 (n + 2) : ℕ) : ℝ) ^ 2 := h1
    _ ≤ (K : ℝ) * ((Real.log 2)⁻¹ * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2))) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg K)
    _ = (K : ℝ) * (Real.log 2)⁻¹ ^ 2 * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2 := by
          ring
