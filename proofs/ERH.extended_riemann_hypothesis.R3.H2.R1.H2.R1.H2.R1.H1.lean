import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H2_R1_H2_R1

-- Proof of ERH.extended_riemann_hypothesis.R3.H2.R1.H2.R1.H2.R1.H1
-- Credit: @LocalSymmetry

theorem OMA.solution :
    OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro h K _ _
  dsimp only
  intro r hr0 hr1
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - r))
  have hk1 : 1 < (k : ℝ) * (1 - r) := (div_lt_iff₀ h1r).mp hk
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hmul : r * ((k : ℝ) + 2) ≤ (k : ℝ) + 1 := by
    rw [mul_sub, mul_one] at hk1
    have hexp : r * ((k : ℝ) + 2) = (k : ℝ) * r + 2 * r := by ring
    linarith
  have hr_le : r ≤ ((k : ℝ) + 1) / ((k : ℝ) + 2) := (le_div_iff₀ hk2_pos).mpr hmul
  obtain ⟨C, hC⟩ := h K k
  let T : ℂ → ℂ := fun w => (2 + w / 16) / (1 - w)
  let G : ℂ → ℂ := fun w => (((T w) - 1) * NumberField.dedekindZeta K (T w))⁻¹
  refine ⟨max (C : ℝ) ‖iteratedDeriv 0 G 0‖, fun n => ?_⟩
  cases n with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
    exact le_max_right _ _
  | succ m =>
    have hbound : ‖iteratedDeriv (m + 1) G 0‖ * ((k : ℝ) + 1) ^ (m + 1) ≤
        (C : ℝ) * (((m + 1).factorial : ℕ) : ℝ) * ((k : ℝ) + 2) ^ (m + 1) :=
      hC (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
    have hfac_pos : (0 : ℝ) < (((m + 1).factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (m + 1)
    have hden_pos : (0 : ℝ) < (((m + 1).factorial : ℕ) : ℝ) * ((k : ℝ) + 2) ^ (m + 1) :=
      mul_pos hfac_pos (pow_pos hk2_pos (m + 1))
    have hr_pow : r ^ (m + 1) ≤ ((k : ℝ) + 1) ^ (m + 1) / ((k : ℝ) + 2) ^ (m + 1) := by
      rw [← div_pow]
      exact pow_le_pow_left₀ hr0.le hr_le (m + 1)
    have hstep : ‖iteratedDeriv (m + 1) G 0 / (((m + 1).factorial : ℕ) : ℂ)‖ * r ^ (m + 1) ≤
        (C : ℝ) := by
      rw [norm_div, Complex.norm_natCast]
      calc
        ‖iteratedDeriv (m + 1) G 0‖ / (((m + 1).factorial : ℕ) : ℝ) * r ^ (m + 1)
            ≤ ‖iteratedDeriv (m + 1) G 0‖ / (((m + 1).factorial : ℕ) : ℝ) *
                (((k : ℝ) + 1) ^ (m + 1) / ((k : ℝ) + 2) ^ (m + 1)) :=
              mul_le_mul_of_nonneg_left hr_pow (div_nonneg (norm_nonneg _) hfac_pos.le)
        _ = (‖iteratedDeriv (m + 1) G 0‖ * ((k : ℝ) + 1) ^ (m + 1)) /
              ((((m + 1).factorial : ℕ) : ℝ) * ((k : ℝ) + 2) ^ (m + 1)) :=
              div_mul_div_comm _ _ _ _
        _ ≤ (C : ℝ) := by
              rw [div_le_iff₀ hden_pos, ← mul_assoc]
              exact hbound
    exact hstep.trans (le_max_left _ _)
