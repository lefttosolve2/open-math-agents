import OMAReductions.R_Erdos367_erdos_367_parts_i_R1_H2_R1

-- Step H1 of reduction Erdos367.erdos_367.parts.i.R1.H2.R1 (reductions/Erdos367.erdos_367.parts.i.R1.H2.R1.lean)
-- Credit: @julianibarz

/-! Integer-power bounds give a vanishing correction to the real exponent. -/

open Asymptotics Filter Erdos367

theorem OMA.solution : OMA.R_Erdos367_erdos_367_parts_i_R1_H2_R1.H1 := by
  intro h k hk
  let P (n : ℕ) : ℝ := ((∏ m ∈ Finset.Ico n (n + k), B 2 m : ℕ) : ℝ)
  let e (n : ℕ) : ℝ := max 0 (Real.log (max 1 (P n)) / Real.log (n : ℝ) - 2)
  have hlog (n : ℕ) (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hpos (n : ℕ) : 0 < max 1 (P n) :=
    zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨e, isLittleO_iff.mpr ?_, ?_⟩
  · intro c hc
    obtain ⟨r, hr⟩ := exists_nat_gt (c⁻¹)
    have hr' : (0 : ℝ) < r := (inv_pos.mpr hc).trans hr
    have hr₁ : 1 ≤ r := Nat.succ_le_of_lt (by exact_mod_cast hr')
    have hc' : 1 ≤ (r : ℝ) * c :=
      (div_le_iff₀ hc).mp (by simpa only [one_div] using hr.le)
    obtain ⟨N, hN⟩ := h k hk r hr₁
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2 : ℕ)] with n hn hn₂
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hp : P n ^ r ≤ (n : ℝ) ^ (2 * r + 1) := by
      dsimp [P]
      exact_mod_cast hN n hn
    have hmax : (max 1 (P n)) ^ r ≤ (n : ℝ) ^ (2 * r + 1) := by
      rcases le_total (P n) 1 with hP | hP
      · rw [max_eq_left hP, one_pow]
        exact one_le_pow₀ hn₁
      · rwa [max_eq_right hP]
    have hl := Real.log_le_log (pow_pos (hpos n) _) hmax
    rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_mul] at hl
    have hratio : Real.log (max 1 (P n)) / Real.log (n : ℝ) ≤ 2 + c := by
      apply (div_le_iff₀ (hlog n hn₂)).2
      apply le_of_mul_le_mul_left _ hr'
      calc
        (r : ℝ) * Real.log (max 1 (P n)) ≤
            ((2 : ℝ) * r + 1) * Real.log (n : ℝ) := by simpa using hl
        _ ≤ (r : ℝ) * ((2 + c) * Real.log (n : ℝ)) := by
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (hlog n hn₂).le
          calc
            (2 : ℝ) * r + 1 ≤ 2 * r + (r : ℝ) * c := add_le_add le_rfl hc'
            _ = (r : ℝ) * (2 + c) := by ring
    change ‖e n‖ ≤ c * ‖(1 : ℝ)‖
    rw [norm_one, mul_one, Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le hc.le (by linarith)
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    change P n ≤ (n : ℝ) ^ (2 + e n)
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
    calc
      P n ≤ max 1 (P n) := le_max_right _ _
      _ = (n : ℝ) ^ (Real.log (max 1 (P n)) / Real.log (n : ℝ)) := by
        rw [Real.rpow_def_of_pos hn₀, mul_comm, div_mul_cancel₀ _ (hlog n hn).ne',
          Real.exp_log (hpos n)]
      _ ≤ (n : ℝ) ^ (2 + e n) := by
        apply Real.rpow_le_rpow_of_exponent_le hn₁
        have he : Real.log (max 1 (P n)) / Real.log (n : ℝ) - 2 ≤ e n :=
          le_max_right _ _
        linarith
