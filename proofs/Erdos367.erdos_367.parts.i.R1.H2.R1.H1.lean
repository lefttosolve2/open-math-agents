import OMAReductions.R_Erdos367_erdos_367_parts_i_R1_H2_R1

open Asymptotics Filter Erdos367

theorem OMA.solution : OMA.R_Erdos367_erdos_367_parts_i_R1_H2_R1.H1 := by
  intro h k hk
  let P : ℕ → ℕ := fun n => ∏ m ∈ Finset.Ico n (n + k), B 2 m
  let e : ℕ → ℝ := fun n => max 0 (Real.log (P n : ℝ) / Real.log (n : ℝ) - 2)
  refine ⟨e, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨r, hr⟩ := exists_nat_gt (1 / c)
    set r1 := max r 1
    have hr1 : 1 ≤ r1 := le_max_right r 1
    have hr1_pos : (0 : ℝ) < (r1 : ℝ) := by exact_mod_cast (by omega : 0 < r1)
    have hinv_le : (1 : ℝ) / (r1 : ℝ) ≤ c := by
      have hgt : 1 / c < (r1 : ℝ) := lt_of_lt_of_le hr (by exact_mod_cast le_max_left r 1)
      rw [div_le_iff₀ hr1_pos]
      have h1 := (div_lt_iff₀ hc).mp hgt
      linarith
    obtain ⟨N, hN⟩ := h k hk r1 hr1
    filter_upwards [eventually_ge_atTop (max N 2)] with n hn
    have hnN : N ≤ n := le_trans (le_max_left N 2) hn
    have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hn
    have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have he_nonneg : 0 ≤ e n := le_max_left 0 _
    have he_le : e n ≤ 1 / (r1 : ℝ) := by
      refine max_le (by positivity) ?_
      by_cases hP0 : P n = 0
      · simp only [hP0, Nat.cast_zero, Real.log_zero, zero_div]
        linarith [show (0 : ℝ) ≤ 1 / (r1 : ℝ) by positivity]
      · have hP_pos : (0 : ℝ) < (P n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hP0
        have hpowR : ((P n : ℝ)) ^ r1 ≤ (n : ℝ) ^ (2 * r1 + 1) := by
          exact_mod_cast hN n hnN
        have hlog := Real.log_le_log (pow_pos hP_pos r1) hpowR
        rw [Real.log_pow, Real.log_pow] at hlog
        have hlog' : (r1 : ℝ) * Real.log (P n : ℝ) ≤ (2 * (r1 : ℝ) + 1) * Real.log (n : ℝ) := by
          push_cast at hlog
          linarith
        have hdiv : Real.log (P n : ℝ) / Real.log (n : ℝ) ≤ 2 + 1 / (r1 : ℝ) := by
          rw [div_le_iff₀ hlogn_pos]
          have hrew : (2 + 1 / (r1 : ℝ)) * Real.log (n : ℝ) * (r1 : ℝ) = (2 * (r1 : ℝ) + 1) * Real.log (n : ℝ) := by
            field_simp [hr1_pos.ne']
          nlinarith
        linarith
    rw [Real.norm_of_nonneg he_nonneg]
    simp only [Pi.one_apply, norm_one, mul_one]
    exact le_trans he_le hinv_le
  · filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    by_cases hP0 : P n = 0
    · change (P n : ℝ) ≤ (n : ℝ) ^ (2 + e n)
      rw [hP0, Nat.cast_zero]
      exact Real.rpow_nonneg hn_pos.le _
    · have hP_pos : (0 : ℝ) < (P n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hP0
      have hge : Real.log (P n : ℝ) / Real.log (n : ℝ) - 2 ≤ e n := le_max_right 0 _
      have hlog_le : Real.log (P n : ℝ) ≤ Real.log (n : ℝ) * (2 + e n) := by
        have h1 : Real.log (P n : ℝ) / Real.log (n : ℝ) ≤ 2 + e n := by linarith
        have h2 := (div_le_iff₀ hlogn_pos).mp h1
        linarith
      change (P n : ℝ) ≤ (n : ℝ) ^ (2 + e n)
      rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_log hP_pos]
      exact Real.exp_le_exp.mpr hlog_le
