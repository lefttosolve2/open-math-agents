import OMAReductions.R_Erdos359_erdos_359_parts_ii_R1

-- Step Erdos359.erdos_359.parts.ii.R1.H1
-- Credit: @xor2k

open Filter

theorem OMA.solution : OMA.R_Erdos359_erdos_359_parts_ii_R1.H1 := by
  intro h A hA c hc
  obtain ⟨r, hr_lt⟩ := exists_nat_gt (2 / c)
  have hr_pos : 1 ≤ r := by
    have hpos : (0 : ℝ) < (r : ℝ) := lt_trans (by positivity) hr_lt
    exact Nat.succ_le_of_lt (by exact_mod_cast hpos : 0 < r)
  have hr_real : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hinv_le : 1 / (r : ℝ) ≤ c / 2 := by
    have h1 : 2 < c * (r : ℝ) := by
      have := (div_lt_iff₀ hc).mp hr_lt
      linarith
    rw [div_le_div_iff₀ hr_real (by norm_num : (0 : ℝ) < 2)]
    linarith
  obtain ⟨K, hK⟩ := h A hA r hr_pos
  have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0) := tendsto_const_nhds
  have htop : Tendsto (fun k : ℕ => (k : ℝ) ^ (-(c / 2))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < c / 2)).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero htop ?_ ?_
  · filter_upwards with k
    positivity
  · filter_upwards [eventually_ge_atTop (max K 1)] with k hk
    have hkK : K ≤ k := le_trans (le_max_left K 1) hk
    have hk1 : 1 ≤ k := le_trans (le_max_right K 1) hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hpow : ((A k : ℝ)) ^ r ≤ ((k : ℝ)) ^ (r + 1) := by
      exact_mod_cast hK k hkK
    have hAk_le : (A k : ℝ) ≤ (k : ℝ) ^ (1 + 1 / (r : ℝ)) := by
      have h1 := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ))
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel (ne_of_gt hr_real), Real.rpow_one] at h1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
      have hexp : ((r + 1 : ℕ) : ℝ) * (1 / (r : ℝ)) = 1 + 1 / (r : ℝ) := by
        push_cast
        field_simp
      rw [hexp] at h1
      exact h1
    have hAk_le2 : (A k : ℝ) ≤ (k : ℝ) ^ (1 + c / 2) :=
      hAk_le.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) (by linarith))
    have hdiv : (A k : ℝ) / (k : ℝ) ^ (1 + c) ≤ (k : ℝ) ^ (1 + c / 2) / (k : ℝ) ^ (1 + c) :=
      div_le_div_of_nonneg_right hAk_le2 (by positivity)
    have hrpow_div : (k : ℝ) ^ (1 + c / 2) / (k : ℝ) ^ (1 + c) = (k : ℝ) ^ (-(c / 2)) := by
      rw [← Real.rpow_sub hk_pos]
      congr 1
      ring
    exact hrpow_div ▸ hdiv
