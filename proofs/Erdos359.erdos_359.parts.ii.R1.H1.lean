import OMAReductions.R_Erdos359_erdos_359_parts_ii_R1

-- Credit: @Oceanswave
/-! Reciprocal-exponent squeezing and `rpow`-limit bridge
(`Erdos359.erdos_359.parts.ii.R1.H1`). -/

open Filter

theorem OMA.solution : OMA.R_Erdos359_erdos_359_parts_ii_R1.H1 := by
  intro h2 A hA c hc
  set r : ℕ := max 1 ⌈2 / c⌉₊
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_inv : 1 / (r : ℝ) ≤ c / 2 := by
    have h1 : 2 / c ≤ (⌈2 / c⌉₊ : ℝ) := Nat.le_ceil _
    have h2' : (⌈2 / c⌉₊ : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_max_right 1 _
    have h3 : 2 / c ≤ (r : ℝ) := h1.trans h2'
    rw [div_le_iff₀ hc] at h3
    rw [div_le_iff₀ hr_pos]
    linarith
  obtain ⟨K, hK⟩ := h2 A hA r hr1
  have hhi : Tendsto (fun k : ℕ => (k : ℝ) ^ (-(c / 2))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < c / 2)).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ hhi
  · filter_upwards with k
    exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · filter_upwards [eventually_ge_atTop (max K 1)] with k hk
    have hkK : K ≤ k := (le_max_left _ _).trans hk
    have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hpow_r : ((A k : ℝ) ^ r) ≤ ((k : ℝ) ^ (r + 1)) := by exact_mod_cast hK k hkK
    have hAk_le : (A k : ℝ) ≤ (k : ℝ) ^ (1 + 1 / (r : ℝ)) := by
      have h1 := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) r) hpow_r
        (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ))
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        mul_one_div_cancel hr_pos.ne', Real.rpow_one] at h1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)] at h1
      have hexp : ((r + 1 : ℕ) : ℝ) * (1 / (r : ℝ)) = 1 + 1 / (r : ℝ) := by
        push_cast
        field_simp
      rwa [hexp] at h1
    have hdiv_le : (A k : ℝ) / (k : ℝ) ^ (1 + c) ≤ (k : ℝ) ^ (1 / (r : ℝ) - c) := by
      calc (A k : ℝ) / (k : ℝ) ^ (1 + c)
          ≤ (k : ℝ) ^ (1 + 1 / (r : ℝ)) / (k : ℝ) ^ (1 + c) :=
              div_le_div_of_nonneg_right hAk_le (Real.rpow_nonneg hk_pos.le _)
        _ = (k : ℝ) ^ ((1 + 1 / (r : ℝ)) - (1 + c)) := (Real.rpow_sub hk_pos _ _).symm
        _ = (k : ℝ) ^ (1 / (r : ℝ) - c) := by ring_nf
    exact hdiv_le.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) (by linarith))
