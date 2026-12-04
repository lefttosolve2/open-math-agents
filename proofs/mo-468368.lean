import OMAStatements.S_mo_468368
import Mathlib

open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_468368.main := by
  intro H _ _ _ A
  have h1 : ‖(1 : H →L[ℂ] H)‖₊ ≤ 1 := by
    have := ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H)
    exact_mod_cast this
  have hbound : ∀ n : ℕ, spectralRadius ℂ A ≤
      ((‖A ^ (n + 1)‖₊ : ℝ≥0∞) ^ (1 / ((n : ℝ) + 1))) := by
    intro n
    refine (spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ A n).trans ?_
    calc _ ≤ (‖A ^ (n + 1)‖₊ : ℝ≥0∞) ^ (1 / ((n : ℝ) + 1)) * 1 := by
          gcongr
          exact ENNReal.rpow_le_one (by exact_mod_cast h1) (by positivity)
      _ = _ := mul_one _
  have hfin : spectralRadius ℂ A ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (hbound 0)
    simp
  constructor
  · intro hgap
    have hpos : 0 < ‖A‖ := by
      have := ENNReal.toReal_nonneg (a := spectralRadius ℂ A)
      linarith
    have hlt : spectralRadius ℂ A < ENNReal.ofReal ‖A‖ := by
      rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff hpos]
      linarith
    have ht := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds hlt))
    refine ⟨N + 1, Nat.succ_pos _, ?_⟩
    have h2 := hN (N + 1) (Nat.le_succ N)
    rw [ENNReal.ofReal_lt_ofReal_iff hpos] at h2
    have h3 : (‖A ^ (N + 1)‖ ^ (1 / ((N + 1 : ℕ) : ℝ))) ^ (N + 1) = ‖A ^ (N + 1)‖ := by
      rw [one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) (Nat.succ_ne_zero N)]
    rw [← h3]
    exact pow_lt_pow_left₀ h2 (by positivity) (Nat.succ_ne_zero N)
  · rintro ⟨n, hn, hlt⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hb := hbound m
    rw [← ENNReal.coe_rpow_of_nonneg _ (by positivity : (0:ℝ) ≤ 1 / ((m : ℝ) + 1))] at hb
    have hr : (spectralRadius ℂ A).toReal ≤ ‖A ^ (m + 1)‖ ^ (1 / ((m : ℝ) + 1)) := by
      have := ENNReal.toReal_mono ENNReal.coe_ne_top hb
      simpa using this
    have hA : 0 ≤ ‖A‖ := norm_nonneg _
    have h4 : ‖A ^ (m + 1)‖ ^ (1 / ((m : ℝ) + 1)) < ‖A‖ := by
      have := Real.rpow_lt_rpow (norm_nonneg _) hlt (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))
      rwa [← Real.rpow_natCast, ← Real.rpow_mul hA,
        show ((m + 1 : ℕ) : ℝ) * (1 / ((m : ℝ) + 1)) = 1 by push_cast; field_simp,
        Real.rpow_one] at this
    linarith
