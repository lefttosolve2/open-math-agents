import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R4_H2_R2

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R6.H2.R4.H2.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R4.H1.R6.H2.R4.H2.R2
-- Credit: @LK46DPA
-- H1 := ∀ (f : ℕ → ℝ) (ε C : ℝ), 0 < ε → (∀ j, 0 ≤ f j) →     (∀ᶠ j : ℕ in atTop, f j ≤ C / (j : ℝ) ^ (1 + 2 * ε)) →     Summable (fun j : ℕ => (j : ℝ) ^ ε * f j)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R4_H2_R2.H1 := by
  intro f ε C hε hf_nonneg hbound
  have hsum : Summable (fun j : ℕ => C * (1 / (j : ℝ) ^ (1 + ε))) :=
    ((Real.summable_one_div_nat_rpow (p := 1 + ε)).mpr (by linarith)).mul_left C
  refine hsum.of_norm_bounded_eventually_nat ?_
  have hj1 : ∀ᶠ j : ℕ in Filter.atTop, 1 ≤ j := Filter.eventually_ge_atTop 1
  filter_upwards [hbound, hj1] with j hj h1
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hnonneg : 0 ≤ (j : ℝ) ^ ε * f j := mul_nonneg (by positivity) (hf_nonneg j)
  rw [Real.norm_of_nonneg hnonneg]
  have hrpow : (j : ℝ) ^ (1 + 2 * ε) = (j : ℝ) ^ ε * (j : ℝ) ^ (1 + ε) := by
    rw [← Real.rpow_add hj_pos]; congr 1; ring
  calc (j : ℝ) ^ ε * f j
      ≤ (j : ℝ) ^ ε * (C / (j : ℝ) ^ (1 + 2 * ε)) := mul_le_mul_of_nonneg_left hj (by positivity)
    _ = C * (1 / (j : ℝ) ^ (1 + ε)) := by
        rw [hrpow]; field_simp [(Real.rpow_pos_of_pos hj_pos ε).ne',
          (Real.rpow_pos_of_pos hj_pos (1 + ε)).ne']

