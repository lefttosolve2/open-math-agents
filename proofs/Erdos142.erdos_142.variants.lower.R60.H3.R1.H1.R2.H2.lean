import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R60.H3.R1.H1.R2.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R60.H3.R1.H1.R2
-- Credit: @jaredwilder
-- H2 := ∀ C : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀, (3 * m + C) ^ C ≤ 2 ^ m

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R2.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R2.H2
  intro C
  have h := (tendsto_pow_const_div_const_pow_of_one_lt C (by norm_num : (1 : ℝ) < 2)).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 4 ^ C))
  rw [Filter.eventually_atTop] at h
  obtain ⟨m₁, hm₁⟩ := h
  refine ⟨max m₁ C, fun m hm => ?_⟩
  have h1 := hm₁ m (le_of_max_le_left hm)
  have hmC : (C : ℝ) ≤ m := by exact_mod_cast le_of_max_le_right hm
  have key : ((3 * m + C : ℕ) : ℝ) ^ C ≤ (4 * (m : ℝ)) ^ C := by
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith
  have h2 : (4 * (m : ℝ)) ^ C < 2 ^ m := by
    rw [mul_pow]
    rw [div_lt_iff₀ (by positivity)] at h1
    calc (4 : ℝ) ^ C * (m : ℝ) ^ C < 4 ^ C * (1 / 4 ^ C * 2 ^ m) := by gcongr
      _ = 2 ^ m := by field_simp
  have h3 : (((3 * m + C) ^ C : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
    push_cast
    push_cast at key
    linarith
  exact_mod_cast h3
