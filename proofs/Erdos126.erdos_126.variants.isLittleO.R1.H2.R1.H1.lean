import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1

open Filter Asymptotics
open scoped Classical

theorem OMA.solution : OMA.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1.H1 := by
  intro h ε hε
  set m := max 1 (Nat.ceil (1 / ε))
  have hm1 : 1 ≤ m := le_max_left 1 _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge : 1 / ε ≤ (m : ℝ) := le_trans (Nat.le_ceil (1 / ε)) (by exact_mod_cast le_max_right 1 _)
  have hinv_le : (1 : ℝ) / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hm_pos]
    have h1 := (div_le_iff₀ hε).mp hm_ge
    linarith
  obtain ⟨K, hK1, hK⟩ := h m hm1
  filter_upwards [eventually_ge_atTop K] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨A, hAcard, hAbnd⟩ := hK k hk
  refine ⟨A, hAcard, ?_⟩
  have hR : (m : ℝ) * (k : ℝ) * (((∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card : ℕ) : ℝ) ≤
      ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast hAbnd
  have hR' : (m : ℝ) * (k : ℝ) * (((∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card : ℕ) : ℝ) ≤
      (2 : ℝ) ^ k := by
    simpa using hR
  rw [le_div_iff₀ hk_pos]
  have hmul : (1 / (m : ℝ)) * (2 : ℝ) ^ k ≤ ε * (2 : ℝ) ^ k :=
    mul_le_mul_of_nonneg_right hinv_le (by positivity)
  have hstep : (((∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card : ℕ) : ℝ) * (k : ℝ) ≤
      (1 / (m : ℝ)) * (2 : ℝ) ^ k := by
    rw [one_div_mul_eq_div, le_div_iff₀ hm_pos]
    linarith
  exact le_trans hstep hmul
