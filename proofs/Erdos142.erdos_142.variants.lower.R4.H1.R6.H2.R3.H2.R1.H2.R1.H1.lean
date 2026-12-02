import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R1_H2_R1

theorem L1 : ∀ (δ : ℝ), 0 < δ → Filter.Tendsto (fun p : ℕ => Real.log (p : ℝ) ^ δ) Filter.atTop Filter.atTop := by
  intro δ hδ
  exact open Filter in
    (tendsto_rpow_atTop hδ).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem L2 : Filter.Eventually (fun p : ℕ => 0 < Real.log (p : ℝ)) Filter.atTop := by
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with p hp
  exact Real.log_pos (by exact_mod_cast (show 1 < p by omega))

theorem L3 : ∀ (C δ t x : ℝ), 0 ≤ t → 0 < x → C ≤ x ^ δ → C * t / x ^ (1 + 2 * δ) ≤ t / x ^ (1 + δ) := by
  intro C δ t x ht hx hC
  have hA : 0 < x ^ (1 + δ) := Real.rpow_pos_of_pos hx _
  have hB : 0 < x ^ δ := Real.rpow_pos_of_pos hx _
  have hsplit : x ^ (1 + 2 * δ) = x ^ (1 + δ) * x ^ δ := by
    rw [← Real.rpow_add hx]
    congr 1 <;> ring
  rw [hsplit]
  apply (div_le_iff₀ (mul_pos hA hB)).2
  rw [← mul_assoc, div_mul_cancel₀ _ hA.ne', mul_comm C t]
  exact mul_le_mul_of_nonneg_left hC ht

theorem L4 : ∀ (C δ : ℝ), 0 < δ → Filter.Eventually (fun p : ℕ => C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * δ) ≤ (p : ℝ) / Real.log (p : ℝ) ^ (1 + δ)) Filter.atTop := by
  intro C δ hδ
  have hC := (L1 δ hδ).eventually_ge_atTop C
  filter_upwards [L2, hC] with p hlog hp
  exact L3 C δ (p : ℝ) (Real.log (p : ℝ)) (by positivity) hlog hp

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R1_H2_R1.H1 := by
  exact L4
