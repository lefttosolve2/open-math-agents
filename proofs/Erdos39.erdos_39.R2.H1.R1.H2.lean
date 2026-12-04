import OMAReductions.R_Erdos39_erdos_39_R2_H1_R1

-- Step Erdos39.erdos_39.R2.H1.R1.H2: hypothesis H2 of reduction Erdos39.erdos_39.R2.H1.R1

/-! RESEARCH ATTEMPT (local). Polynomial versus exponential: Mathlib tendsto_pow_const_div_const_pow_of_one_lt gives n^(2r)/2^n -> 0; shifted by 2, (j+2)^(2r)/2^(j+2) is eventually below 1/4, i.e. ((j+2)^2)^r < 2^j, then cast back to N. -/

theorem OMA.solution : OMA.R_Erdos39_erdos_39_R2_H1_R1.H2 := by
  intro r _
  have h := (tendsto_pow_const_div_const_pow_of_one_lt (2 * r)
    (by norm_num : (1:ℝ) < 2)).comp (Filter.tendsto_add_atTop_nat 2)
  have h2 := h.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 4 by norm_num))
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 h2
  refine ⟨J, fun j hj => ?_⟩
  have h3 := hJ j hj
  simp only [Function.comp_apply] at h3
  have hpos : (0:ℝ) < 2 ^ (j + 2) := by positivity
  rw [div_lt_iff₀ hpos] at h3
  have key : ((((j:ℝ) + 2) ^ 2) ^ r : ℝ) ≤ 2 ^ j := by
    rw [← pow_mul]
    push_cast at h3
    rw [pow_add] at h3
    have h4 : (0:ℝ) < 2 ^ j := by positivity
    nlinarith
  exact_mod_cast key
