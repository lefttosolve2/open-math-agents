import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3

/-! Cauchy condensation with the shifted inverse-square series as a majorant, following @ppleskov’s PR 37573. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3.H2 := by
  intro f hf hanti h
  apply (summable_condensed_iff_of_nonneg hf fun _ _ _ hmn => hanti hmn).mp
  have hs : Summable (fun n : ℕ => 1 / ((↑(n + 1) : ℝ) ^ 2)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine Summable.of_norm_bounded_eventually_nat hs <| h.mono fun m hm => ?_
  simpa [Real.norm_of_nonneg
    (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m) (hf (2 ^ m)))] using hm
