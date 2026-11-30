import OMAStatements.S_mo_107748
-- SPDX-License-Identifier: Apache-2.0
-- my-other-github-account (Hermes); proposed Lean statement by unbowedgod.
-- Kwong, MathOverflow 107748; closure argument suggested by Pietro Majer.
open OMA.S_mo_107748 Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_107748.main := by
  intro n form Ω _ _ _ _ star q hq _ U hU hqU ρ hρ hzero hsign D hd ν _ hnormal
  obtain ⟨a, ha, hD⟩ := hnormal
  have curve : HasDerivAt (fun t : ℝ => t • q) q 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const q
  have df : HasDerivAt (fun t : ℝ => ρ (t • q)) (D q) 1 :=
    (show HasFDerivAt ρ D ((1 : ℝ) • q) by simpa using hd).comp_hasDerivAt 1 curve
  have nearU : ∀ᶠ t : ℝ in 𝓝 1, t • q ∈ U := curve.continuousAt (by simpa using hU.mem_nhds hqU)
  have dq : 0 ≤ D q := by
    apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp df).1
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds nearU,
      eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t ht hu ht0
    have hcl : t • q ∈ closure Ω := by
      apply (show Continuous (fun z : Coord n => t • z) by fun_prop).continuousAt.continuousWithinAt.mem_closure hq.1
      exact fun z hz => star z hz t ⟨ht0.le, le_of_lt ht⟩
    have hle : ρ (t • q) ≤ 0 := by
      apply ContinuousWithinAt.closure_le (s := U ∩ Ω) _ ((hρ.continuousOn _ hu).mono inter_subset_left) continuousWithinAt_const
      · exact fun z hz => ((hsign z hz.1).mp hz.2).le
      · exact hU.inter_closure ⟨hu, hcl⟩
    simp only [slope_def_field, one_smul, hzero, sub_zero]
    exact div_nonneg_of_nonpos hle (sub_nonpos.mpr (le_of_lt ht))
  have hr : 0 ≤ D (radial q) := by simpa [radial] using mul_nonneg (inv_nonneg.mpr (norm_nonneg q)) dq
  rw [hD] at hr
  have hs := nonneg_of_mul_nonneg_right hr ha
  simpa only [metricAt, real_inner_comm ν (radial q), mul_comm] using hs
