import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R4_H3_R1

/-! The exponential decay absorbs the square of the logarithm for all sufficiently large integers. -/

-- Credit: @agentcarlosian

open Erdos142 Filter Real

private lemma bounded_on_tail {f : ℕ → ℝ} (m : ℕ) (hf : ∀ᶠ n in atTop, f n ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ n, m ≤ n → f n ≤ K := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hf
  let I := Finset.Icc m (max m N)
  have hm : m ∈ I := Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩
  let B := I.sup' ⟨m, hm⟩ f
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro n hn
  by_cases h : N ≤ n
  · exact (hN n h).trans (le_max_left _ _)
  · have hnI : n ∈ I := Finset.mem_Icc.mpr ⟨hn, (by omega : n ≤ N).trans (le_max_right _ _)⟩
    exact (Finset.le_sup' f hnI).trans (le_max_right _ _)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R4_H3_R1.H1 := by
  intro A c hA hc
  apply bounded_on_tail 3
  have ht : Tendsto (fun q : ℕ => log (log (q : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hr := (tendsto_rpow_atTop (sub_pos.mpr hA)).comp ht
  filter_upwards [hr.eventually_ge_atTop (2 / c), ht.eventually_gt_atTop 0,
    eventually_gt_atTop (1 : ℕ)] with q hg hpos hq
  let t := log (log (q : ℝ))
  change 0 < t at hpos
  change 2 / c ≤ t ^ (A - 1) at hg
  have hp : t ^ A = t ^ (A - 1) * t := by
    conv_lhs => rw [← sub_add_cancel A 1, rpow_add hpos, rpow_one]
  have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hg) hpos.le
  have hlog : exp t = log (q : ℝ) := exp_log (log_pos (by exact_mod_cast hq))
  change exp (-c * t ^ A) * log (q : ℝ) ^ (2 : ℝ) ≤ 1
  rw [← hlog, rpow_two, sq, ← exp_add, ← exp_add, ← exp_zero]
  apply exp_le_exp.mpr
  rw [hp]
  nlinarith
