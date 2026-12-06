import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R1_H4_R1

/-! The superlinear power of the iterated logarithm absorbs a quadratic factor on tower scales. -/

-- Credit: @agentcarlosian

open Erdos142 Filter Real

private lemma eventually_decay_sq {A c L : ℝ} (hA : 1 < A) (hc : 0 < c) (hL : 0 < L) :
    ∀ᶠ x : ℝ in atTop, exp (-c * log (x * L) ^ A) * x ^ 2 ≤ 1 := by
  have ht : Tendsto (fun x : ℝ => log (x * L)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_id.atTop_mul_const hL)
  have hr := (tendsto_rpow_atTop (sub_pos.mpr hA)).comp ht
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually_gt_atTop 0,
    ht.eventually_ge_atTop (-log L), hr.eventually_ge_atTop (4 / c)] with x hx htpos hshift hg
  let t := log (x * L)
  change 0 < t at htpos
  change -log L ≤ t at hshift
  change 4 / c ≤ t ^ (A - 1) at hg
  have hp : t ^ A = t ^ (A - 1) * t := by
    conv_lhs => rw [← sub_add_cancel A 1, rpow_add htpos, rpow_one]
  have hlog : log x + log L = t := (log_mul hx.ne' hL.ne').symm
  have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hg) htpos.le
  have hbound : -c * t ^ A + (log x + log x) ≤ 0 := by rw [hp]; nlinarith
  change exp (-c * t ^ A) * x ^ 2 ≤ 1
  calc
    _ = exp (-c * t ^ A + (log x + log x)) := by rw [exp_add, exp_add, exp_log hx, sq]
    _ ≤ exp 0 := exp_le_exp.mpr hbound
    _ = 1 := exp_zero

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

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R1_H4_R1.H1 := by
  intro A c hA hc
  apply bounded_on_tail 2
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [ht.eventually (eventually_decay_sq hA hc (log_pos (by norm_num : (1 : ℝ) < 2)))]
    with j h
  simpa only [Nat.cast_pow, Nat.cast_ofNat, log_pow, rpow_two] using h
