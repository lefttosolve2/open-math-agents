import OMAReductions.R_Green23_green_23_R1_H2_R1

/-!
# Step H3 for Green's Open Problem 23 (Archimedean sector positivity)

Proves hypothesis `H3` of reduction `Green23.green_23.R1.H2.R1`: for any finite measure `μ` on
`ℕ → ℂ` supported a.e. on Archimedean characters `r ↦ r ^ (i t)` with a positive atom at the
trivial character `1`, there exist `δ ∈ (0, 1/2)` and `ρ > 0` such that the real part of the
shifted sector-weighted Type-I Pythagorean average is uniformly at least `ρ` for all `Q ≥ 1`
and all sufficiently large `N`.
-/

-- Step Green23.green_23.R1.H2.R1.H3: hypothesis H3 of reduction Green23.green_23.R1.H2.R1
-- Credit: @rongou

namespace Green23H3Proof

open MeasureTheory Filter
open scoped BigOperators Topology

private noncomputable def wTrap (δ : ℝ) (m n : ℕ) : ℝ :=
  if 0 < n ∧ n < m then
    max 0 (min 1 (2 - 2 * |Real.log (((m ^ 2 - n ^ 2 : ℕ) : ℝ) / ((2 * m * n : ℕ) : ℝ))| / δ))
  else 0

private lemma wTrap_bounds (δ : ℝ) (m n : ℕ) : 0 ≤ wTrap δ m n ∧ wTrap δ m n ≤ 1 := by
  unfold wTrap
  split_ifs
  · exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · exact ⟨le_rfl, by norm_num⟩

private lemma wTrap_eq_one {δ : ℝ} (hδ : 0 < δ) {m n : ℕ} (hn : 0 < n) (hnm : n < m)
    (hlog : |Real.log (((m ^ 2 - n ^ 2 : ℕ) : ℝ) / ((2 * m * n : ℕ) : ℝ))| ≤ δ / 2) :
    wTrap δ m n = 1 := by
  unfold wTrap
  rw [if_pos ⟨hn, hnm⟩]
  have h1 : 1 ≤ 2 - 2 * |Real.log (((m ^ 2 - n ^ 2 : ℕ) : ℝ) / ((2 * m * n : ℕ) : ℝ))| / δ := by
    have hdiv : 2 * |Real.log (((m ^ 2 - n ^ 2 : ℕ) : ℝ) / ((2 * m * n : ℕ) : ℝ))| / δ ≤ 1 := by
      rw [div_le_one hδ]
      linarith
    linarith
  rw [min_eq_left h1, max_eq_right (by norm_num)]

private lemma log_abs_lt_of_wTrap_pos {δ : ℝ} (hδ : 0 < δ) {m n : ℕ} (hw : 0 < wTrap δ m n) :
    0 < n ∧ n < m ∧ |Real.log (((m ^ 2 - n ^ 2 : ℕ) : ℝ) / ((2 * m * n : ℕ) : ℝ))| < δ := by
  unfold wTrap at hw
  split_ifs at hw with h
  · refine ⟨h.1, h.2, ?_⟩
    have hmin : 0 < min 1
        (2 - 2 * |Real.log (((m ^ 2 - n ^ 2 : ℕ) : ℝ) / ((2 * m * n : ℕ) : ℝ))| / δ) := by
      by_contra hle
      push Not at hle
      rw [max_eq_left hle] at hw
      exact lt_irrefl _ hw
    have h2 : 0 < 2 - 2 * |Real.log (((m ^ 2 - n ^ 2 : ℕ) : ℝ) / ((2 * m * n : ℕ) : ℝ))| / δ :=
      lt_of_lt_of_le hmin (min_le_right _ _)
    rw [mul_div_assoc] at h2
    have hdiv : |Real.log (((m ^ 2 - n ^ 2 : ℕ) : ℝ) / ((2 * m * n : ℕ) : ℝ))| / δ < 1 := by
      linarith
    exact (div_lt_one hδ).mp hdiv
  · exact absurd hw (lt_irrefl _)

private noncomputable def archSet (M : ℕ) : Set (ℕ → ℂ) :=
  {f : ℕ → ℂ | ∃ t : ℝ, |t| ≤ (M : ℝ) ∧ ∀ r : ℕ, 0 < r → f r = (r : ℂ) ^ (Complex.I * (t : ℂ))}

private lemma archSet_mono : Monotone archSet := by
  intro M₁ M₂ hM f ⟨t, ht, hf⟩
  exact ⟨t, ht.trans (by exact_mod_cast hM), hf⟩

private lemma one_mem_archSet (M : ℕ) : (fun _ : ℕ => (1 : ℂ)) ∈ archSet M := by
  refine ⟨0, by simp, fun r _ => ?_⟩
  simp

private lemma measurableSet_archSet (M : ℕ) : MeasurableSet (archSet M) := by
  have heq : archSet M =
      ⋂ R : ℕ, ⋂ j : ℕ, ⋃ q : {q : ℚ // |(q : ℝ)| ≤ (M : ℝ)},
        ⋂ r ∈ Finset.Icc 1 R,
          {f : ℕ → ℂ | ‖f r - (r : ℂ) ^ (Complex.I * ((q.1 : ℝ) : ℂ))‖ ≤
            1 / ((j : ℝ) + 1)} := by
    ext f
    simp only [archSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨t, htM, hf⟩ R j
      have hcont : Continuous (fun s : ℝ =>
          ∑ r ∈ Finset.Icc 1 R, ‖(r : ℂ) ^ (Complex.I * (t : ℂ)) -
            (r : ℂ) ^ (Complex.I * (s : ℂ))‖) := by
        refine continuous_finsetSum _ (fun r hr => ?_)
        have hr_ne : (r : ℂ) ≠ 0 := by
          have hr_pos : 0 < r := (Finset.mem_Icc.mp hr).1
          exact_mod_cast hr_pos.ne'
        refine Continuous.norm (continuous_const.sub ?_)
        exact Continuous.const_cpow (continuous_const.mul Complex.continuous_ofReal) (Or.inl hr_ne)
      have h0 : (∑ r ∈ Finset.Icc 1 R, ‖(r : ℂ) ^ (Complex.I * (t : ℂ)) -
          (r : ℂ) ^ (Complex.I * (t : ℂ))‖) = 0 := by simp
      have hnhds := Metric.continuousAt_iff.mp (hcont.continuousAt (x := t))
        (1 / ((j : ℝ) + 1)) (by positivity)
      rw [h0] at hnhds
      obtain ⟨ε, hε_pos, hε⟩ := hnhds
      have hq_exists : ∃ q : ℚ, |(q : ℝ)| ≤ (M : ℝ) ∧ |(q : ℝ) - t| < ε := by
        rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
        · have ht_ge : -(M : ℝ) ≤ t := by
            have := neg_abs_le t
            linarith
          obtain ⟨q, hq_lo, hq_hi⟩ :=
            exists_rat_btwn (lt_min (lt_add_of_pos_right t hε_pos) ht_neg)
          have hq_lt_add : (q : ℝ) < t + ε := lt_of_lt_of_le hq_hi (min_le_left _ _)
          have hq_neg : (q : ℝ) < 0 := lt_of_lt_of_le hq_hi (min_le_right _ _)
          exact ⟨q, abs_le.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
        · exact ⟨0, by simp, by simpa using hε_pos⟩
        · have ht_le : t ≤ (M : ℝ) := (le_abs_self t).trans htM
          obtain ⟨q, hq_lo, hq_hi⟩ :=
            exists_rat_btwn (max_lt (sub_lt_self t hε_pos) (by positivity : (0 : ℝ) < t))
          have hq_gt_sub : t - ε < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq_lo
          have hq_pos : 0 < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq_lo
          exact ⟨q, abs_le.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      obtain ⟨q, hqM, hqt⟩ := hq_exists
      refine ⟨q, hqM, fun r hr => ?_⟩
      have hr_pos : 0 < r := (Finset.mem_Icc.mp hr).1
      rw [hf r hr_pos]
      have hd := hε hqt
      rw [Real.dist_0_eq_abs, abs_of_nonneg
        (Finset.sum_nonneg (fun _ _ => norm_nonneg _))] at hd
      have hterm :
          ‖(r : ℂ) ^ (Complex.I * (t : ℂ)) - (r : ℂ) ^ (Complex.I * ((q : ℝ) : ℂ))‖ ≤
            ∑ x ∈ Finset.Icc 1 R,
              ‖(x : ℂ) ^ (Complex.I * (t : ℂ)) - (x : ℂ) ^ (Complex.I * ((q : ℝ) : ℂ))‖ :=
        Finset.single_le_sum
          (f := fun x : ℕ =>
            ‖(x : ℂ) ^ (Complex.I * (t : ℂ)) - (x : ℂ) ^ (Complex.I * ((q : ℝ) : ℂ))‖)
          (fun _ _ => norm_nonneg _) hr
      exact hterm.trans hd.le
    · intro happrox
      choose q_seq hq_bound hq_close using fun n : ℕ => happrox n n
      have hmem_Icc : ∀ n : ℕ, ((q_seq n : ℚ) : ℝ) ∈ Set.Icc (-(M : ℝ)) (M : ℝ) :=
        fun n => abs_le.mp (hq_bound n)
      obtain ⟨t, ht_mem, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.isSeqCompact hmem_Icc
      refine ⟨t, abs_le.mpr ht_mem, fun r hr_pos => ?_⟩
      have hlim_pow : Tendsto (fun k : ℕ =>
          (r : ℂ) ^ (Complex.I * (((q_seq (φ k) : ℚ) : ℝ) : ℂ)))
          atTop (nhds ((r : ℂ) ^ (Complex.I * (t : ℂ)))) := by
        have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
        have hc : Continuous (fun s : ℝ => (r : ℂ) ^ (Complex.I * (s : ℂ))) :=
          Continuous.const_cpow (continuous_const.mul Complex.continuous_ofReal) (Or.inl hr_ne)
        exact hc.continuousAt.tendsto.comp hφ_lim
      have hlim_diff : Tendsto (fun k : ℕ =>
          ‖f r - (r : ℂ) ^ (Complex.I * (((q_seq (φ k) : ℚ) : ℝ) : ℂ))‖) atTop (nhds 0) := by
        refine squeeze_zero_norm' ?_ tendsto_one_div_add_atTop_nhds_zero_nat
        filter_upwards [eventually_ge_atTop r] with k hk
        have hφk : r ≤ φ k := le_trans hk (hφ_mono.id_le k)
        have h1 := hq_close (φ k) r (Finset.mem_Icc.mpr ⟨hr_pos, hφk⟩)
        have h2 : 1 / (((φ k : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
          have hk_le : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ_mono.id_le k
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact le_trans h1 h2
      have hconst : Tendsto (fun k : ℕ =>
          (f r - (r : ℂ) ^ (Complex.I * (((q_seq (φ k) : ℚ) : ℝ) : ℂ))) +
            (r : ℂ) ^ (Complex.I * (((q_seq (φ k) : ℚ) : ℝ) : ℂ)))
          atTop (nhds (0 + (r : ℂ) ^ (Complex.I * (t : ℂ)))) :=
        (tendsto_zero_iff_norm_tendsto_zero.mpr hlim_diff).add hlim_pow
      simp only [sub_add_cancel, zero_add] at hconst
      exact tendsto_nhds_unique tendsto_const_nhds hconst
  rw [heq]
  refine MeasurableSet.iInter (fun R => MeasurableSet.iInter (fun j =>
    MeasurableSet.iUnion (fun q =>
      Finset.measurableSet_biInter (Finset.Icc 1 R) (fun r _ => ?_))))
  exact ((measurable_pi_apply r).sub measurable_const).norm measurableSet_Iic

private lemma exists_truncation (μ : Measure (ℕ → ℂ)) [IsFiniteMeasure μ]
    (hpos : 0 < μ {fun _ => (1 : ℂ)})
    (hae : ∀ᵐ f ∂μ, ∃ t : ℝ, ∀ r : ℕ, 0 < r → f r = (r : ℂ) ^ (Complex.I * (t : ℂ))) :
    ∃ M : ℕ, 1 ≤ M ∧ (μ (archSet M)ᶜ).toReal < (μ {fun _ => (1 : ℂ)}).toReal / 4 := by
  have hinter_zero : μ (⋂ M : ℕ, (archSet M)ᶜ) = 0 := by
    have hsub : (⋂ M : ℕ, (archSet M)ᶜ) ⊆
        {f : ℕ → ℂ | ∃ t : ℝ, ∀ r : ℕ, 0 < r → f r = (r : ℂ) ^ (Complex.I * (t : ℂ))}ᶜ := by
      intro f hf ⟨t, ht⟩
      obtain ⟨M, hM⟩ := exists_nat_ge |t|
      exact (Set.mem_iInter.mp hf M) ⟨t, hM, ht⟩
    exact measure_mono_null hsub (ae_iff.mp hae)
  have htend : Tendsto (fun M : ℕ => μ (archSet M)ᶜ) atTop (nhds 0) := by
    rw [← hinter_zero]
    exact tendsto_measure_iInter_atTop
      (fun M => (measurableSet_archSet M).compl.nullMeasurableSet)
      (fun _ _ h => Set.compl_subset_compl.mpr (archSet_mono h))
      ⟨0, measure_ne_top μ _⟩
  have htend_real : Tendsto (fun M : ℕ => (μ (archSet M)ᶜ).toReal) atTop (nhds 0) := by
    have h1 : Tendsto (ENNReal.toReal ∘ fun M : ℕ => μ (archSet M)ᶜ) atTop (nhds (0 : ENNReal).toReal) :=
      (ENNReal.continuousAt_toReal (by simp : (0 : ENNReal) ≠ ⊤)).tendsto.comp htend
    simpa only [Function.comp_def, ENNReal.toReal_zero] using h1
  have hc0_pos : 0 < (μ {fun _ => (1 : ℂ)}).toReal :=
    ENNReal.toReal_pos hpos.ne' (measure_ne_top μ _)
  have hev : ∀ᶠ M : ℕ in atTop, (μ (archSet M)ᶜ).toReal < (μ {fun _ => (1 : ℂ)}).toReal / 4 :=
    htend_real.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨M, hM1, hM2⟩ := (eventually_ge_atTop 1).and hev |>.exists
  exact ⟨M, hM1, hM2⟩

private lemma arch_cpow_eq_exp {r : ℕ} (hr : 0 < r) (t : ℝ) :
    (r : ℂ) ^ (Complex.I * (t : ℂ)) = Complex.exp (((t * Real.log (r : ℝ) : ℝ) : ℂ) * Complex.I) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [Complex.cpow_def_of_ne_zero hr_ne]
  have hlog : Complex.log (r : ℂ) = ((Real.log (r : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log hr_pos.le]
    simp
  rw [hlog]
  congr 1
  push_cast
  ring

private lemma arch_norm_eq_one {r : ℕ} (hr : 0 < r) (t : ℝ) :
    ‖(r : ℂ) ^ (Complex.I * (t : ℂ))‖ = 1 := by
  rw [arch_cpow_eq_exp hr t, Complex.norm_exp_ofReal_mul_I]

private lemma arch_mul_star_re {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    ((a : ℂ) ^ (Complex.I * (t : ℂ)) * star ((b : ℂ) ^ (Complex.I * (t : ℂ)))).re =
      Real.cos (t * Real.log ((a : ℝ) / (b : ℝ))) := by
  rw [arch_cpow_eq_exp ha t, arch_cpow_eq_exp hb t]
  have hstar : star (Complex.exp (((t * Real.log (b : ℝ) : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-(((t * Real.log (b : ℝ) : ℝ) : ℂ) * Complex.I)) := by
    change (starRingEnd ℂ) (Complex.exp _) = _
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
  rw [hstar, ← Complex.exp_add]
  have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hexp : (((t * Real.log (a : ℝ) : ℝ) : ℂ) * Complex.I +
      -(((t * Real.log (b : ℝ) : ℝ) : ℂ) * Complex.I)) =
      (((t * Real.log ((a : ℝ) / (b : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    rw [Real.log_div ha_ne hb_ne]
    push_cast
    ring
  rw [hexp, Complex.exp_ofReal_mul_I_re]

private lemma cos_ge_half_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    (1 : ℝ) / 2 ≤ Real.cos x := by
  rw [← Real.cos_abs x]
  have hpi : (1 : ℝ) / 2 ≤ Real.pi / 3 := by linarith [Real.pi_gt_three]
  have hle : |x| ≤ Real.pi / 3 := hx.trans hpi
  have hpi_le : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  calc (1 : ℝ) / 2 = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
    _ ≤ Real.cos |x| := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) hpi_le hle

private lemma shifted_log_perturbation {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {Q m n : ℕ} (hQ : 1 ≤ Q) (hw : 0 < wTrap δ m n) :
    0 < (Q * m + 1) ^ 2 - (Q * n) ^ 2 ∧
    0 < 2 * (Q * m + 1) * (Q * n) ∧
    |Real.log ((((Q * m + 1) ^ 2 - (Q * n) ^ 2 : ℕ) : ℝ) /
      ((2 * (Q * m + 1) * (Q * n) : ℕ) : ℝ))| ≤ δ + 4 / (m : ℝ) := by
  obtain ⟨hn_pos, hnm, hlog_lt⟩ := log_abs_lt_of_wTrap_pos hδ0 hw
  have hm_pos : 0 < m := lt_trans hn_pos hnm
  have hQm_gt : Q * n < Q * m + 1 := by
    have : Q * n < Q * m := Nat.mul_lt_mul_of_pos_left hnm (by omega)
    omega
  have hA_pos_nat : 0 < (Q * m + 1) ^ 2 - (Q * n) ^ 2 := by
    have hsq : (Q * n) ^ 2 < (Q * m + 1) ^ 2 := Nat.pow_lt_pow_left hQm_gt (by decide)
    omega
  have hB_pos_nat : 0 < 2 * (Q * m + 1) * (Q * n) := by positivity
  refine ⟨hA_pos_nat, hB_pos_nat, ?_⟩
  set R : ℝ := ((m ^ 2 - n ^ 2 : ℕ) : ℝ) / ((2 * m * n : ℕ) : ℝ)
  set R' : ℝ := (((Q * m + 1) ^ 2 - (Q * n) ^ 2 : ℕ) : ℝ) /
      ((2 * (Q * m + 1) * (Q * n) : ℕ) : ℝ)
  have hmn_sq : n ^ 2 < m ^ 2 := Nat.pow_lt_pow_left hnm (by decide)
  have hsub_mn : ((m ^ 2 - n ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 - (n : ℝ) ^ 2 := by
    rw [Nat.cast_sub hmn_sq.le]
    push_cast
    rfl
  have hsub_Q : (((Q * m + 1) ^ 2 - (Q * n) ^ 2 : ℕ) : ℝ) =
      ((Q : ℝ) * (m : ℝ) + 1) ^ 2 - ((Q : ℝ) * (n : ℝ)) ^ 2 := by
    have hsq : (Q * n) ^ 2 ≤ (Q * m + 1) ^ 2 := (Nat.pow_lt_pow_left hQm_gt (by decide)).le
    rw [Nat.cast_sub hsq]
    push_cast
    rfl
  have hR_pos : 0 < R := by
    dsimp only [R]
    have h1 : (0 : ℝ) < ((m ^ 2 - n ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hmn_sq
    have h2 : (0 : ℝ) < ((2 * m * n : ℕ) : ℝ) := by positivity
    exact div_pos h1 h2
  have hR'_pos : 0 < R' := by
    dsimp only [R']
    have h1 : (0 : ℝ) < (((Q * m + 1) ^ 2 - (Q * n) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hA_pos_nat
    have h2 : (0 : ℝ) < ((2 * (Q * m + 1) * (Q * n) : ℕ) : ℝ) := by exact_mod_cast hB_pos_nat
    exact div_pos h1 h2
  have hR_ge : (3 : ℝ) / 4 ≤ R := by
    have hneg : -(1 / 4 : ℝ) ≤ Real.log R := by
      have := (abs_lt.mp hlog_lt).1
      linarith
    calc (3 : ℝ) / 4 = -(1 / 4 : ℝ) + 1 := by norm_num
      _ ≤ Real.exp (-(1 / 4 : ℝ)) := Real.add_one_le_exp _
      _ ≤ Real.exp (Real.log R) := Real.exp_le_exp.mpr hneg
      _ = R := Real.exp_log hR_pos
  have hQ_r : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have h2n_le_m : 2 * (n : ℝ) ≤ (m : ℝ) := by
    have hden_pos : (0 : ℝ) < ((2 * m * n : ℕ) : ℝ) := by positivity
    have hmul : (3 : ℝ) / 4 * ((2 * m * n : ℕ) : ℝ) ≤ ((m ^ 2 - n ^ 2 : ℕ) : ℝ) :=
      (le_div_iff₀ hden_pos).mp hR_ge
    rw [hsub_mn] at hmul
    push_cast at hmul
    have hfac : 0 ≤ (2 * (m : ℝ) + (n : ℝ)) * ((m : ℝ) - 2 * (n : ℝ)) := by linarith
    nlinarith only [hfac, hm_r, hn_r]
  have hdiff_ge : (3 : ℝ) / 4 * (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 - (n : ℝ) ^ 2 := by
    nlinarith only [h2n_le_m, hn_r]
  have hratio_ge : 1 ≤ R' / R := by
    rw [one_le_div hR_pos]
    dsimp only [R, R']
    rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hB_pos_nat)]
    rw [hsub_mn, hsub_Q]
    push_cast
    have hpos_diff : 0 ≤ 2 * (n : ℝ) *
        ((Q : ℝ) * (m : ℝ) ^ 2 + (Q : ℝ) * (n : ℝ) ^ 2 + (m : ℝ)) := by positivity
    have hid : (((Q : ℝ) * (m : ℝ) + 1) ^ 2 - ((Q : ℝ) * (n : ℝ)) ^ 2) * (2 * (m : ℝ) * (n : ℝ)) -
        ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) * (2 * ((Q : ℝ) * (m : ℝ) + 1) * ((Q : ℝ) * (n : ℝ))) =
        2 * (n : ℝ) * ((Q : ℝ) * (m : ℝ) ^ 2 + (Q : ℝ) * (n : ℝ) ^ 2 + (m : ℝ)) := by ring
    linarith
  have hratio_le : R' / R ≤ 1 + 4 / (m : ℝ) := by
    rw [div_le_iff₀ hR_pos]
    dsimp only [R, R']
    have hB_pos_r : (0 : ℝ) < ((2 * (Q * m + 1) * (Q * n) : ℕ) : ℝ) := by
      exact_mod_cast hB_pos_nat
    have hden_pos : (0 : ℝ) < ((2 * m * n : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hB_pos_r]
    have hclear : (1 + 4 / (m : ℝ)) * (((m ^ 2 - n ^ 2 : ℕ) : ℝ) / ((2 * m * n : ℕ) : ℝ)) *
        ((2 * (Q * m + 1) * (Q * n) : ℕ) : ℝ) =
        (1 + 4 / (m : ℝ)) * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) *
          ((Q : ℝ) * ((Q : ℝ) * (m : ℝ) + 1) / (m : ℝ)) := by
      rw [hsub_mn]
      push_cast
      field_simp
    rw [hclear, hsub_Q]
    have hA_le : ((Q : ℝ) * (m : ℝ) + 1) ^ 2 - ((Q : ℝ) * (n : ℝ)) ^ 2 ≤
        (1 + 4 / (m : ℝ)) * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) * (Q : ℝ) ^ 2 := by
      have h1 : 2 * (Q : ℝ) * (m : ℝ) + 1 ≤ 3 * (Q : ℝ) ^ 2 * (m : ℝ) := by
        have hQ2 : (Q : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith only [hQ_r]
        have hQm : (1 : ℝ) ≤ (Q : ℝ) * (m : ℝ) := by nlinarith only [hQ_r, hm_r]
        nlinarith only [hQ2, hQm, hm_r]
      have h4 : 3 * (m : ℝ) ≤ 4 / (m : ℝ) * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
        linarith
      have h2 : 3 * (Q : ℝ) ^ 2 * (m : ℝ) ≤
          4 / (m : ℝ) * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) * (Q : ℝ) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right h4 (sq_nonneg (Q : ℝ))
        linarith
      have hlhs : ((Q : ℝ) * (m : ℝ) + 1) ^ 2 - ((Q : ℝ) * (n : ℝ)) ^ 2 =
          ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) * (Q : ℝ) ^ 2 + (2 * (Q : ℝ) * (m : ℝ) + 1) := by ring
      have hrhs : (1 + 4 / (m : ℝ)) * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) * (Q : ℝ) ^ 2 =
          ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) * (Q : ℝ) ^ 2 +
            4 / (m : ℝ) * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) * (Q : ℝ) ^ 2 := by ring
      linarith
    have hQ_fac : (Q : ℝ) ^ 2 ≤ (Q : ℝ) * ((Q : ℝ) * (m : ℝ) + 1) / (m : ℝ) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith only [hQ_r, hm_r]
    have hnonneg : 0 ≤ (1 + 4 / (m : ℝ)) * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) := by
      have : 0 ≤ (m : ℝ) ^ 2 - (n : ℝ) ^ 2 := by nlinarith only [hdiff_ge, hm_r]
      positivity
    exact hA_le.trans (mul_le_mul_of_nonneg_left hQ_fac hnonneg)
  have hlog_ratio_nonneg : 0 ≤ Real.log (R' / R) := Real.log_nonneg hratio_ge
  have hlog_ratio_le : Real.log (R' / R) ≤ 4 / (m : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hR'_pos hR_pos)
    linarith
  have hlog_eq : Real.log R' = Real.log R + Real.log (R' / R) := by
    rw [Real.log_div hR'_pos.ne' hR_pos.ne']
    ring
  rw [hlog_eq]
  calc |Real.log R + Real.log (R' / R)|
      ≤ |Real.log R| + |Real.log (R' / R)| := abs_add_le _ _
    _ = |Real.log R| + Real.log (R' / R) := by rw [abs_of_nonneg hlog_ratio_nonneg]
    _ ≤ δ + 4 / (m : ℝ) := add_le_add hlog_lt.le hlog_ratio_le

private lemma wTrap_eq_one_in_cone {δ : ℝ} (hδ0 : 0 < δ) {m n : ℕ} (hn : 0 < n)
    (hlo : (1 + Real.sqrt 2) * (n : ℝ) ≤ (m : ℝ))
    (hhi : (m : ℝ) ≤ (1 + Real.sqrt 2 + δ / 2) * (n : ℝ)) :
    wTrap δ m n = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnm_r : (n : ℝ) < (m : ℝ) := by nlinarith
  have hnm : n < m := by exact_mod_cast hnm_r
  have hm_pos : 0 < m := lt_trans hn hnm
  have hmn_sq : n ^ 2 < m ^ 2 := Nat.pow_lt_pow_left hnm (by decide)
  have hsub_mn : ((m ^ 2 - n ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 - (n : ℝ) ^ 2 := by
    rw [Nat.cast_sub hmn_sq.le]
    push_cast
    rfl
  set R : ℝ := ((m ^ 2 - n ^ 2 : ℕ) : ℝ) / ((2 * m * n : ℕ) : ℝ)
  have hden_pos : (0 : ℝ) < ((2 * m * n : ℕ) : ℝ) := by
    exact_mod_cast (by positivity : 0 < 2 * m * n)
  have hR_ge : 1 ≤ R := by
    dsimp only [R]
    rw [one_le_div hden_pos, hsub_mn]
    push_cast
    have h1 : Real.sqrt 2 * (n : ℝ) ≤ (m : ℝ) - (n : ℝ) := by linarith
    have h2 : (Real.sqrt 2 * (n : ℝ)) ^ 2 ≤ ((m : ℝ) - (n : ℝ)) ^ 2 :=
      sq_le_sq' (by nlinarith) h1
    nlinarith only [h2, hsq2_sq]
  have hR_le : R ≤ 1 + δ / 2 := by
    dsimp only [R]
    rw [div_le_iff₀ hden_pos, hsub_mn]
    push_cast
    set h : ℝ := (m : ℝ) - (1 + Real.sqrt 2) * (n : ℝ)
    have hh0 : 0 ≤ h := by dsimp only [h]; linarith
    have hh1 : h ≤ (δ / 2) * (n : ℝ) := by dsimp only [h]; linarith
    have hm_eq : (m : ℝ) = (1 + Real.sqrt 2) * (n : ℝ) + h := by dsimp only [h]; ring
    rw [hm_eq]
    nlinarith
  have hlog_nonneg : 0 ≤ Real.log R := Real.log_nonneg hR_ge
  have hlog_le : Real.log R ≤ δ / 2 := by
    have h1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hR_ge)
    linarith
  apply wTrap_eq_one hδ0 hn hnm
  rwa [abs_of_nonneg hlog_nonneg]

private noncomputable def wSum (δ : ℝ) (N : ℕ) : ℝ :=
  ((N : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, wTrap δ m n

private lemma wSum_nonneg (δ : ℝ) (N : ℕ) : 0 ≤ wSum δ N := by
  unfold wSum
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (wTrap_bounds δ _ _).1)

private lemma wSum_lower_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ∀ᶠ N : ℕ in atTop, δ / 512 ≤ wSum δ N := by
  let N₀ : ℕ := max 64 (Nat.ceil (64 / δ))
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hN64 : 64 ≤ N := le_trans (le_max_left _ _) hN
  have hN_delta : 64 / δ ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set K : ℕ := Nat.floor (δ * (N : ℝ) / 32)
  have hK_ge : δ * (N : ℝ) / 64 ≤ (K : ℝ) := by
    have hge2 : (2 : ℝ) ≤ δ * (N : ℝ) / 32 := by
      have : 64 ≤ (N : ℝ) * δ := (div_le_iff₀ hδ0).mp hN_delta
      linarith
    have hlt := Nat.sub_one_lt_floor (δ * (N : ℝ) / 32)
    linarith
  have hK_le : (K : ℝ) ≤ δ * (N : ℝ) / 32 := Nat.floor_le (by positivity)
  have hsq2_le : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hinner : ∀ n ∈ Finset.Icc (N / 8) (N / 4),
      (K : ℝ) ≤ ∑ m ∈ Finset.Icc 1 N, wTrap δ m n := by
    intro n hn
    have hn_lo : N / 8 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_hi : n ≤ N / 4 := (Finset.mem_Icc.mp hn).2
    have hn_pos : 0 < n := by omega
    let m0 : ℕ := Nat.ceil ((1 + Real.sqrt 2) * (n : ℝ))
    let f : ℕ → ℕ := fun j => m0 + j
    have hinj : Set.InjOn f (Finset.range K : Set ℕ) := fun a _ b _ h => by
      dsimp only [f] at h
      omega
    have himg : (Finset.range K).image f ⊆ Finset.Icc 1 N := by
      intro m hm
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
      have hj_lt : j < K := Finset.mem_range.mp hj
      have hm0_ge : (1 + Real.sqrt 2) * (n : ℝ) ≤ (m0 : ℝ) := Nat.le_ceil _
      have hm0_lt : (m0 : ℝ) < (1 + Real.sqrt 2) * (n : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hn_r_lo : (N : ℝ) / 8 - 1 ≤ (n : ℝ) := by
        have h1 : 8 * (N / 8) + 8 > N := by omega
        have h2 : (8 : ℝ) * ((N / 8 : ℕ) : ℝ) + 8 > (N : ℝ) := by exact_mod_cast h1
        have h3 : ((N / 8 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_lo
        linarith
      have hn_r_hi : (n : ℝ) ≤ (N : ℝ) / 4 := by
        have h1 : 4 * (N / 4) ≤ N := Nat.mul_div_le N 4
        have h2 : (4 : ℝ) * ((N / 4 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
        have h3 : (n : ℝ) ≤ ((N / 4 : ℕ) : ℝ) := by exact_mod_cast hn_hi
        linarith
      have hm_hi_r : ((m0 + j : ℕ) : ℝ) ≤ (N : ℝ) := by
        have hj_r : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hj_lt.le
        have h64 : (64 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN64
        push_cast
        nlinarith
      have hm_lo : 1 ≤ m0 + j := by
        have h1 : (1 : ℝ) ≤ (m0 : ℝ) := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
          have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
          nlinarith
        have h2 : 1 ≤ m0 := by exact_mod_cast h1
        omega
      exact Finset.mem_Icc.mpr ⟨hm_lo, by exact_mod_cast hm_hi_r⟩
    have hval : ∀ m ∈ (Finset.range K).image f, wTrap δ m n = 1 := by
      intro m hm
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
      have hj_lt : j < K := Finset.mem_range.mp hj
      have hm0_ge : (1 + Real.sqrt 2) * (n : ℝ) ≤ (m0 : ℝ) := Nat.le_ceil _
      have hm0_lt : (m0 : ℝ) < (1 + Real.sqrt 2) * (n : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hj_le : (j : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj_lt
      have hn_ge_N16 : (N : ℝ) / 16 ≤ (n : ℝ) := by
        have h1 : N / 8 ≥ N / 16 + 1 := by omega
        have h2 : 16 * (N / 16) + 16 > N := by omega
        have h3 : (16 : ℝ) * ((N / 16 : ℕ) : ℝ) + 16 > (N : ℝ) := by exact_mod_cast h2
        have h4 : ((N / 16 : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast le_trans h1 hn_lo
        linarith
      have hhi_m : ((m0 + j : ℕ) : ℝ) ≤ (1 + Real.sqrt 2 + δ / 2) * (n : ℝ) := by
        push_cast
        nlinarith
      have hlo_m : (1 + Real.sqrt 2) * (n : ℝ) ≤ ((m0 + j : ℕ) : ℝ) := by
        push_cast
        linarith
      exact wTrap_eq_one_in_cone hδ0 hn_pos hlo_m hhi_m
    calc (K : ℝ) = (((Finset.range K).image f).card : ℝ) := by
          rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      _ = ∑ m ∈ (Finset.range K).image f, (1 : ℝ) := by simp
      _ = ∑ m ∈ (Finset.range K).image f, wTrap δ m n :=
          Finset.sum_congr rfl fun m hm => (hval m hm).symm
      _ ≤ ∑ m ∈ Finset.Icc 1 N, wTrap δ m n :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun m _ _ => (wTrap_bounds δ m n).1
  have hsub_n : Finset.Icc (N / 8) (N / 4) ⊆ Finset.Icc 1 N := by
    intro n hn
    have h1 := (Finset.mem_Icc.mp hn).1
    have h2 := (Finset.mem_Icc.mp hn).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcard_n : (N : ℝ) / 8 ≤ ((Finset.Icc (N / 8) (N / 4)).card : ℝ) := by
    rw [Nat.card_Icc]
    have h1 : N / 4 + 1 - N / 8 ≥ N / 8 + 1 := by omega
    have h2 : 8 * (N / 8) + 8 > N := by omega
    have h3 : (8 : ℝ) * ((N / 8 : ℕ) : ℝ) + 8 > (N : ℝ) := by exact_mod_cast h2
    have h4 : ((N / 8 : ℕ) : ℝ) + 1 ≤ ((N / 4 + 1 - N / 8 : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hsum_ge : (N : ℝ) / 8 * (K : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, wTrap δ m n := by
    rw [Finset.sum_comm]
    calc (N : ℝ) / 8 * (K : ℝ)
        ≤ ((Finset.Icc (N / 8) (N / 4)).card : ℝ) * (K : ℝ) :=
          mul_le_mul_of_nonneg_right hcard_n (Nat.cast_nonneg K)
      _ = ∑ _n ∈ Finset.Icc (N / 8) (N / 4), (K : ℝ) := by simp
      _ ≤ ∑ n ∈ Finset.Icc (N / 8) (N / 4), ∑ m ∈ Finset.Icc 1 N, wTrap δ m n :=
          Finset.sum_le_sum hinner
      _ ≤ ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, wTrap δ m n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_n fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => (wTrap_bounds δ _ _).1
  unfold wSum
  rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hN_pos 2)]
  nlinarith

private noncomputable def pythAvg (δ : ℝ) (Q N : ℕ) (f : ℕ → ℂ) : ℂ :=
  ((N : ℂ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
    (wTrap δ m n : ℂ) * f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) *
      star (f (2 * (Q * m + 1) * (Q * n)))

private lemma pythAvg_re (δ : ℝ) (Q N : ℕ) (f : ℕ → ℂ) :
    (pythAvg δ Q N f).re =
      ((N : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        wTrap δ m n *
          (f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))).re := by
  unfold pythAvg
  have hinv : ((N : ℂ) ^ 2)⁻¹ = ((((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hinv, Complex.re_ofReal_mul]
  congr 1
  simp only [Complex.re_sum, mul_assoc, Complex.re_ofReal_mul]

private lemma pythAvg_integrable (μ : Measure (ℕ → ℂ)) [IsFiniteMeasure μ]
    (hae : ∀ᵐ f ∂μ, ∃ t : ℝ, ∀ r : ℕ, 0 < r → f r = (r : ℂ) ^ (Complex.I * (t : ℂ)))
    (δ : ℝ) {Q N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N) :
    Integrable (pythAvg δ Q N) μ := by
  have hmeas : Measurable (pythAvg δ Q N) := by
    unfold pythAvg
    refine measurable_const.mul (Finset.measurable_sum _ fun m _ =>
      Finset.measurable_sum _ fun n _ => ?_)
    exact (measurable_const.mul (measurable_pi_apply _)).mul
      (Complex.continuous_conj.measurable.comp (measurable_pi_apply _))
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
  filter_upwards [hae] with f ⟨t, ht⟩
  unfold pythAvg
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hsum : ‖∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
      (wTrap δ m n : ℂ) * f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) *
        star (f (2 * (Q * m + 1) * (Q * n)))‖ ≤ (N : ℝ) ^ 2 := by
    calc ‖∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            (wTrap δ m n : ℂ) * f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) *
              star (f (2 * (Q * m + 1) * (Q * n)))‖
        ≤ ∑ m ∈ Finset.Icc 1 N, ‖∑ n ∈ Finset.Icc 1 N,
            (wTrap δ m n : ℂ) * f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) *
              star (f (2 * (Q * m + 1) * (Q * n)))‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            ‖(wTrap δ m n : ℂ) * f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) *
              star (f (2 * (Q * m + 1) * (Q * n)))‖ :=
          Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Icc 1 N, ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => ?_
          by_cases hmn : 0 < n ∧ n < m
          · have hQm_gt : Q * n < Q * m + 1 := by
              have : Q * n < Q * m := Nat.mul_lt_mul_of_pos_left hmn.2 (by omega)
              omega
            have hA_pos : 0 < (Q * m + 1) ^ 2 - (Q * n) ^ 2 := by
              have : (Q * n) ^ 2 < (Q * m + 1) ^ 2 := Nat.pow_lt_pow_left hQm_gt (by decide)
              omega
            have hB_pos : 0 < 2 * (Q * m + 1) * (Q * n) := by
              have := hmn.1
              positivity
            rw [norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (wTrap_bounds δ m n).1,
              ht _ hA_pos, arch_norm_eq_one hA_pos t,
              norm_star, ht _ hB_pos, arch_norm_eq_one hB_pos t, mul_one, mul_one]
            exact (wTrap_bounds δ m n).2
          · have hw0 : wTrap δ m n = 0 := by
              unfold wTrap
              rw [if_neg hmn]
            simp [hw0]
      _ = (N : ℝ) ^ 2 := by
          simp [Nat.card_Icc, sq]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  calc ((N : ℝ) ^ 2)⁻¹ * ‖∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (wTrap δ m n : ℂ) * f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) *
            star (f (2 * (Q * m + 1) * (Q * n)))‖
      ≤ ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hN_pos.ne')

private lemma pythAvg_re_ge_neg_wSum {δ : ℝ} {Q N : ℕ} (hQ : 1 ≤ Q) {f : ℕ → ℂ} {t : ℝ}
    (hf : ∀ r : ℕ, 0 < r → f r = (r : ℂ) ^ (Complex.I * (t : ℂ))) :
    -wSum δ N ≤ (pythAvg δ Q N f).re := by
  rw [pythAvg_re]
  unfold wSum
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by positivity)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  by_cases hmn : 0 < n ∧ n < m
  · have hQm_gt : Q * n < Q * m + 1 := by
      have : Q * n < Q * m := Nat.mul_lt_mul_of_pos_left hmn.2 (by omega)
      omega
    have hA_pos : 0 < (Q * m + 1) ^ 2 - (Q * n) ^ 2 := by
      have : (Q * n) ^ 2 < (Q * m + 1) ^ 2 := Nat.pow_lt_pow_left hQm_gt (by decide)
      omega
    have hB_pos : 0 < 2 * (Q * m + 1) * (Q * n) := by
      have := hmn.1
      positivity
    rw [hf _ hA_pos, hf _ hB_pos, arch_mul_star_re hA_pos hB_pos t]
    have hcos : -1 ≤ Real.cos (t * Real.log ((((Q * m + 1) ^ 2 - (Q * n) ^ 2 : ℕ) : ℝ) /
        ((2 * (Q * m + 1) * (Q * n) : ℕ) : ℝ))) := Real.neg_one_le_cos _
    nlinarith [(wTrap_bounds δ m n).1]
  · have hw0 : wTrap δ m n = 0 := by
      unfold wTrap
      rw [if_neg hmn]
    simp [hw0]

private lemma pythAvg_re_ge_on_archSet {M : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hMδ : 2 * (M : ℝ) * δ ≤ 1 / 2) {Q N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N)
    {f : ℕ → ℂ} (hf : f ∈ archSet M) :
    (1 / 2 : ℝ) * wSum δ N - (3 / 2 : ℝ) * (Nat.ceil (4 / δ) : ℝ) / (N : ℝ) ≤
      (pythAvg δ Q N f).re := by
  obtain ⟨t, htM, hft⟩ := hf
  set m0 : ℕ := Nat.ceil (4 / δ)
  rw [pythAvg_re]
  unfold wSum
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsum_ge :
      (1 / 2 : ℝ) * (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, wTrap δ m n) -
        (3 / 2 : ℝ) * (m0 : ℝ) * (N : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        wTrap δ m n *
          (f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))).re := by
    have hterm : ∀ m ∈ Finset.Icc 1 N,
        (1 / 2 : ℝ) * (∑ n ∈ Finset.Icc 1 N, wTrap δ m n) -
          (if m < m0 then (3 / 2 : ℝ) * (N : ℝ) else 0) ≤
        ∑ n ∈ Finset.Icc 1 N, wTrap δ m n *
          (f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))).re := by
      intro m _
      by_cases hm : m < m0
      · rw [if_pos hm]
        have h1 : ∀ n ∈ Finset.Icc 1 N,
            (1 / 2 : ℝ) * wTrap δ m n - (3 / 2 : ℝ) ≤
              wTrap δ m n *
                (f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))).re := by
          intro n _
          by_cases hmn : 0 < n ∧ n < m
          · have hQm_gt : Q * n < Q * m + 1 := by
              have : Q * n < Q * m := Nat.mul_lt_mul_of_pos_left hmn.2 (by omega)
              omega
            have hA_pos : 0 < (Q * m + 1) ^ 2 - (Q * n) ^ 2 := by
              have : (Q * n) ^ 2 < (Q * m + 1) ^ 2 := Nat.pow_lt_pow_left hQm_gt (by decide)
              omega
            have hB_pos : 0 < 2 * (Q * m + 1) * (Q * n) := by
              have := hmn.1
              positivity
            rw [hft _ hA_pos, hft _ hB_pos, arch_mul_star_re hA_pos hB_pos t]
            have hcos := Real.neg_one_le_cos
              (t * Real.log ((((Q * m + 1) ^ 2 - (Q * n) ^ 2 : ℕ) : ℝ) /
                ((2 * (Q * m + 1) * (Q * n) : ℕ) : ℝ)))
            have hwb := wTrap_bounds δ m n
            nlinarith
          · have hw0 : wTrap δ m n = 0 := by
              unfold wTrap
              rw [if_neg hmn]
            simp [hw0]
            norm_num
        calc (1 / 2 : ℝ) * (∑ n ∈ Finset.Icc 1 N, wTrap δ m n) - (3 / 2 : ℝ) * (N : ℝ)
            = ∑ n ∈ Finset.Icc 1 N, ((1 / 2 : ℝ) * wTrap δ m n - (3 / 2 : ℝ)) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
              simp [Nat.card_Icc]
              ring
          _ ≤ ∑ n ∈ Finset.Icc 1 N, wTrap δ m n *
                (f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) *
                  star (f (2 * (Q * m + 1) * (Q * n)))).re :=
              Finset.sum_le_sum h1
      · rw [if_neg hm, sub_zero, Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ => ?_
        by_cases hw : 0 < wTrap δ m n
        · obtain ⟨hA_pos, hB_pos, hlog_le⟩ := shifted_log_perturbation hδ0 hδ4 hQ hw
          rw [hft _ hA_pos, hft _ hB_pos, arch_mul_star_re hA_pos hB_pos t]
          have hm_ge : (4 / δ) ≤ (m : ℝ) :=
            le_trans (Nat.le_ceil (4 / δ)) (by exact_mod_cast le_of_not_gt hm)
          have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_ge
          have h4m : 4 / (m : ℝ) ≤ δ :=
            (div_le_iff₀ hm_pos).mpr (by linarith [(div_le_iff₀ hδ0).mp hm_ge])
          have harg : |t * Real.log ((((Q * m + 1) ^ 2 - (Q * n) ^ 2 : ℕ) : ℝ) /
              ((2 * (Q * m + 1) * (Q * n) : ℕ) : ℝ))| ≤ 1 / 2 := by
            rw [abs_mul]
            have hlog2 : |Real.log ((((Q * m + 1) ^ 2 - (Q * n) ^ 2 : ℕ) : ℝ) /
                ((2 * (Q * m + 1) * (Q * n) : ℕ) : ℝ))| ≤ 2 * δ := by linarith
            calc |t| * |Real.log _| ≤ (M : ℝ) * (2 * δ) :=
                  mul_le_mul htM hlog2 (abs_nonneg _) (Nat.cast_nonneg M)
              _ = 2 * (M : ℝ) * δ := by ring
              _ ≤ 1 / 2 := hMδ
          have hcos : (1 / 2 : ℝ) ≤ Real.cos _ := cos_ge_half_of_abs_le_half harg
          nlinarith [(wTrap_bounds δ m n).1]
        · have hw0 : wTrap δ m n = 0 := le_antisymm (le_of_not_gt hw) (wTrap_bounds δ m n).1
          simp [hw0]
    have hsum_ite : ∑ m ∈ Finset.Icc 1 N, (if m < m0 then (3 / 2 : ℝ) * (N : ℝ) else 0) ≤
        (3 / 2 : ℝ) * (m0 : ℝ) * (N : ℝ) := by
      rw [← Finset.sum_filter]
      have hcard : ((Finset.Icc 1 N).filter (fun m => m < m0)).card ≤ m0 := by
        calc ((Finset.Icc 1 N).filter (fun m => m < m0)).card
            ≤ (Finset.range m0).card := by
              refine Finset.card_le_card fun x hx => ?_
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
          _ = m0 := Finset.card_range m0
      have hcard_r : (((Finset.Icc 1 N).filter (fun m => m < m0)).card : ℝ) ≤ (m0 : ℝ) := by
        exact_mod_cast hcard
      simp only [Finset.sum_const, nsmul_eq_mul]
      nlinarith
    have hsum_all := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_all
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ ((N : ℝ) ^ 2)⁻¹)
  have hsimp : ((N : ℝ) ^ 2)⁻¹ *
      ((1 / 2 : ℝ) * (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, wTrap δ m n) -
        (3 / 2 : ℝ) * (m0 : ℝ) * (N : ℝ)) =
      (1 / 2 : ℝ) * (((N : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, wTrap δ m n) -
        (3 / 2 : ℝ) * (m0 : ℝ) / (N : ℝ) := by
    field_simp
  linarith

theorem proof_H3 : OMA.R_Green23_green_23_R1_H2_R1.H3 := by
  intro μ _ hpos hae
  obtain ⟨M, hM1, hM_tail⟩ := exists_truncation μ hpos hae
  set c0 : ℝ := (μ {fun _ => (1 : ℂ)}).toReal
  have hc0_pos : 0 < c0 := ENNReal.toReal_pos hpos.ne' (measure_ne_top μ _)
  set δ : ℝ := min (1 / 4 : ℝ) (1 / (4 * (M : ℝ)))
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_lt : δ < 1 / 2 := lt_of_le_of_lt hδ4 (by norm_num)
  have hMδ : 2 * (M : ℝ) * δ ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (4 * (M : ℝ)) := min_le_right _ _
    have h2 : 4 * (M : ℝ) * δ ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * (M : ℝ))
      rwa [mul_one_div_cancel (by positivity)] at this
    linarith
  set ρ : ℝ := c0 * δ / 4096
  have hρ_pos : 0 < ρ := by positivity
  refine ⟨δ, ρ, hδ0, hδ_lt, hρ_pos, fun Q hQ => ?_⟩
  set m0 : ℕ := Nat.ceil (4 / δ)
  set U : ℝ := (μ (archSet M)).toReal
  set V : ℝ := (μ (archSet M)ᶜ).toReal
  have hU_ge : c0 ≤ U := by
    have hsub : ({fun _ => (1 : ℂ)} : Set (ℕ → ℂ)) ⊆ archSet M := by
      intro f hf
      rw [Set.mem_singleton_iff.mp hf]
      exact one_mem_archSet M
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
  have hV_lt : V < c0 / 4 := hM_tail
  have hU_nonneg : 0 ≤ U := ENNReal.toReal_nonneg
  have hC_ev : ∀ᶠ N : ℕ in atTop,
      (3 / 2 : ℝ) * (m0 : ℝ) * U / (N : ℝ) ≤ c0 * δ / 4096 := by
    have htend : Tendsto (fun N : ℕ => (3 / 2 : ℝ) * (m0 : ℝ) * U / (N : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h2 := h1.const_mul ((3 / 2 : ℝ) * (m0 : ℝ) * U)
      simpa [div_eq_mul_inv] using h2
    exact htend.eventually (Iic_mem_nhds (by positivity))
  filter_upwards [eventually_ge_atTop 1, wSum_lower_bound hδ0 hδ4, hC_ev] with N hN1 hwS hCerr
  change ρ ≤ (∫ f, pythAvg δ Q N f ∂μ).re
  have hint : Integrable (pythAvg δ Q N) μ := pythAvg_integrable μ hae δ hQ hN1
  have hre_eq : (∫ f, pythAvg δ Q N f ∂μ).re = ∫ f, (pythAvg δ Q N f).re ∂μ := by
    simpa [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hint).symm
  rw [hre_eq]
  set a : ℝ := (1 / 2 : ℝ) * wSum δ N - (3 / 2 : ℝ) * (m0 : ℝ) / (N : ℝ)
  set b : ℝ := -wSum δ N
  let g : (ℕ → ℂ) → ℝ :=
    fun f => (archSet M).indicator (fun _ => a) f + (archSet M)ᶜ.indicator (fun _ => b) f
  have hg_int : Integrable g μ :=
    ((integrable_const a).indicator (measurableSet_archSet M)).add
      ((integrable_const b).indicator (measurableSet_archSet M).compl)
  have hg_le : ∀ᵐ f ∂μ, g f ≤ (pythAvg δ Q N f).re := by
    filter_upwards [hae] with f ⟨t, ht⟩
    by_cases hf : f ∈ archSet M
    · have hgf : g f = a := by
        dsimp only [g]
        rw [Set.indicator_of_mem hf, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hf), add_zero]
      rw [hgf]
      exact pythAvg_re_ge_on_archSet hδ0 hδ4 hMδ hQ hN1 hf
    · have hgf : g f = b := by
        dsimp only [g]
        rw [Set.indicator_of_notMem hf, Set.indicator_of_mem (Set.mem_compl hf), zero_add]
      rw [hgf]
      exact pythAvg_re_ge_neg_wSum hQ ht
  have hint_g : ∫ f, g f ∂μ = a * U + b * V := by
    dsimp only [g]
    rw [integral_add ((integrable_const a).indicator (measurableSet_archSet M))
          ((integrable_const b).indicator (measurableSet_archSet M).compl),
      integral_indicator_const a (measurableSet_archSet M),
      integral_indicator_const b (measurableSet_archSet M).compl]
    simp only [Measure.real, smul_eq_mul, U, V]
    ring
  have hmono : ∫ f, g f ∂μ ≤ ∫ f, (pythAvg δ Q N f).re ∂μ :=
    integral_mono_ae hg_int (Complex.reCLM.integrable_comp hint) hg_le
  rw [hint_g] at hmono
  have hwS_nonneg : 0 ≤ wSum δ N := wSum_nonneg δ N
  have hbound : ρ ≤ a * U + b * V := by
    have h1 : a * U + b * V =
        (U / 2 - V) * wSum δ N - (3 / 2 : ℝ) * (m0 : ℝ) * U / (N : ℝ) := by
      dsimp only [a, b]
      ring
    rw [h1]
    have hUV : c0 / 4 ≤ U / 2 - V := by linarith
    have hprod : (c0 / 4) * (δ / 512) ≤ (U / 2 - V) * wSum δ N :=
      mul_le_mul hUV hwS (by positivity) (by linarith)
    dsimp only [ρ]
    linarith
  exact hbound.trans hmono

end Green23H3Proof

theorem OMA.solution : OMA.R_Green23_green_23_R1_H2_R1.H3 :=
  Green23H3Proof.proof_H3
