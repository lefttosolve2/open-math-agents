import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3
import Mathlib

-- Reference: google-deepmind/formal-papers (PaperLib.NumberTheory.ExplicitPrimeAbundancy.HuxleyZeroDensity)
-- Credit: @Oceanswave

/-!
# Huxley's zero-density estimate on a dyadic band via four analytic inputs

Reduces the dyadic-band Huxley zero-density estimate
`OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3.H1` (`4/5 ≤ σ ≤ 1`,
`N_band(σ, T) ≪_ε T^{3(1-σ)/(3σ-1) + ε}`) to four classical analytic inputs:
1. `H1`: Huxley's large values theorem for dyadic Dirichlet polynomials.
2. `H2`: Ingham's fourth moment bound for `ζ(1/2 + it)`.
3. `H3`: Zero detection with the Möbius mollifier on the critical strip.
4. `H4`: Weyl-Hardy-Littlewood subconvexity bound `|ζ(1/2 + it)| ≪ (|t|+2)^{1/6} log(|t|+2)`.

The local Riemann-von Mangoldt bound on unit vertical strips (`local_rvm`) is proved
unconditionally in-file via the Euler-Maclaurin continuation of `(s - 1) ζ(s)` and
Jensen's inequality. Zeros in `[σ, 1] × (T, 2T]` are grouped into unit boxes and split
via `H3` with `X = T^η` and `Y = T^{3/(4(3σ-1))}` into Type I and Type II zeros.
Type II zeros are bounded by `H2` (fourth moment) for `σ ≤ 5/6 + ε'/4` and eliminated
for `σ > 5/6 + ε'/4` by `H4` (Weyl subconvexity). Type I zeros are handled on dyadic
blocks via Taylor expansion of `(n/N)^{-(β-σ)}` (removing `Re ρ - σ` uniformly with
`O(log T)` terms and no ordinate shift), raising to an integer power `k ∈ [2, K_max(ε)]`
landing in `[T^{1/(3σ-1)}, T^{3/(2(3σ-1)) + 2η}]`, and applying `H1`.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3_H1_R1

/- ### Section 1: Local Riemann-von Mangoldt bound on unit vertical strips -/

section LocalRvM

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology

private lemma one_fourth_le_norm_riemannZeta_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    (1 / 4 : ℝ) ≤ ‖riemannZeta s‖ := by
  have hs1 : 1 < s.re := by linarith
  have hsum_real : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ s.re) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs1)
    exact h.congr fun n ↦ by push_cast; rfl
  have hsum : Summable (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 1) ^ s) := by
    refine Summable.of_norm (hsum_real.congr fun n ↦ ?_)
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, one_div, one_div, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hn]
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1, hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one]
  have htail_le : ‖∑' n : ℕ, (1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤ 3 / 4 := by
    have hshift_norm :
        Summable (fun n : ℕ ↦ ‖(1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖) :=
      (summable_nat_add_iff (f := fun n : ℕ ↦ ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖) 1).mpr hsum.norm
    refine (norm_tsum_le_tsum_norm hshift_norm).trans ?_
    rw [hshift_norm.tsum_eq_zero_add]
    have h0 : ‖(1 : ℂ) / (((0 + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤ 1 / 4 := by
      have h2 : (((0 + 1 : ℕ) : ℂ) + 1) = ((2 : ℝ) : ℂ) := by norm_num
      rw [h2, one_div, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two,
        show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
      refine inv_anti₀ (by norm_num) ?_
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le one_le_two hs
    have hshift2 :
        Summable (fun n : ℕ ↦ ‖(1 : ℂ) / (((n + 1 + 1 : ℕ) : ℂ) + 1) ^ s‖) :=
      (summable_nat_add_iff (f := fun n : ℕ ↦ ‖(1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖) 1).mpr
        hshift_norm
    have hrest : ∑' n : ℕ, ‖(1 : ℂ) / (((n + 1 + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤ 1 / 2 := by
      have htele2 :
          HasSum (fun n : ℕ ↦ (1 : ℝ) / (((n : ℝ) + 2) * ((n : ℝ) + 3))) (1 / 2) := by
        have h1 : ∀ n : ℕ, (1 : ℝ) / (((n : ℝ) + 2) * ((n : ℝ) + 3)) =
            1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3) := fun n ↦ by
          have ha : (n : ℝ) + 2 ≠ 0 := by positivity
          have hb : (n : ℝ) + 3 ≠ 0 := by positivity
          field_simp; ring
        simp_rw [h1]
        refine (hasSum_iff_tendsto_nat_of_nonneg
          (fun n ↦ by rw [← h1 n]; positivity) (1 / 2)).mpr ?_
        have hpar : ∀ N : ℕ, ∑ n ∈ range N, (1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3)) =
            1 / 2 - 1 / ((N : ℝ) + 2) := by
          intro N
          induction N with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih, Nat.cast_succ]
            ring
        simp_rw [hpar]
        have hlim : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 2)) atTop (𝓝 0) := by
          have h :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          refine h.congr fun N ↦ ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring_nf
        simpa using tendsto_const_nhds.sub hlim
      rw [← htele2.tsum_eq]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) hshift2 htele2.summable
      have hn : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      have hcast : (((n + 1 + 1 : ℕ) : ℂ) + 1) = (((n : ℝ) + 3 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, one_div, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hn, one_div]
      refine inv_anti₀ (by positivity) ?_
      calc ((n : ℝ) + 2) * ((n : ℝ) + 3) ≤ ((n : ℝ) + 3) ^ (2 : ℝ) := by
              rw [Real.rpow_two, sq]
              nlinarith [Nat.cast_nonneg (α := ℝ) n]
        _ ≤ ((n : ℝ) + 3) ^ s.re :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hs
    linarith
  have htri :=
    norm_sub_norm_le (1 : ℂ) (-∑' n : ℕ, (1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s)
  rw [sub_neg_eq_add, norm_neg, norm_one] at htri
  linarith

private lemma differentiableOn_sawtooth_integral :
    DifferentiableOn ℂ
      (fun s : ℂ ↦
        ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      {s : ℂ | 0 < s.re} := by
  let sawtoothTail : ℝ → ℂ :=
    fun t : ℝ ↦ if (1 : ℝ) ≤ t then ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) else 0
  have hnorm : ∀ t : ℝ, ‖sawtoothTail t‖ ≤ 1 := fun t ↦ by
    dsimp only [sawtoothTail]
    split_ifs with h
    · rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (by linarith)))]
      linarith [Nat.lt_floor_add_one t]
    · simp
  have hmeas : Measurable sawtoothTail := by
    change Measurable (fun t : ℝ ↦ if (1 : ℝ) ≤ t then ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) else 0)
    refine Measurable.ite measurableSet_Ici ?_ measurable_const
    have hfloor : Measurable (fun t : ℝ ↦ (⌊t⌋₊ : ℝ)) :=
      measurable_from_top.comp Nat.measurable_floor
    exact Complex.continuous_ofReal.measurable.comp (measurable_id.sub hfloor)
  have hloc : LocallyIntegrableOn sawtoothTail (Set.Ioi 0) volume := by
    have hconst : LocallyIntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi 0) volume :=
      locallyIntegrableOn_const 1
    refine hconst.mono hmeas.aestronglyMeasurable ?_
    filter_upwards with t
    simpa using hnorm t
  have hmellin_eq : ∀ s : ℂ,
      ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
        mellin sawtoothTail (-s) := fun s ↦ by
    have hEq : Set.EqOn (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) • sawtoothTail t)
        ((Set.Ici (1 : ℝ)).indicator fun t ↦
          ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 0) := by
      intro t _
      dsimp only [sawtoothTail]
      by_cases h : (1 : ℝ) ≤ t
      · simp only [Set.indicator_of_mem (Set.mem_Ici.mpr h), h, ↓reduceIte, smul_eq_mul, mul_comm,
          neg_add']
      · have hnot : t ∉ Set.Ici (1 : ℝ) := fun ht ↦ h ht
        simp only [Set.indicator_of_notMem hnot, h, ↓reduceIte, smul_zero]
    rw [mellin, setIntegral_congr_fun measurableSet_Ioi hEq,
      setIntegral_indicator measurableSet_Ici,
      Set.inter_eq_right.mpr (Set.Ici_subset_Ioi.mpr zero_lt_one), integral_Ici_eq_integral_Ioi]
  intro s hs
  have hO_inf : sawtoothTail =O[atTop] fun t : ℝ ↦ t ^ (-(0 : ℝ)) :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ by simpa using hnorm t)
  have hO_zero :
      sawtoothTail =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-((-s.re - 1) : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hlt : ¬ (1 : ℝ) ≤ t := not_le.mpr ht.2
    simp [sawtoothTail, hlt]
  have hmellin : DifferentiableAt ℂ (fun z : ℂ ↦ mellin sawtoothTail (-z)) s :=
    (mellin_differentiableAt_of_isBigO_rpow (a := (0 : ℝ)) (b := -s.re - 1)
      hloc hO_inf (by simpa using hs) hO_zero
      (by simp only [neg_re]; linarith)).comp s differentiableAt_id.neg
  simp_rw [hmellin_eq]
  exact hmellin.differentiableWithinAt

private lemma integrableOn_sawtooth_mul_cpow {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (Set.Ioi (1 : ℝ)) := by
  have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-(s.re + 1))) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  refine hdom.mono' ?_ ?_
  · have hm : Measurable (fun t : ℝ ↦ ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (measurable_id.sub (measurable_from_top.comp Nat.measurable_floor))
    have hcpow : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (-(s + 1)))
        (volume.restrict (Set.Ioi (1 : ℝ))) := by
      refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
      exact (Complex.continuousAt_ofReal_cpow_const t (-(s + 1))
        (Or.inr (zero_lt_one.trans ht).ne')).continuousWithinAt
    exact hm.aestronglyMeasurable.mul hcpow
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht_pos.le)),
      Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    simp only [neg_re, add_re, one_re]
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht_pos.le _) (by linarith [Nat.lt_floor_add_one t])

private lemma integral_Ioi_one_cpow_eq {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s) = 1 / (s - 1) := by
  have hne : -s ≠ -1 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hd : ∀ x ∈ Set.Ici (1 : ℝ),
      HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (1 - s) / (1 - s)) ((x : ℂ) ^ (-s)) x := by
    intro x hx
    have hxpos : (0 : ℝ) < x := zero_lt_one.trans_le hx
    simpa only [show -s + 1 = 1 - s by ring] using hasDerivAt_ofReal_cpow_const' hxpos.ne' hne
  have hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-s)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one
  have ht : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (1 - s) / (1 - s)) atTop (𝓝 0) := by
    have hR0 : Tendsto (fun R : ℝ ↦ (R : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hre : (1 - s).re < 0 := by simp; linarith
      refine (tendsto_rpow_neg_atTop (neg_pos.mpr hre)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hR, neg_neg]
    simpa using hR0.div_const (1 - s)
  have heq := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint ht
  rw [heq]
  simp only [Complex.ofReal_one, Complex.one_cpow, zero_sub]
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hs
  have hs1' : 1 - s ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hs
  field_simp [hs1, hs1']
  ring

private lemma analyticOnNhd_zetaOne_aux :
    AnalyticOnNhd ℂ
      (fun s : ℂ ↦ s - s * (s - 1) *
        ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      {s : ℂ | 0 < s.re} := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const continuous_re)
  exact differentiable_id.differentiableOn.sub
    (((differentiable_id.mul (differentiable_id.sub_const 1)).differentiableOn).mul
      differentiableOn_sawtooth_integral)

private lemma zetaOne_aux_eq_mul_riemannZeta_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    s - s * (s - 1) *
      (∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) =
      (s - 1) * riemannZeta s := by
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hs
  have hO1 : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, (1 : ℂ)) =O[atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
    simp
  have hL1 : riemannZeta s =
      s * ∫ t in Set.Ioi (1 : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    have h := LSeries_eq_mul_integral (1 : ℕ → ℂ) (r := 1) zero_le_one hs
      (LSeriesSummable_one_iff.mpr hs) hO1
    rw [LSeries_one_eq_riemannZeta hs] at h
    rw [h]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp
  have ht_int : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-s)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one
  have hsub_eq : Set.EqOn (fun t : ℝ ↦ (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (fun t : ℝ ↦
        (t : ℂ) ^ (-s) - ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (Set.Ioi (1 : ℝ)) := by
    intro t ht
    dsimp only
    have ht_pos : 0 < t := zero_lt_one.trans ht
    have ht_ne : (t : ℂ) ≠ 0 := by exact_mod_cast ht_pos.ne'
    have hpow : (t : ℂ) ^ (-s) = (t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      rw [show (-s : ℂ) = 1 + -(s + 1) by ring, Complex.cpow_add _ _ ht_ne, Complex.cpow_one]
    rw [hpow, Complex.ofReal_sub, Complex.ofReal_natCast]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hsub_eq,
    integral_sub ht_int (integrableOn_sawtooth_mul_cpow (zero_lt_one.trans hs)),
    integral_Ioi_one_cpow_eq hs] at hL1
  rw [hL1]
  field_simp [hs1']

private lemma zetaOne_aux_eq_mul_riemannZeta_of_pos {s : ℂ} (hre : 0 < s.re) (him : 0 < s.im) :
    s - s * (s - 1) *
      (∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) =
      (s - 1) * riemannZeta s := by
  set Q : Set ℂ := {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im}
  have hQ_open : IsOpen Q :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_im)
  have hQ_pre : IsPreconnected Q :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have h1 : AnalyticOnNhd ℂ
      (fun z : ℂ ↦ z - z * (z - 1) *
        ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))) Q :=
    analyticOnNhd_zetaOne_aux.mono Set.inter_subset_left
  have h2 : AnalyticOnNhd ℂ (fun z : ℂ ↦ (z - 1) * riemannZeta z) Q := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hQ_open
    have hz1 : z ≠ 1 := fun h ↦ by
      have him_pos : 0 < z.im := hz.2
      rw [h] at him_pos
      simp at him_pos
    exact ((differentiableAt_id.sub (differentiableAt_const 1)).mul
      (differentiableAt_riemannZeta hz1)).differentiableWithinAt
  have hbase : ((2 : ℂ) + Complex.I) ∈ Q := by simp [Q]
  have heq : (fun z : ℂ ↦ z - z * (z - 1) *
      ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)))
      =ᶠ[𝓝 ((2 : ℂ) + Complex.I)] (fun z : ℂ ↦ (z - 1) * riemannZeta z) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : ((2 : ℂ) + Complex.I) ∈ {z : ℂ | 1 < z.re})] with z hz
    exact zetaOne_aux_eq_mul_riemannZeta_of_one_lt_re hz
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 hQ_pre hbase heq ⟨hre, him⟩

private lemma one_fourth_le_norm_zetaOne_aux_two_add (t : ℝ) :
    (1 / 4 : ℝ) ≤
      ‖((2 : ℂ) + (t : ℂ) * Complex.I) -
        ((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) - 1) *
          ∫ u in Set.Ioi (1 : ℝ), ((u - (⌊u⌋₊ : ℝ) : ℝ) : ℂ) *
            (u : ℂ) ^ (-(((2 : ℂ) + (t : ℂ) * Complex.I) + 1))‖ := by
  set c : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
  have hc_re : c.re = 2 := by simp [c]
  rw [zetaOne_aux_eq_mul_riemannZeta_of_one_lt_re (by rw [hc_re]; norm_num), norm_mul]
  have h1 : (1 : ℝ) ≤ ‖c - 1‖ := by
    have hre : (c - 1).re = 1 := by simp [c]; norm_num
    calc (1 : ℝ) = |(c - 1).re| := by rw [hre, abs_one]
      _ ≤ ‖c - 1‖ := Complex.abs_re_le_norm _
  have h2 : (1 / 4 : ℝ) ≤ ‖riemannZeta c‖ :=
    one_fourth_le_norm_riemannZeta_of_two_le_re (by rw [hc_re])
  nlinarith

private lemma norm_zetaOne_aux_le_of_re_ge {z : ℂ} (hz : (1 / 8 : ℝ) ≤ z.re) :
    ‖z - z * (z - 1) *
      ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))‖ ≤
      ‖z‖ + 8 * ‖z‖ * ‖z - 1‖ := by
  have hzpos : 0 < z.re := by linarith
  have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-(z.re + 1))) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hint :
      ‖∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))‖ ≤ 8 := by
    have h1 :
        ‖∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))‖ ≤
        ∫ t in Set.Ioi (1 : ℝ), ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))‖ :=
      norm_integral_le_integral_norm _
    have h2 :
        ∫ t in Set.Ioi (1 : ℝ), ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))‖ ≤
        ∫ t in Set.Ioi (1 : ℝ), t ^ (-(z.re + 1)) := by
      refine setIntegral_mono_on (integrableOn_sawtooth_mul_cpow hzpos).norm hdom
        measurableSet_Ioi fun t ht ↦ ?_
      have ht_pos : 0 < t := zero_lt_one.trans ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht_pos.le)),
        Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      simp only [neg_re, add_re, one_re]
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht_pos.le _)
        (by linarith [Nat.lt_floor_add_one t])
    have h3 : ∫ t in Set.Ioi (1 : ℝ), t ^ (-(z.re + 1)) = 1 / z.re := by
      rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
      rw [show -(z.re + 1) + 1 = -z.re by ring, Real.one_rpow, div_neg]
      ring
    have h4 : 1 / z.re ≤ 8 := by
      rw [div_le_iff₀ hzpos]
      linarith
    linarith
  calc ‖z - z * (z - 1) * ∫ t in Set.Ioi (1 : ℝ),
          ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))‖
      ≤ ‖z‖ + ‖z * (z - 1) * ∫ t in Set.Ioi (1 : ℝ),
          ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))‖ := norm_sub_le _ _
    _ = ‖z‖ + ‖z‖ * ‖z - 1‖ * ‖∫ t in Set.Ioi (1 : ℝ),
          ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ ‖z‖ + ‖z‖ * ‖z - 1‖ * 8 := by gcongr
    _ = ‖z‖ + 8 * ‖z‖ * ‖z - 1‖ := by ring

private lemma divisor_eq_analyticOrderNatAt {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U)
    {z : ℂ} (hz : z ∈ U) : MeromorphicOn.divisor f U z = (analyticOrderNatAt f z : ℤ) := by
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hz, analyticOrderNatAt]
  cases analyticOrderAt f z with
  | top => simp
  | coe n => simp

private lemma zeroCountOn_le_of_jensen {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ} (hr : 0 < r) (hrR : r < R)
    (hM : 1 ≤ M) (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hfc : f c ≠ 0)
    (hb : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) {S : Set ℂ} (hS : S ⊆ closedBall c r) :
    (Complex.zeroCountOn f S : ℝ) ≤ Real.log (M / ‖f c‖) / Real.log (R / r) := by
  have hR : 0 < R := hr.trans hrR
  have hf' : AnalyticOnNhd ℂ f (closedBall c |R|) := by rwa [abs_of_pos hR]
  have hJ := AnalyticOnNhd.sum_divisor_le (r := r) (R := R) (M := M)
    (by rwa [abs_of_pos hr]) (by rwa [abs_of_pos hr, abs_of_pos hR]) hM hf' hfc
    (by rwa [abs_of_pos hR])
  rw [abs_of_pos hr] at hJ
  set D := MeromorphicOn.divisor f (closedBall c r)
  have hfr : AnalyticOnNhd ℂ f (closedBall c r) := hf.mono (closedBall_subset_closedBall hrR.le)
  have hDfin : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall c r)
  set F := hDfin.toFinset
  set g : ℂ → ℕ := fun s ↦ analyticOrderNatAt f s
  have hsub : S ∩ Function.support g ⊆ (F : Set ℂ) := by
    intro s ⟨hsS, hs⟩
    simp only [Set.Finite.coe_toFinset, Function.mem_support, F]
    rw [divisor_eq_analyticOrderNatAt hfr (hS hsS)]
    exact_mod_cast hs
  have hfin : (S ∩ Function.support g).Finite := F.finite_toSet.subset hsub
  have h1 : Complex.zeroCountOn f S ≤ ∑ s ∈ F, g s := by
    unfold Complex.zeroCountOn
    rw [finsum_mem_eq_sum g hfin]
    exact Finset.sum_le_sum_of_subset fun x hx ↦ hsub (by simpa using hx)
  have h2 : (∑ᶠ u, D u) = ∑ u ∈ F, (g u : ℤ) := by
    rw [finsum_eq_sum_of_support_subset D (s := F) (by simp [F])]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huD : u ∈ Function.support D := by simpa [F] using hu
    exact divisor_eq_analyticOrderNatAt hfr (D.supportWithinDomain huD)
  have h3 : ((∑ᶠ u, D u : ℤ) : ℝ) = ((∑ s ∈ F, g s : ℕ) : ℝ) := by
    rw [h2]; push_cast; rfl
  calc (Complex.zeroCountOn f S : ℝ) ≤ ((∑ s ∈ F, g s : ℕ) : ℝ) := by exact_mod_cast h1
    _ = ((∑ᶠ u, D u : ℤ) : ℝ) := h3.symm
    _ ≤ _ := hJ

private lemma zeroCountOn_riemannZeta_eq_zetaOne_aux {S : Set ℂ}
    (hS : ∀ z ∈ S, 0 < z.re ∧ 0 < z.im) :
    Complex.zeroCountOn riemannZeta S =
      Complex.zeroCountOn
        (fun s : ℂ ↦ s - s * (s - 1) *
          ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) S := by
  let zetaOne : ℂ → ℂ := fun s : ℂ ↦ s - s * (s - 1) *
    ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))
  change Complex.zeroCountOn riemannZeta S = Complex.zeroCountOn zetaOne S
  unfold Complex.zeroCountOn
  refine finsum_congr fun z ↦ ?_
  by_cases hz : z ∈ S
  · simp only [hz, finsum_true]
    have hpos := hS z hz
    set Q : Set ℂ := {w : ℂ | 0 < w.re} ∩ {w : ℂ | 0 < w.im}
    have hQ_open : IsOpen Q :=
      (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_im)
    have hev : zetaOne =ᶠ[𝓝 z] fun w : ℂ ↦ (w - 1) * riemannZeta w := by
      filter_upwards [hQ_open.mem_nhds hpos] with w hw
      exact zetaOne_aux_eq_mul_riemannZeta_of_pos hw.1 hw.2
    have hord_eq : analyticOrderAt zetaOne z =
        analyticOrderAt (fun w : ℂ ↦ (w - 1) * riemannZeta w) z :=
      analyticOrderAt_congr hev
    have hz1 : z ≠ 1 := fun h ↦ by
      have him0 : z.im = 0 := by rw [h]; simp
      linarith [hpos.2]
    have han_sub : AnalyticAt ℂ (fun w : ℂ ↦ w - 1) z :=
      analyticAt_id.sub analyticAt_const
    have han_zeta : AnalyticAt ℂ riemannZeta z := by
      have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
        fun w hw ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt
      exact (hd.analyticOnNhd isOpen_compl_singleton) z hz1
    have hsub_ord : analyticOrderAt (fun w : ℂ ↦ w - 1) z = 0 :=
      han_sub.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hz1)
    have hmul : analyticOrderAt (fun w : ℂ ↦ (w - 1) * riemannZeta w) z =
        analyticOrderAt riemannZeta z := by
      change analyticOrderAt ((fun w : ℂ ↦ w - 1) * riemannZeta) z = _
      rw [analyticOrderAt_mul han_sub han_zeta, hsub_ord, zero_add]
    simp only [analyticOrderNatAt, hord_eq, hmul]
  · simp [hz]

private lemma local_rvm :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ,
      (Complex.zeroCountOn riemannZeta
        {z : ℂ | 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ (k : ℝ) < z.im ∧ z.im ≤ k + 1} : ℝ)
        ≤ A * Real.log (k + 3) := by
  let zetaOne : ℂ → ℂ := fun s : ℂ ↦ s - s * (s - 1) *
    ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))
  refine ⟨7 / Real.log ((15 / 8 : ℝ) / (7 / 4)), ?_, fun k ↦ ?_⟩
  · have hlog : 0 < Real.log ((15 / 8 : ℝ) / (7 / 4)) := Real.log_pos (by norm_num)
    positivity
  · set S : Set ℂ := {z : ℂ | 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ (k : ℝ) < z.im ∧ z.im ≤ (k : ℝ) + 1}
    set t : ℝ := (k : ℝ) + 1 / 2
    set c : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
    set M : ℝ := 50 * ((k : ℝ) + 3) ^ 2
    have hS_pos : ∀ z ∈ S, 0 < z.re ∧ 0 < z.im := fun z hz ↦
      ⟨by linarith [hz.1], lt_of_le_of_lt (Nat.cast_nonneg k) hz.2.2.1⟩
    have hS_ball : S ⊆ closedBall c (7 / 4) := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm]
      have hre : (z - c).re = z.re - 2 := by simp [c]
      have him : (z - c).im = z.im - t := by simp [c]
      have hsq : ‖z - c‖ ^ 2 ≤ (7 / 4 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
        have hre_le : (z.re - 2) * (z.re - 2) ≤ (3 / 2 : ℝ) * (3 / 2) := by
          nlinarith [hz.1, hz.2.1]
        have him_le : (z.im - t) * (z.im - t) ≤ (1 / 2 : ℝ) * (1 / 2) := by
          dsimp only [t]
          nlinarith [hz.2.2.1, hz.2.2.2]
        nlinarith
      nlinarith [norm_nonneg (z - c)]
    have hball_re : ∀ z ∈ closedBall c (15 / 8), (1 / 8 : ℝ) ≤ z.re := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      have hre : |z.re - 2| ≤ 15 / 8 := by
        have h := Complex.abs_re_le_norm (z - c)
        simpa [c] using h.trans hz
      linarith [(abs_le.mp hre).1]
    have han : AnalyticOnNhd ℂ zetaOne (closedBall c (15 / 8)) :=
      analyticOnNhd_zetaOne_aux.mono fun z hz ↦ by
        show 0 < z.re
        linarith [hball_re z hz]
    have hc_ge : (1 / 4 : ℝ) ≤ ‖zetaOne c‖ := one_fourth_le_norm_zetaOne_aux_two_add t
    have hc_ne : zetaOne c ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hc_ge; norm_num at hc_ge
    have hM1 : 1 ≤ M := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      dsimp only [M]
      nlinarith
    have hMb : ∀ z ∈ sphere c (15 / 8), ‖zetaOne z‖ ≤ M := by
      intro z hz
      have hz_cl : z ∈ closedBall c (15 / 8) := sphere_subset_closedBall hz
      have hdist : ‖z - c‖ = 15 / 8 := by simpa [mem_sphere, dist_eq_norm] using hz
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hc_norm : ‖c‖ ≤ (k : ℝ) + 5 / 2 := by
        have h := Complex.norm_le_abs_re_add_abs_im c
        have hre : c.re = 2 := by simp [c]
        have him : c.im = t := by simp [c]
        rw [hre, him, abs_of_nonneg (by norm_num), abs_of_nonneg (by positivity)] at h
        dsimp only [t] at h
        linarith
      have hz_norm : ‖z‖ ≤ 2 * ((k : ℝ) + 3) := by
        have htri : ‖z‖ ≤ ‖c‖ + ‖z - c‖ := by
          simpa [add_sub_cancel] using norm_add_le c (z - c)
        linarith
      have hz1_norm : ‖z - 1‖ ≤ 3 * ((k : ℝ) + 3) := by
        have htri : ‖z - 1‖ ≤ ‖z‖ + 1 := by
          simpa using norm_sub_le z (1 : ℂ)
        linarith
      have hbd := norm_zetaOne_aux_le_of_re_ge (hball_re z hz_cl)
      have hprod : 8 * ‖z‖ * ‖z - 1‖ ≤ 8 * (2 * ((k : ℝ) + 3)) * (3 * ((k : ℝ) + 3)) := by
        have h1 : 0 ≤ 8 * ‖z‖ := by positivity
        have h2 : 0 ≤ ‖z - 1‖ := norm_nonneg _
        nlinarith
      dsimp only [M]
      nlinarith
    have hJ := zeroCountOn_le_of_jensen (f := zetaOne) (c := c) (r := 7 / 4) (R := 15 / 8)
      (M := M) (by norm_num) (by norm_num) hM1 han hc_ne hMb hS_ball
    rw [← zeroCountOn_riemannZeta_eq_zetaOne_aux hS_pos] at hJ
    have hlog_bd : Real.log (M / ‖zetaOne c‖) ≤ 7 * Real.log ((k : ℝ) + 3) := by
      have hk3 : (3 : ℝ) ≤ (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv_pos : 0 < M / ‖zetaOne c‖ := div_pos (by linarith) (by linarith)
      have hratio : M / ‖zetaOne c‖ ≤ ((k : ℝ) + 3) ^ (7 : ℕ) := by
        have h1 : M / ‖zetaOne c‖ ≤ 4 * M := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        have h2 : (200 : ℝ) ≤ ((k : ℝ) + 3) ^ (5 : ℕ) := by
          calc (200 : ℝ) ≤ (3 : ℝ) ^ (5 : ℕ) := by norm_num
            _ ≤ ((k : ℝ) + 3) ^ (5 : ℕ) := by gcongr
        have h3 : 4 * M = 200 * ((k : ℝ) + 3) ^ (2 : ℕ) := by dsimp only [M]; ring
        have h4 : ((k : ℝ) + 3) ^ (5 : ℕ) * ((k : ℝ) + 3) ^ (2 : ℕ) =
            ((k : ℝ) + 3) ^ (7 : ℕ) := by ring
        nlinarith [sq_nonneg ((k : ℝ) + 3)]
      calc Real.log (M / ‖zetaOne c‖) ≤ Real.log (((k : ℝ) + 3) ^ (7 : ℕ)) :=
            Real.log_le_log hdiv_pos hratio
        _ = 7 * Real.log ((k : ℝ) + 3) := by rw [Real.log_pow]; norm_num
    have hlog_pos : 0 < Real.log ((15 / 8 : ℝ) / (7 / 4)) := Real.log_pos (by norm_num)
    calc (Complex.zeroCountOn riemannZeta S : ℝ)
        ≤ Real.log (M / ‖zetaOne c‖) / Real.log ((15 / 8 : ℝ) / (7 / 4)) := hJ
      _ ≤ (7 * Real.log ((k : ℝ) + 3)) / Real.log ((15 / 8 : ℝ) / (7 / 4)) := by gcongr
      _ = 7 / Real.log ((15 / 8 : ℝ) / (7 / 4)) * Real.log ((k : ℝ) + 3) := by ring

end LocalRvM

/- ### Section 2: Zero-counting bookkeeping, windows, and Type II estimates -/

section BookkeepingAndTypeII

open Complex

private lemma bx_bdd (σ a b : ℝ) :
    Bornology.IsBounded {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨|σ| + 1 + (|a| + |b|), fun z hz => ?_⟩
  simp only [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have e := Complex.norm_le_abs_re_add_abs_im z
  have e1 : |z.re| ≤ |σ| + 1 := abs_le.2 ⟨by linarith [neg_abs_le σ, abs_nonneg σ], by
    linarith [abs_nonneg σ]⟩
  have e2 : |z.im| ≤ |a| + |b| := abs_le.2 ⟨by linarith [neg_abs_le a, abs_nonneg b], by
    linarith [le_abs_self b, abs_nonneg a]⟩
  linarith

private lemma fin_supp {S : Set ℂ} (hS : Bornology.IsBounded S) :
    (S ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
  hS.finite_riemannZeta_zeros.subset fun z hz => ⟨hz.1, by
    by_contra hn; exact hz.2 (Complex.analyticOrderNatAt_eq_zero_of_ne_zero hn)⟩

private lemma zc_mono {S S' : Set ℂ} (h : S ⊆ S') (hS' : Bornology.IsBounded S') :
    Complex.zeroCountOn riemannZeta S ≤ Complex.zeroCountOn riemannZeta S' := by
  unfold Complex.zeroCountOn
  rw [finsum_mem_eq_sum _ (fin_supp (hS'.subset h)), finsum_mem_eq_sum _ (fin_supp hS')]
  apply Finset.sum_le_sum_of_subset
  intro z hz
  rw [Set.Finite.mem_toFinset] at hz ⊢
  exact ⟨h hz.1, hz.2⟩

private lemma exists_zero {S : Set ℂ} (h : Complex.zeroCountOn riemannZeta S ≠ 0) :
    ∃ ρ ∈ S, riemannZeta ρ = 0 := by
  by_contra hne
  push Not at hne
  exact h (Complex.zeroCountOn_eq_zero_of_forall_ne_zero hne)

private lemma zc_le_boxes {S : Set ℂ} {a b : ℝ} (ha : 0 ≤ a) (hS : Bornology.IsBounded S)
    (hSab : ∀ z ∈ S, a < z.im ∧ z.im ≤ b) :
    Complex.zeroCountOn riemannZeta S ≤ ∑ k ∈ Finset.Icc ⌊a⌋₊ ⌊b⌋₊,
      Complex.zeroCountOn riemannZeta (S ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) := by
  set B : ℕ → Set ℂ := fun k => S ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1} with hB
  set sp := Function.support (analyticOrderNatAt riemannZeta)
  set B' : ℕ → Set ℂ := fun k => B k ∩ sp with hB'
  have hcov : S ∩ sp ⊆ ⋃ k ∈ ((Finset.Icc ⌊a⌋₊ ⌊b⌋₊ : Finset ℕ) : Set ℕ), B' k := by
    intro z hz
    obtain ⟨h1, h2⟩ := hSab z hz.1
    have him : 0 < z.im := lt_of_le_of_lt ha h1
    have hc1 : 1 ≤ ⌈z.im⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 him).ne'
    have hcast : ((⌈z.im⌉₊ - 1 : ℕ) : ℝ) = (⌈z.im⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub hc1, Nat.cast_one]
    have hlt : ((⌈z.im⌉₊ - 1 : ℕ) : ℝ) < z.im := by
      rw [hcast]; linarith [Nat.ceil_lt_add_one him.le]
    have hle : z.im ≤ ((⌈z.im⌉₊ - 1 : ℕ) : ℝ) + 1 := by
      rw [hcast]; linarith [Nat.le_ceil z.im]
    refine Set.mem_iUnion₂.2 ⟨⌈z.im⌉₊ - 1, ?_, ⟨hz.1, hlt, hle⟩, hz.2⟩
    simp only [Finset.coe_Icc, Set.mem_Icc]
    constructor
    · have : (⌊a⌋₊ : ℝ) < ⌈z.im⌉₊ := by linarith [Nat.floor_le ha, Nat.le_ceil z.im]
      have : ⌊a⌋₊ < ⌈z.im⌉₊ := by exact_mod_cast this
      omega
    · exact Nat.le_floor (by linarith)
  have hU : ⋃ k ∈ ((Finset.Icc ⌊a⌋₊ ⌊b⌋₊ : Finset ℕ) : Set ℕ), B' k ⊆ S :=
    Set.iUnion₂_subset fun k _ => fun z hz => hz.1.1
  have hdisj : ((Finset.Icc ⌊a⌋₊ ⌊b⌋₊ : Finset ℕ) : Set ℕ).PairwiseDisjoint B' := by
    intro i _ j _ hij
    refine Set.disjoint_left.2 fun z hzi hzj => ?_
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith [hzi.1.2.2, hzj.1.2.1]
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith [hzj.1.2.2, hzi.1.2.1]
  calc Complex.zeroCountOn riemannZeta S = Complex.zeroCountOn riemannZeta (S ∩ sp) :=
        (finsum_mem_inter_support _ _).symm
    _ ≤ Complex.zeroCountOn riemannZeta
          (⋃ k ∈ ((Finset.Icc ⌊a⌋₊ ⌊b⌋₊ : Finset ℕ) : Set ℕ), B' k) :=
        zc_mono hcov (hS.subset hU)
    _ = ∑ k ∈ Finset.Icc ⌊a⌋₊ ⌊b⌋₊, Complex.zeroCountOn riemannZeta (B' k) := by
      unfold Complex.zeroCountOn
      rw [finsum_mem_biUnion hdisj (Finset.finite_toSet _)
        (fun k _ => (fin_supp hS).subset fun z hz => ⟨hz.1.1, hz.2⟩), finsum_mem_coe_finset]
    _ = ∑ k ∈ Finset.Icc ⌊a⌋₊ ⌊b⌋₊, Complex.zeroCountOn riemannZeta (B k) :=
      Finset.sum_congr rfl fun k _ => finsum_mem_inter_support _ _

private lemma band_occ {A : ℝ}
    (hA1 : ∀ k : ℕ, (Complex.zeroCountOn riemannZeta
      {z : ℂ | 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ (k : ℝ) < z.im ∧ z.im ≤ k + 1} : ℝ) ≤
        A * Real.log (k + 3))
    (hA : 0 < A) {σ T : ℝ} (hσ : 1 / 2 ≤ σ) (hT : 1 ≤ T) :
    (Complex.zeroCountOn riemannZeta
        {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} : ℝ) ≤
      A * Real.log (2 * T + 3) * ((Finset.Icc ⌊T⌋₊ ⌊2 * T⌋₊).filter (fun k : ℕ =>
        Complex.zeroCountOn riemannZeta ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} ∩
          {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) ≠ 0)).card := by
  have h1 := zc_le_boxes (S := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T})
    (a := T) (b := 2 * T) (by linarith) (bx_bdd _ _ _) (fun z hz => ⟨hz.2.2.1, hz.2.2.2⟩)
  rw [← Finset.sum_filter_ne_zero] at h1
  refine (Nat.cast_le.2 h1).trans ?_
  push_cast
  have hb : ∀ k ∈ (Finset.Icc ⌊T⌋₊ ⌊2 * T⌋₊).filter (fun k : ℕ =>
      Complex.zeroCountOn riemannZeta ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} ∩
        {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) ≠ 0),
      (Complex.zeroCountOn riemannZeta
        ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} ∩
          {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) : ℝ) ≤ A * Real.log (2 * T + 3) := by
    intro k hk
    have hkT : (k : ℝ) ≤ 2 * T := by
      have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).2
      exact (Nat.cast_le.2 this).trans (Nat.floor_le (by linarith))
    have hm : (Complex.zeroCountOn riemannZeta
        ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} ∩
          {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) : ℝ) ≤
        Complex.zeroCountOn riemannZeta
          {z : ℂ | 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ (k : ℝ) < z.im ∧ z.im ≤ k + 1} := by
      exact_mod_cast zc_mono
        (S := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} ∩
          {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1})
        (S' := {z : ℂ | 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ (k : ℝ) < z.im ∧ z.im ≤ k + 1})
        (fun z hz => ⟨le_trans hσ hz.1.1, hz.1.2.1, hz.2.1, hz.2.2⟩)
        (bx_bdd _ _ _)
    refine hm.trans ((hA1 k).trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hA.le
  refine (Finset.sum_le_sum hb).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]; ring

private lemma young4 {q a : ℝ} (hq : 0 < q) (ha : 0 ≤ a) :
    a ≤ q ^ 3 * a ^ 4 / 4 + 3 / (4 * q) := by
  have hu : 0 ≤ q * a := mul_nonneg hq.le ha
  have key : 4 * (q * a) ≤ (q * a) ^ 4 + 3 := by
    nlinarith [mul_nonneg (sq_nonneg (q * a - 1))
      (by positivity : 0 ≤ (q * a) ^ 2 + 2 * (q * a) + 3)]
  rw [show q ^ 3 * a ^ 4 / 4 + 3 / (4 * q) = ((q * a) ^ 4 + 3) / (4 * q) by field_simp]
  rw [le_div_iff₀ (by positivity)]
  nlinarith

private lemma sep_aux {γ : ℕ → ℝ} {k k' : ℕ} (hk : (k : ℝ) < γ k ∧ γ k ≤ k + 1)
    (hk' : (k' : ℝ) < γ k' ∧ γ k' ≤ k' + 1) (hne : k ≠ k') (hpar : k % 2 = k' % 2) :
    1 ≤ |γ k - γ k'| := by
  rcases (by omega : k + 2 ≤ k' ∨ k' + 2 ≤ k) with h | h
  · have : (k : ℝ) + 2 ≤ k' := by exact_mod_cast h
    rw [abs_sub_comm]; exact le_abs.2 (Or.inl (by linarith))
  · have : (k' : ℝ) + 2 ≤ k := by exact_mod_cast h
    exact le_abs.2 (Or.inl (by linarith))

private lemma sum_Ioc_split (h : ℕ → ℂ) (N : ℕ → ℕ) (hN : Monotone N) (J : ℕ) :
    ∑ n ∈ Finset.Ioc (N 0) (N J), h n =
      ∑ j ∈ Finset.range J, ∑ n ∈ Finset.Ioc (N j) (N (j + 1)), h n := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ← ih,
      Finset.sum_Ioc_consecutive _ (hN (Nat.zero_le _)) (hN (Nat.le_succ _))]

private lemma cont_dir (b : ℕ → ℂ) (N : ℕ) (s : ℝ → ℂ) (hs : Continuous s) :
    Continuous fun t => ∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (s t) :=
  continuous_finsetSum _ fun n hn => continuous_const.mul (hs.const_cpow (Or.inl (by
    have := (Finset.mem_Icc.1 hn).1; exact_mod_cast (by omega : n ≠ 0))))

private lemma cont_zeta_half : Continuous fun t : ℝ => riemannZeta (1 / 2 + Complex.I * t) := by
  rw [continuous_iff_continuousAt]; intro t
  have hne : (1 / 2 + Complex.I * t : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  exact ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => (1 / 2 + Complex.I * t : ℂ)) (x := t)
    (differentiableAt_riemannZeta hne).continuousAt
    (by fun_prop : Continuous fun t : ℝ => (1 / 2 + Complex.I * t : ℂ)).continuousAt

private lemma moll_le (K : ℕ) (t : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 K,
      ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖ ≤ K := by
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ Finset.Icc 1 K,
      ‖((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖ ≤ 1 := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega), Complex.norm_intCast]
    have hmu : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hre : (-(1 / 2 + Complex.I * t)).re = -(1 / 2) := by simp
    rw [hre]
    have h1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by norm_num)
    have h0 : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    calc |((ArithmeticFunction.moebius n : ℤ) : ℝ)| * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 * 1 :=
          mul_le_mul hmu h1 h0 zero_le_one
      _ = 1 := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  simp

private lemma adj (g : ℝ → ℝ) (hg : Continuous g) (c : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, ∫ t in c + k..c + k + 1, g t = ∫ t in c..c + n, g t := by
  have := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => c + k) (n := n)
    (f := g) (μ := MeasureTheory.volume) (fun k _ => hg.intervalIntegrable _ _)
  simpa [add_assoc] using this

private lemma window_cover {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t)
    (c : ℝ) (n m : ℕ) :
    ∑ i ∈ Finset.range n, ∫ t in c + i..c + i + m, g t ≤ m * ∫ t in c..c + m + n, g t := by
  have h1 : ∀ i : ℕ, ∫ t in c + i..c + i + m, g t =
      ∑ j ∈ Finset.range m, ∫ t in (c + j) + i..(c + j) + i + 1, g t := by
    intro i
    rw [← adj g hg (c + i) m]
    refine Finset.sum_congr rfl fun j _ => by ring_nf
  simp_rw [h1]
  rw [Finset.sum_comm]
  calc ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range n, ∫ t in c + j + i..c + j + i + 1, g t
      = ∑ j ∈ Finset.range m, ∫ t in c + j..c + j + n, g t :=
        Finset.sum_congr rfl fun j _ => adj g hg (c + j) n
    _ ≤ ∑ j ∈ Finset.range m, ∫ t in c..c + m + n, g t := by
        refine Finset.sum_le_sum fun j hj => ?_
        have : (j : ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.1 hj
        exact intervalIntegral.integral_mono_interval
          (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
          (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by linarith)
          (Filter.Eventually.of_forall fun t => hg0 t) (hg.intervalIntegrable _ _)
    _ = m * ∫ t in c..c + m + n, g t := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma typeII_count {C₃ W m e : ℝ} (hC3 : 0 < C₃) (hW : 0 ≤ W) (hm : 0 < m) (he : 0 ≤ e)
    {g h : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t) (hh : Continuous h)
    (hamgm : ∀ t, h t ≤ m * g t + e)
    (S : Finset ℕ) (γ : ℕ → ℝ) (L₁ : ℝ) (L : ℕ) (hL : L₁ ≤ L)
    (hsm : C₃ * W * (2 * L₁ * e) ≤ 1 / 4)
    (K0 n : ℕ) (hS : ∀ k ∈ S, K0 ≤ k ∧ k < K0 + n)
    (hγ : ∀ k ∈ S, (k : ℝ) < γ k ∧ γ k ≤ k + 1 ∧ 0 ≤ Real.log (γ k) ∧ Real.log (γ k) ≤ L₁)
    (hdet : ∀ k ∈ S,
      1 / 2 ≤ C₃ * W * ∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)), h t) :
    (S.card : ℝ) ≤ 4 * C₃ * W * m * (((2 * L + 1 : ℕ) : ℝ) *
      ∫ t in ((K0 : ℝ) - L)..((K0 : ℝ) - L + ((2 * L + 1 : ℕ) : ℝ) + n), g t) := by
  set m' : ℕ := 2 * L + 1 with hm'
  have hm'c : (m' : ℝ) = 2 * L + 1 := by simp [m']
  set f : ℕ → ℝ := fun k => ∫ t in ((k : ℝ) - L)..((k : ℝ) - L + m'), g t
  have hf0 : ∀ k, 0 ≤ f k := fun k => intervalIntegral.integral_nonneg
    (le_add_of_nonneg_right (Nat.cast_nonneg _)) (fun t _ => hg0 t)
  have hCW : 0 ≤ C₃ * W := mul_nonneg hC3.le hW
  have hk : ∀ k ∈ S, 1 / 4 ≤ C₃ * W * m * f k := by
    intro k hkS
    obtain ⟨g1, g2, g3, g4⟩ := hγ k hkS
    have hwin_le : γ k - Real.log (γ k) ≤ γ k + Real.log (γ k) := by linarith
    have hwin : ∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)), g t ≤ f k :=
      intervalIntegral.integral_mono_interval (by linarith) hwin_le (by rw [hm'c]; linarith)
        (Filter.Eventually.of_forall fun t => hg0 t) (hg.intervalIntegrable _ _)
    have hI : ∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)), h t ≤
        m * f k + 2 * L₁ * e := by
      calc ∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)), h t
          ≤ ∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)), (m * g t + e) :=
            intervalIntegral.integral_mono_on hwin_le (hh.intervalIntegrable _ _)
              (((continuous_const.mul hg).add continuous_const).intervalIntegrable _ _)
              fun t _ => hamgm t
        _ = m * (∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)), g t) +
              2 * Real.log (γ k) * e := by
            rw [intervalIntegral.integral_add (f := fun t => m * g t) (g := fun _ => e)
              ((continuous_const.mul hg).intervalIntegrable _ _)
              intervalIntegrable_const, intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ m * f k + 2 * L₁ * e :=
            add_le_add (mul_le_mul_of_nonneg_left hwin hm.le)
              (mul_le_mul_of_nonneg_right (show 2 * Real.log (γ k) ≤ 2 * L₁ by linarith) he)
    have h2 := mul_le_mul_of_nonneg_left hI hCW
    have e' : C₃ * W * (m * f k + 2 * L₁ * e) =
        C₃ * W * m * f k + C₃ * W * (2 * L₁ * e) := by ring
    linarith [hdet k hkS]
  have hsum : (S.card : ℝ) * (1 / 4) ≤ C₃ * W * m * ∑ k ∈ S, f k := by
    rw [Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun k hkS => by simpa using hk k hkS
  have hsub : ∑ k ∈ S, f k ≤ ∑ i ∈ Finset.range n, f (K0 + i) := by
    calc ∑ k ∈ S, f k ≤ ∑ k ∈ Finset.Ico K0 (K0 + n), f k :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Finset.mem_Ico.2 (hS k hk))
            (fun k _ _ => hf0 k)
      _ = _ := by rw [Finset.sum_Ico_eq_sum_range]; simp
  have hfi : ∀ i, f (K0 + i) = ∫ t in ((K0 : ℝ) - L) + i..((K0 : ℝ) - L) + i + m', g t := by
    intro i; simp only [f]; push_cast; ring_nf
  rw [Finset.sum_congr rfl (fun i _ => hfi i)] at hsub
  have hwc := window_cover hg hg0 ((K0 : ℝ) - L) n m'
  have hCWm : 0 ≤ C₃ * W * m := mul_nonneg hCW hm.le
  have := mul_le_mul_of_nonneg_left (hsub.trans hwc) hCWm
  linarith

private lemma one_le_log {T : ℝ} (hT : 3 ≤ T) : 1 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9; linarith

private lemma log_le_two_fifths {T : ℝ} (hT : 25 ≤ T) : Real.log T ≤ 2 * T / 5 := by
  have h1 := Real.log_le_rpow_div (x := T) (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
  have hs : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) = T := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hs5 : 5 ≤ T ^ (1 / 2 : ℝ) := by
    have : (25 : ℝ) ^ (1 / 2 : ℝ) = 5 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← this]; exact Real.rpow_le_rpow (by norm_num) hT (by norm_num)
  have h1' : Real.log T ≤ 2 * T ^ (1 / 2 : ℝ) := by
    linarith [h1, show T ^ (1 / 2 : ℝ) / (1 / 2) = 2 * T ^ (1 / 2 : ℝ) by ring]
  nlinarith

private lemma log_pow_le {T δ : ℝ} (hT : 1 ≤ T) (hδ : 0 < δ) (p : ℕ) (hp : 0 < p) :
    Real.log T ^ p ≤ (p / δ) ^ p * T ^ δ := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h := Real.log_le_rpow_div (x := T) (by linarith) (by positivity : 0 < δ / p)
  have h0 : 0 ≤ Real.log T := Real.log_nonneg hT
  calc Real.log T ^ p ≤ (T ^ (δ / p) / (δ / p)) ^ p := pow_le_pow_left₀ h0 h p
    _ = (p / δ) ^ p * T ^ δ := by
      rw [div_pow, ← Real.rpow_natCast (T ^ (δ / p)), ← Real.rpow_mul (by linarith)]
      have : δ / p * (p : ℝ) = δ := by field_simp
      rw [this, div_pow, div_pow]; field_simp

private lemma natlog_le {Z : ℕ} (hZ : 1 ≤ Z) : ((Nat.log 2 Z : ℕ) : ℝ) ≤ 2 * Real.log Z := by
  have h1 : (2 : ℝ) ^ (Nat.log 2 Z) ≤ Z := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h3 := Real.log_two_gt_d9
  have h0 : (0 : ℝ) ≤ Nat.log 2 Z := Nat.cast_nonneg _
  nlinarith

private lemma le_sq_of {T x : ℝ} (hT : 25 ≤ T) (hx : x ≤ 4 * T + 2) : x ≤ T ^ 2 := by nlinarith

private lemma ev_log {a : ℝ} (ha : 0 < a) (K : ℝ) :
    ∀ᶠ T in Filter.atTop, K * Real.log T ≤ T ^ a := by
  have h := (isLittleO_log_rpow_atTop ha).bound (show (0 : ℝ) < 1 / (|K| + 1) by positivity)
  filter_upwards [h, Filter.eventually_ge_atTop 1] with T hT hT1
  have hl : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hp : 0 ≤ T ^ a := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg hp] at hT
  have hK : K * Real.log T ≤ |K| * Real.log T := mul_le_mul_of_nonneg_right (le_abs_self K) hl
  have h2 : |K| * Real.log T ≤ |K| * (1 / (|K| + 1) * T ^ a) :=
    mul_le_mul_of_nonneg_left hT (abs_nonneg K)
  have h3 : |K| * (1 / (|K| + 1) * T ^ a) ≤ T ^ a := by
    rw [← mul_assoc, mul_one_div]
    have : |K| / (|K| + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc |K| / (|K| + 1) * T ^ a ≤ 1 * T ^ a := mul_le_mul_of_nonneg_right this hp
      _ = T ^ a := one_mul _
  linarith

private lemma typeII_moment {C₂ C₃ W T : ℝ} (hC₂ : 0 < C₂) (hC3 : 0 < C₃) (hW : 0 < W)
    (hT : 25 ≤ T)
    (hC2 : ∫ t in (0 : ℝ)..3 * T, ‖riemannZeta (1 / 2 + Complex.I * t)‖ ^ 4 ≤
      C₂ * (3 * T) * Real.log (3 * T) ^ 4)
    (Xn : ℕ) (hXn : 1 ≤ Xn) (S : Finset ℕ) (γ : ℕ → ℝ)
    (hS : ∀ k ∈ S, ⌊T⌋₊ ≤ k ∧ k ≤ ⌊2 * T⌋₊)
    (hγ : ∀ k ∈ S, (k : ℝ) < γ k ∧ γ k ≤ k + 1 ∧ T < γ k ∧ γ k ≤ 2 * T)
    (hdet : ∀ k ∈ S, 1 / 2 ≤ C₃ * W *
      ∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)),
        ‖riemannZeta (1 / 2 + Complex.I * t) * ∑ n ∈ Finset.Icc 1 Xn,
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖) :
    (S.card : ℝ) ≤ 2 ^ 20 * C₂ * C₃ ^ 4 * Real.log T ^ 8 * (T * W ^ 4 * (Xn : ℝ) ^ 4) := by
  set ℓ := Real.log T with hℓ
  have hT0 : 0 < T := by linarith
  have hℓ1 : 1 ≤ ℓ := one_le_log (by linarith)
  have hℓT : ℓ ≤ 2 * T / 5 := log_le_two_fifths hT
  have hXn' : (1 : ℝ) ≤ Xn := by exact_mod_cast hXn
  set Zt : ℝ → ℂ := fun t => riemannZeta (1 / 2 + Complex.I * t) with hZt
  set M : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc 1 Xn,
    ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t)) with hM
  have hZc : Continuous Zt := cont_zeta_half
  have hMc : Continuous M := cont_dir _ Xn _ (by fun_prop)
  set g : ℝ → ℝ := fun t => ‖Zt t‖ ^ 4 with hg
  set h : ℝ → ℝ := fun t => ‖Zt t * M t‖ with hh
  have hgc : Continuous g := hZc.norm.pow 4
  have hg0 : ∀ t, 0 ≤ g t := fun t => by simp only [g]; positivity
  have hhc : Continuous h := (hZc.mul hMc).norm
  set L₁ := 2 * ℓ with hL₁
  have hL₁0 : 0 < L₁ := by linarith
  set q := 6 * C₃ * W * L₁ * Xn with hq
  have hq0 : 0 < q := by positivity
  set m := (Xn : ℝ) * q ^ 3 / 4 with hm
  have hm0 : 0 < m := by positivity
  set e := 3 * (Xn : ℝ) / (4 * q) with he
  have he0 : 0 ≤ e := by positivity
  have hamgm : ∀ t, h t ≤ m * g t + e := fun t => by
    have h1 : h t ≤ Xn * ‖Zt t‖ := by
      simp only [h]
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (moll_le Xn t) (norm_nonneg _)
    have h2 := young4 hq0 (norm_nonneg (Zt t))
    calc h t ≤ Xn * ‖Zt t‖ := h1
      _ ≤ Xn * (q ^ 3 * ‖Zt t‖ ^ 4 / 4 + 3 / (4 * q)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = m * g t + e := by simp only [m, g, e]; ring
  have hsm : C₃ * W * (2 * L₁ * e) ≤ 1 / 4 := by
    have hXn0 : (Xn : ℝ) ≠ 0 := by positivity
    have hC30 : C₃ ≠ 0 := hC3.ne'
    have hW0 : W ≠ 0 := hW.ne'
    have hL0 : L₁ ≠ 0 := hL₁0.ne'
    have : C₃ * W * (2 * L₁ * e) = 1 / 4 := by
      simp only [e, q]; field_simp; ring
    linarith
  set K0 := ⌊T⌋₊ with hK0
  set K1 := ⌊2 * T⌋₊ with hK1
  have hK0T : (K0 : ℝ) ≤ T := Nat.floor_le hT0.le
  have hK0l : T - 1 < K0 := by have := Nat.lt_floor_add_one T; linarith
  have hK1T : (K1 : ℝ) ≤ 2 * T := Nat.floor_le (by linarith)
  have hK01' : K0 ≤ K1 := Nat.floor_le_floor (by linarith)
  have hII := typeII_count hC3 hW.le hm0 he0 hgc hg0 hhc hamgm S γ L₁ ⌈L₁⌉₊ (Nat.le_ceil _) hsm
    K0 (K1 + 1 - K0) (fun k hk => by have := hS k hk; omega)
    (fun k hk => by
      obtain ⟨c1, c2, c3, c4⟩ := hγ k hk
      refine ⟨c1, c2, Real.log_nonneg (by linarith), ?_⟩
      have h1 : γ k ≤ T ^ 2 := le_sq_of hT (by linarith)
      have h2 := Real.log_le_log (by linarith) h1
      rw [Real.log_pow] at h2; push_cast at h2; exact h2)
    hdet
  set L' := ⌈L₁⌉₊ with hL'
  have hL'1 : (L' : ℝ) < L₁ + 1 := Nat.ceil_lt_add_one (by linarith)
  have hL'0 : (0 : ℝ) ≤ L' := Nat.cast_nonneg _
  have hncast : ((K1 + 1 - K0 : ℕ) : ℝ) = K1 + 1 - K0 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hm'cast : ((2 * L' + 1 : ℕ) : ℝ) = 2 * L' + 1 := by push_cast; ring
  rw [hncast, hm'cast] at hII
  have hint1 : ∫ t in ((K0 : ℝ) - L')..((K0 : ℝ) - L' + (2 * L' + 1) + (K1 + 1 - K0)), g t ≤
      ∫ t in (0 : ℝ)..3 * T, g t :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun t => hg0 t) (hgc.intervalIntegrable _ _)
  have hlog3 : Real.log (3 * T) ≤ 2 * ℓ := by
    have h1 : 3 * T ≤ T ^ 2 := le_sq_of hT (by linarith)
    have := Real.log_le_log (by linarith) h1; rw [Real.log_pow] at this; push_cast at this
    exact this
  have hlog30 : 0 ≤ Real.log (3 * T) := Real.log_nonneg (by linarith)
  have hgI : ∫ t in (0 : ℝ)..3 * T, g t ≤ C₂ * (3 * T) * (2 * ℓ) ^ 4 :=
    hC2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog30 hlog3 4) (by positivity))
  have hint0 : 0 ≤ ∫ t in ((K0 : ℝ) - L')..((K0 : ℝ) - L' + (2 * L' + 1) + (K1 + 1 - K0)), g t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => hg0 t)
  have hL'7 : 2 * (L' : ℝ) + 1 ≤ 7 * ℓ := by linarith
  have hfac : 4 * C₃ * W * m = 1728 * C₃ ^ 4 * W ^ 4 * ℓ ^ 3 * (Xn : ℝ) ^ 4 := by
    simp only [m, q, L₁]; ring
  have step : (2 * (L' : ℝ) + 1) *
      ∫ t in ((K0 : ℝ) - L')..((K0 : ℝ) - L' + (2 * L' + 1) + (K1 + 1 - K0)), g t ≤
      (7 * ℓ) * (C₂ * (3 * T) * (2 * ℓ) ^ 4) :=
    mul_le_mul hL'7 (hint1.trans hgI) hint0 (by positivity)
  calc (S.card : ℝ) ≤ 4 * C₃ * W * m * ((2 * (L' : ℝ) + 1) *
        ∫ t in ((K0 : ℝ) - L')..((K0 : ℝ) - L' + (2 * L' + 1) + (K1 + 1 - K0)), g t) := hII
    _ ≤ 4 * C₃ * W * m * ((7 * ℓ) * (C₂ * (3 * T) * (2 * ℓ) ^ 4)) :=
        mul_le_mul_of_nonneg_left step (by positivity)
    _ = 580608 * C₂ * C₃ ^ 4 * ℓ ^ 8 * (T * W ^ 4 * (Xn : ℝ) ^ 4) := by rw [hfac]; ring
    _ ≤ 2 ^ 20 * C₂ * C₃ ^ 4 * ℓ ^ 8 * (T * W ^ 4 * (Xn : ℝ) ^ 4) := by gcongr; norm_num

private lemma typeII_weyl_empty {C₃ C₄ W T : ℝ} (hC₃ : 0 < C₃) (hC₄ : 0 < C₄) (hW : 0 ≤ W)
    (hT : 25 ≤ T)
    (hWeyl : ∀ t : ℝ, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      C₄ * (|t| + 2) ^ (1 / 6 : ℝ) * Real.log (|t| + 2))
    (Xn : ℕ) (S : Finset ℕ) (γ : ℕ → ℝ)
    (hγ : ∀ k ∈ S, T < γ k ∧ γ k ≤ 2 * T)
    (hdet : ∀ k ∈ S, 1 / 2 ≤ C₃ * W *
      ∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)),
        ‖riemannZeta (1 / 2 + Complex.I * t) * ∑ n ∈ Finset.Icc 1 Xn,
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖)
    (hsmall : 8 * (4 : ℝ) ^ (1 / 6 : ℝ) * C₃ * C₄ * W * (Xn : ℝ) *
        T ^ (1 / 6 : ℝ) * Real.log T ^ 2 < 1 / 2) :
    S = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro k hk
  obtain ⟨hγ1, hγ2⟩ := hγ k hk
  have hT0 : 0 < T := by linarith
  have hℓ0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hlogγ0 : 0 ≤ Real.log (γ k) := Real.log_nonneg (by linarith)
  have hlogγ2 : Real.log (γ k) ≤ 2 * Real.log T := by
    have h1 : γ k ≤ T ^ 2 := le_sq_of hT (by linarith)
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_pow] at h2; push_cast at h2; exact h2
  have hlogγT : Real.log (γ k) ≤ T := by
    have := log_le_two_fifths hT
    linarith
  have hlog4T : Real.log (4 * T) ≤ 2 * Real.log T := by
    have h1 : 4 * T ≤ T ^ 2 := le_sq_of hT (by linarith)
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_pow] at h2; push_cast at h2; exact h2
  have hwin : γ k - Real.log (γ k) ≤ γ k + Real.log (γ k) := by linarith
  set B : ℝ := C₄ * (4 * T) ^ (1 / 6 : ℝ) * (2 * Real.log T) * (Xn : ℝ)
  have hB0 : 0 ≤ B := by positivity
  have hcont : Continuous fun t : ℝ =>
      ‖riemannZeta (1 / 2 + Complex.I * t) * ∑ n ∈ Finset.Icc 1 Xn,
        ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖ :=
    (cont_zeta_half.mul (cont_dir _ Xn _ (by fun_prop))).norm
  have hpt : ∀ t ∈ Set.Icc (γ k - Real.log (γ k)) (γ k + Real.log (γ k)),
      ‖riemannZeta (1 / 2 + Complex.I * t) * ∑ n ∈ Finset.Icc 1 Xn,
        ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖ ≤ B := by
    intro t ht
    rw [norm_mul]
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have ht3 : t ≤ 3 * T := by linarith [ht.2]
    have habs : |t| + 2 ≤ 4 * T := by rw [abs_of_nonneg ht0]; linarith
    have hzeta : ‖riemannZeta (1 / 2 + Complex.I * t)‖ ≤
        C₄ * (4 * T) ^ (1 / 6 : ℝ) * (2 * Real.log T) := by
      have hcomm : (1 / 2 : ℂ) + Complex.I * (t : ℂ) = (1 / 2 : ℂ) + (t : ℂ) * Complex.I := by ring
      rw [hcomm]
      refine (hWeyl t).trans ?_
      have h1 : (|t| + 2) ^ (1 / 6 : ℝ) ≤ (4 * T) ^ (1 / 6 : ℝ) :=
        Real.rpow_le_rpow (by positivity) habs (by norm_num)
      have h2 : Real.log (|t| + 2) ≤ Real.log (4 * T) :=
        Real.log_le_log (by positivity) habs
      have hlog_pos : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
      have h3 : Real.log (|t| + 2) ≤ 2 * Real.log T := h2.trans hlog4T
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hC₄.le) h3 hlog_pos (by positivity)
    exact mul_le_mul hzeta (moll_le Xn t) (norm_nonneg _) (by positivity)
  have hint : ∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)),
      ‖riemannZeta (1 / 2 + Complex.I * t) * ∑ n ∈ Finset.Icc 1 Xn,
        ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖ ≤
      4 * Real.log T * B := by
    calc ∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)),
          ‖riemannZeta (1 / 2 + Complex.I * t) * ∑ n ∈ Finset.Icc 1 Xn,
            ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖
        ≤ ∫ _t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)), B :=
          intervalIntegral.integral_mono_on hwin (hcont.intervalIntegrable _ _)
            intervalIntegrable_const hpt
      _ = (2 * Real.log (γ k)) * B := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ (4 * Real.log T) * B :=
          mul_le_mul_of_nonneg_right (by linarith) hB0
  have h4T : (4 * T) ^ (1 / 6 : ℝ) = (4 : ℝ) ^ (1 / 6 : ℝ) * T ^ (1 / 6 : ℝ) :=
    Real.mul_rpow (by norm_num) hT0.le
  have hle := (hdet k hk).trans (mul_le_mul_of_nonneg_left hint (mul_nonneg hC₃.le hW))
  have heq : C₃ * W * (4 * Real.log T * B) =
      8 * (4 : ℝ) ^ (1 / 6 : ℝ) * C₃ * C₄ * W * (Xn : ℝ) * T ^ (1 / 6 : ℝ) * Real.log T ^ 2 := by
    simp only [B, h4T]; ring
  linarith

end BookkeepingAndTypeII

/- ### Section 3: Subpolynomial divisor bounds and Dirichlet polynomial powering -/

section DivisorAndPower

open Complex Finset Filter
open scoped BigOperators

private lemma exponent_succ_le_const_mul_two_rpow (eps : ℝ) (heps : 0 < eps) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ a : ℕ,
      ((a + 1 : ℕ) : ℝ) ≤ K * (2 : ℝ) ^ (eps * (a : ℝ)) := by
  let c : ℝ := eps * Real.log 2
  have hc : 0 < c := mul_pos heps (Real.log_pos one_lt_two)
  refine ⟨c⁻¹ + 1, by have : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le; linarith, ?_⟩
  intro a
  have hca : 0 ≤ c * (a : ℝ) := mul_nonneg hc.le (Nat.cast_nonneg a)
  have hmul : c * (a : ℝ) ≤ Real.exp (c * (a : ℝ)) :=
    le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
  have ha : (a : ℝ) ≤ c⁻¹ * Real.exp (c * (a : ℝ)) := by
    rw [inv_mul_eq_div, le_div_iff₀ hc]
    simpa [mul_comm] using hmul
  have hone : (1 : ℝ) ≤ Real.exp (c * (a : ℝ)) := Real.one_le_exp hca
  have hsum : (a : ℝ) + 1 ≤ (c⁻¹ + 1) * Real.exp (c * (a : ℝ)) := by nlinarith
  calc
    ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 := by norm_num
    _ ≤ (c⁻¹ + 1) * Real.exp (c * (a : ℝ)) := hsum
    _ = (c⁻¹ + 1) * (2 : ℝ) ^ (eps * (a : ℝ)) := by
      congr 1
      rw [Real.rpow_def_of_pos zero_lt_two]
      congr 1
      dsimp [c]
      ring

private lemma exponent_succ_le_large_prime_rpow (eps : ℝ) (p a : ℕ)
    (hlarge : (2 : ℝ) ≤ (p : ℝ) ^ eps) :
    ((a + 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ (eps * (a : ℝ)) := by
  have htwo : ((a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := by
    have h := one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) a
    norm_num at h
    simpa [add_comm] using h
  calc
    ((a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := htwo
    _ ≤ ((p : ℝ) ^ eps) ^ a := by gcongr
    _ = (p : ℝ) ^ (eps * (a : ℝ)) := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p) eps a]

private lemma divisor_count_bound (eps : ℝ) (heps : 0 < eps) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ eps := by
  obtain ⟨K, hK, hsmall⟩ := exponent_succ_le_const_mul_two_rpow eps heps
  have htendsto :
      Filter.Tendsto (fun p : ℕ => (p : ℝ) ^ eps) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop heps).comp tendsto_natCast_atTop_atTop
  have hevent : ∀ᶠ p : ℕ in Filter.atTop, (2 : ℝ) ≤ (p : ℝ) ^ eps :=
    htendsto.eventually (eventually_ge_atTop 2)
  obtain ⟨B, hB⟩ := eventually_atTop.1 hevent
  refine ⟨K ^ B, pow_pos (lt_of_lt_of_le zero_lt_one hK) B, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  let smallFactors := n.primeFactors.filter (fun p => p < B)
  have hsmall_card : smallFactors.card ≤ B := by
    have hsubset : smallFactors ⊆ Finset.range B := fun p hp =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa using Finset.card_le_card hsubset
  have hKpow : K ^ smallFactors.card ≤ K ^ B := pow_le_pow_right₀ (by linarith) hsmall_card
  have hfactor (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p : ℝ) + 1 ≤
        (if p < B then K else 1) * (p : ℝ) ^ (eps * (n.factorization p : ℝ)) := by
    have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp
    split_ifs with hpB
    · have hpTwo : (2 : ℝ) ≤ p := by exact_mod_cast hpPrime.two_le
      have hexp : 0 ≤ eps * (n.factorization p : ℝ) := mul_nonneg heps.le (Nat.cast_nonneg _)
      have hs' : (n.factorization p : ℝ) + 1 ≤ K * (2 : ℝ) ^ (eps * (n.factorization p : ℝ)) := by
        simpa using hsmall (n.factorization p)
      exact hs'.trans <| mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by norm_num) hpTwo hexp) (by linarith)
    · simpa using exponent_succ_le_large_prime_rpow eps p (n.factorization p)
        (hB p (Nat.le_of_not_gt hpB))
  have hprimeProduct :
      (∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1)) ≤
        K ^ smallFactors.card * (n : ℝ) ^ eps := by
    calc
      (∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1)) ≤
          ∏ p ∈ n.primeFactors,
            ((if p < B then K else 1) * (p : ℝ) ^ (eps * (n.factorization p : ℝ))) :=
        Finset.prod_le_prod (fun _ _ => by positivity) hfactor
      _ = (∏ p ∈ n.primeFactors, (if p < B then K else 1)) *
          ∏ p ∈ n.primeFactors, (p : ℝ) ^ (eps * (n.factorization p : ℝ)) :=
        Finset.prod_mul_distrib
      _ = K ^ smallFactors.card * (n : ℝ) ^ eps := by
        congr 1
        · rw [Finset.prod_ite]; simp [smallFactors]
        · have hreconstruct : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
            simpa [Nat.prod_factorization_eq_prod_primeFactors] using
              Nat.prod_factorization_pow_eq_self hn0
          calc
            (∏ p ∈ n.primeFactors, (p : ℝ) ^ (eps * (n.factorization p : ℝ))) =
                ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ eps := by
              apply Finset.prod_congr rfl
              intro p _hp
              rw [mul_comm, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
            _ = (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) ^ eps := by
              rw [Real.finsetProd_rpow]
              intro p _hp; positivity
            _ = (n : ℝ) ^ eps := by
              have hreconstructReal :
                  (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = (n : ℝ) := by
                exact_mod_cast hreconstruct
              rw [hreconstructReal]
  rw [Nat.card_divisors hn0]
  push_cast
  exact hprimeProduct.trans <| mul_le_mul_of_nonneg_right hKpow (Real.rpow_nonneg (by positivity) _)

private lemma factorization_count_bound (k : ℕ) (eps : ℝ) (heps : 0 < eps) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
      (((Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc 1 m)).filter
        (fun p => (∏ x : Fin k, p x) = m)).card : ℝ) ≤ C * (m : ℝ) ^ eps := by
  let delta : ℝ := eps / (k + 1 : ℕ)
  have hkOnePos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hdelta : 0 < delta := div_pos heps hkOnePos
  obtain ⟨C, hC, hDivisor⟩ := divisor_count_bound delta hdelta
  refine ⟨C ^ k, pow_pos hC k, ?_⟩
  intro m hm
  let tuples :=
    (Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc 1 m)).filter
      (fun p => (∏ x : Fin k, p x) = m)
  have htupleSubset : tuples ⊆ Fintype.piFinset (fun (_ : Fin k) => m.divisors) := by
    intro p hp
    have hpProduct := (Finset.mem_filter.mp hp).2
    rw [Fintype.mem_piFinset]
    intro i
    rw [Nat.mem_divisors]
    refine ⟨?_, Nat.ne_of_gt hm⟩
    have hi : p i ∣ ∏ j : Fin k, p j := dvd_prod_of_mem (fun j => p j) (Finset.mem_univ i)
    simpa [hpProduct] using hi
  have hcardNat : tuples.card ≤ m.divisors.card ^ k :=
    (Finset.card_le_card htupleSubset).trans_eq (Fintype.card_piFinset_const m.divisors k)
  have hcardReal : (tuples.card : ℝ) ≤ (m.divisors.card : ℝ) ^ k := by exact_mod_cast hcardNat
  have hdivisorReal : (m.divisors.card : ℝ) ≤ C * (m : ℝ) ^ delta := hDivisor m hm
  have hdeltaK : delta * (k : ℝ) ≤ eps := by
    have hkLe : (k : ℝ) ≤ (k + 1 : ℕ) := by norm_num
    have hratio : (k : ℝ) / (k + 1 : ℕ) ≤ 1 := (div_le_one hkOnePos).mpr hkLe
    calc
      delta * (k : ℝ) = eps * ((k : ℝ) / (k + 1 : ℕ)) := by dsimp [delta]; field_simp
      _ ≤ eps * 1 := mul_le_mul_of_nonneg_left hratio heps.le
      _ = eps := mul_one eps
  have hmOne : (1 : ℝ) ≤ m := by exact_mod_cast hm
  calc
    (tuples.card : ℝ) ≤ (m.divisors.card : ℝ) ^ k := hcardReal
    _ ≤ (C * (m : ℝ) ^ delta) ^ k := by gcongr
    _ = C ^ k * (m : ℝ) ^ (delta * (k : ℝ)) := by
      rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg m)]
    _ ≤ C ^ k * (m : ℝ) ^ eps :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hmOne hdeltaK) (pow_nonneg hC.le k)

private lemma pow_coeff_subset (N k m : ℕ) (hm : 0 < m) :
    (Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc N (2 * N))).filter
        (fun p => (∏ x : Fin k, p x) = m) ⊆
      (Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc 1 m)).filter
        (fun p => (∏ x : Fin k, p x) = m) := by
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  rcases hp with ⟨hp_pi, hp_prod⟩
  refine ⟨?_, hp_prod⟩
  rw [Fintype.mem_piFinset] at hp_pi ⊢
  intro x
  have hpx := Finset.mem_Ioc.mp (hp_pi x)
  rw [Finset.mem_Ioc]
  refine ⟨?_, ?_⟩
  · omega
  · exact Nat.le_of_dvd hm (by rw [← hp_prod]; exact dvd_prod_of_mem (fun y => p y) (Finset.mem_univ x))

private lemma uniform_powCoeff_bound (K : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ (k N m : ℕ) (d : ℕ → ℂ),
        k ≤ K → 0 < m →
        (∀ n : ℕ, 0 < n → ‖d n‖ ≤ (n.divisors.card : ℝ)) →
        ‖∑ p ∈ (Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc N (2 * N))).filter
            (fun p => (∏ x : Fin k, p x) = m),
          ∏ x : Fin k, d (p x)‖ ≤ A * (m : ℝ) ^ δ := by
  classical
  have hHalf : 0 < δ / 2 := half_pos hδ
  obtain ⟨CDiv, hCDiv, hDivB⟩ := divisor_count_bound (δ / 2) hHalf
  have hEachK : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (N m : ℕ) (d : ℕ → ℂ), 0 < m →
        (∀ n : ℕ, 0 < n → ‖d n‖ ≤ (n.divisors.card : ℝ)) →
        ‖∑ p ∈ (Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc N (2 * N))).filter
            (fun p => (∏ x : Fin k, p x) = m),
          ∏ x : Fin k, d (p x)‖ ≤ C * (m : ℝ) ^ δ := by
    intro k
    obtain ⟨BFac, hBFac, hFacB⟩ := factorization_count_bound k (δ / 2) hHalf
    refine ⟨BFac * CDiv ^ k, mul_pos hBFac (pow_pos hCDiv k), ?_⟩
    intro N m d hm hd
    let source := (Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc N (2 * N))).filter
      (fun p => (∏ x : Fin k, p x) = m)
    let target := (Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc 1 m)).filter
      (fun p => (∏ x : Fin k, p x) = m)
    have hsource : source ⊆ target := pow_coeff_subset N k m hm
    have hterm (p : Fin k → ℕ) (hp : p ∈ source) :
        ‖∏ x : Fin k, d (p x)‖ ≤ CDiv ^ k * (m : ℝ) ^ (δ / 2) := by
      rw [norm_prod]
      rcases Finset.mem_filter.mp hp with ⟨hp_pi, hp_prod⟩
      rw [Fintype.mem_piFinset] at hp_pi
      calc
        ∏ x : Fin k, ‖d (p x)‖ ≤ ∏ x : Fin k, CDiv * (p x : ℝ) ^ (δ / 2) := by
          apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          intro x _
          have hpx : 0 < p x := lt_of_le_of_lt (Nat.zero_le N) (Finset.mem_Ioc.mp (hp_pi x)).1
          exact (hd (p x) hpx).trans (hDivB (p x) hpx)
        _ = (∏ _x : Fin k, CDiv) * (∏ x : Fin k, (p x : ℝ) ^ (δ / 2)) := Finset.prod_mul_distrib
        _ = CDiv ^ k * (m : ℝ) ^ (δ / 2) := by
          rw [Real.finsetProd_rpow Finset.univ (fun x => (p x : ℝ)) (fun _ _ => by positivity)]
          have hp_prod_real : ∏ x : Fin k, (p x : ℝ) = (m : ℝ) := by exact_mod_cast hp_prod
          rw [hp_prod_real]
          simp
    have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
    calc
      ‖∑ p ∈ source, ∏ x : Fin k, d (p x)‖ ≤ ∑ p ∈ source, ‖∏ x : Fin k, d (p x)‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ source, CDiv ^ k * (m : ℝ) ^ (δ / 2) := Finset.sum_le_sum hterm
      _ = (source.card : ℝ) * (CDiv ^ k * (m : ℝ) ^ (δ / 2)) := by simp
      _ ≤ (target.card : ℝ) * (CDiv ^ k * (m : ℝ) ^ (δ / 2)) := by gcongr
      _ ≤ (BFac * (m : ℝ) ^ (δ / 2)) * (CDiv ^ k * (m : ℝ) ^ (δ / 2)) := by
        gcongr
        simpa [target] using hFacB m hm
      _ = (BFac * CDiv ^ k) * (m : ℝ) ^ δ := by
        calc
          (BFac * (m : ℝ) ^ (δ / 2)) * (CDiv ^ k * (m : ℝ) ^ (δ / 2)) =
              (BFac * CDiv ^ k) * ((m : ℝ) ^ (δ / 2) * (m : ℝ) ^ (δ / 2)) := by ring
          _ = (BFac * CDiv ^ k) * (m : ℝ) ^ (δ / 2 + δ / 2) := by rw [Real.rpow_add hmreal]
          _ = (BFac * CDiv ^ k) * (m : ℝ) ^ δ := by congr 2; ring
  let cK (k : ℕ) : ℝ := Classical.choose (hEachK k)
  have hcK (k : ℕ) := Classical.choose_spec (hEachK k)
  let A := 1 + ∑ k ∈ Finset.range (K + 1), cK k
  have hA : 1 ≤ A := by
    dsimp [A]
    have hSum : 0 ≤ ∑ k ∈ Finset.range (K + 1), cK k :=
      Finset.sum_nonneg (fun k _ => (hcK k).1.le)
    linarith
  refine ⟨A, hA, ?_⟩
  intro k N m d hk hm hd
  have hkMem : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
  have hCkLe : cK k ≤ A := by
    dsimp [A]
    have hLe := Finset.single_le_sum (fun i _ => (hcK i).1.le) hkMem
    linarith
  exact ((hcK k).2 N m d hm hd).trans
    (mul_le_mul_of_nonneg_right hCkLe (Real.rpow_nonneg (Nat.cast_nonneg m) _))

private lemma prod_natCast_cpow_eq {k : ℕ} (p : Fin k → ℕ) (s : ℂ) :
    (∏ x : Fin k, (p x : ℂ) ^ s) = ((∏ x : Fin k, p x : ℕ) : ℂ) ^ s := by
  classical
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
        Complex.natCast_mul_natCast_cpow, ih]

private lemma polynomial_power_identity_Ioc_gen (N k : ℕ) (d : ℕ → ℂ) (s : ℂ)
    (hN : 0 < N) (hk : 0 < k) :
    (∑ n ∈ Finset.Ioc N (2 * N), d n * (n : ℂ) ^ (-s)) ^ k =
      ∑ m ∈ Finset.Ioc (N ^ k) ((2 * N) ^ k),
        (∑ p ∈ (Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc N (2 * N))).filter
            (fun p => (∏ x : Fin k, p x) = m),
          ∏ x : Fin k, d (p x)) * (m : ℂ) ^ (-s) := by
  classical
  let tuples := Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc N (2 * N))
  have hsupport : ∀ p ∈ tuples,
      (∏ x : Fin k, p x) ∈ Finset.Icc (N ^ k) ((2 * N) ^ k) := by
    intro p hp
    rw [Fintype.mem_piFinset] at hp
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · calc
        N ^ k = ∏ _x : Fin k, N := by simp
        _ ≤ ∏ x : Fin k, p x :=
          Finset.prod_le_prod (fun _ _ => Nat.zero_le N) (fun x _ => (Finset.mem_Ioc.mp (hp x)).1.le)
    · calc
        ∏ x : Fin k, p x ≤ ∏ _x : Fin k, 2 * N :=
          Finset.prod_le_prod (fun x _ => Nat.zero_le (p x)) (fun x _ => (Finset.mem_Ioc.mp (hp x)).2)
        _ = (2 * N) ^ k := by simp
  have hIcc :
      (∑ n ∈ Finset.Ioc N (2 * N), d n * (n : ℂ) ^ (-s)) ^ k =
        ∑ m ∈ Finset.Icc (N ^ k) ((2 * N) ^ k),
          (∑ p ∈ tuples.filter (fun p => (∏ x : Fin k, p x) = m),
            ∏ x : Fin k, d (p x)) * (m : ℂ) ^ (-s) := by
    rw [Finset.sum_pow']
    change (∑ p ∈ tuples, ∏ x : Fin k, (d (p x) * (p x : ℂ) ^ (-s))) = _
    calc
      (∑ p ∈ tuples, ∏ x : Fin k, (d (p x) * (p x : ℂ) ^ (-s))) =
          ∑ p ∈ tuples, (∏ x : Fin k, d (p x)) * ((∏ x : Fin k, p x : ℕ) : ℂ) ^ (-s) := by
        apply Finset.sum_congr rfl
        intro p _hp
        rw [Finset.prod_mul_distrib, prod_natCast_cpow_eq]
      _ = ∑ m ∈ Finset.Icc (N ^ k) ((2 * N) ^ k),
          ∑ p ∈ tuples with (∏ x : Fin k, p x) = m,
            (∏ x : Fin k, d (p x)) * ((∏ x : Fin k, p x : ℕ) : ℂ) ^ (-s) :=
        (Finset.sum_fiberwise_of_maps_to hsupport _).symm
      _ = ∑ m ∈ Finset.Icc (N ^ k) ((2 * N) ^ k),
          (∑ p ∈ tuples.filter (fun p => (∏ x : Fin k, p x) = m),
            ∏ x : Fin k, d (p x)) * (m : ℂ) ^ (-s) := by
        apply Finset.sum_congr rfl
        intro m _hm
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
  have hZero :
      (∑ p ∈ tuples.filter (fun p => (∏ x : Fin k, p x) = N ^ k),
        ∏ x : Fin k, d (p x)) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpSupport, hpProd⟩
    rw [Fintype.mem_piFinset] at hpSupport
    have hLower : (N + 1) ^ k ≤ ∏ x : Fin k, p x := by
      calc
        (N + 1) ^ k = ∏ _x : Fin k, (N + 1) := by simp
        _ ≤ ∏ x : Fin k, p x := Finset.prod_le_prod (fun _ _ => by omega) (fun x _ => by
          have hx := (Finset.mem_Ioc.mp (hpSupport x)).1; omega)
    have hStrict : N ^ k < (N + 1) ^ k := Nat.pow_lt_pow_left (Nat.lt_succ_self N) hk.ne'
    omega
  rw [hIcc, Finset.Icc_eq_cons_Ioc (Nat.pow_le_pow_left (by omega : N ≤ 2 * N) k)]
  simp [hZero, tuples]

private lemma wide_eq_sum_dyadic_blocks (Q k : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    (∑ m ∈ Finset.Ioc Q (2 ^ k * Q), a m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) =
      ∑ r ∈ Finset.range k,
        ∑ m ∈ Finset.Ioc (2 ^ r * Q) (2 * (2 ^ r * Q)),
          a m * (m : ℂ) ^ (-(t : ℂ) * Complex.I) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hQ : Q ≤ 2 ^ k * Q := Nat.le_mul_of_pos_left Q (pow_pos (by omega : 0 < 2) k)
    have hBlock : 2 ^ k * Q ≤ 2 ^ (k + 1) * Q := by
      calc
        2 ^ k * Q ≤ 2 * (2 ^ k * Q) := Nat.le_mul_of_pos_left (2 ^ k * Q) (by omega)
        _ = 2 ^ (k + 1) * Q := by rw [pow_succ]; ring
    rw [← Finset.Ioc_union_Ioc_eq_Ioc hQ hBlock,
      Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
      ih, Finset.sum_range_succ]
    congr 1
    have hEnd : 2 ^ (k + 1) * Q = 2 * (2 ^ k * Q) := by rw [pow_succ]; ring
    rw [hEnd]

end DivisorAndPower

/- ### Section 4: Taylor removal of `Re ρ - σ` and Huxley Type I counting -/

section TypeIHuxley

open Complex Finset

private lemma sum_inv_factorial_le_three (R : ℕ) :
    ∑ r ∈ Finset.range R, (1 : ℝ) / (r.factorial : ℝ) ≤ 3 := by
  have h1 := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one R
  have h2 := Real.exp_one_lt_d9
  have heq : ∑ r ∈ Finset.range R, (1 : ℝ) / (r.factorial : ℝ) =
      ∑ r ∈ Finset.range R, (1 : ℝ) ^ r / (r.factorial : ℝ) := by
    refine Finset.sum_congr rfl fun r _ => by simp
  rw [heq]; linarith

private lemma three_fourths_pow_four_mul_le_exp_neg (m : ℕ) :
    (3 / 4 : ℝ) ^ (4 * m) ≤ Real.exp (-(m : ℝ)) := by
  have h1 : (3 / 4 : ℝ) ^ 4 ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    have he := Real.exp_one_lt_d9
    have hepos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [le_inv_comm₀ (by norm_num) hepos]
    linarith
  calc (3 / 4 : ℝ) ^ (4 * m) = ((3 / 4 : ℝ) ^ 4) ^ m := pow_mul (3 / 4 : ℝ) 4 m
    _ ≤ (Real.exp (-1)) ^ m := pow_le_pow_left₀ (by norm_num) h1 m
    _ = Real.exp (-(m : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring

private lemma taylor_beta_removal {N R : ℕ} (hN : 1 ≤ N) (hR : 1 ≤ R)
    {σ V : ℝ} (hV : 0 < V)
    (a : ℕ → ℂ) (ρ : ℂ) (hβ0 : σ ≤ ρ.re) (hβ1 : ρ.re ≤ σ + 1)
    (hbig : V ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-ρ)‖)
    (herr : 2 * (3 / 4 : ℝ) ^ R *
        (∑ n ∈ Finset.Ioc N (2 * N), ‖a n * (n : ℂ) ^ (-(σ : ℂ))‖) ≤ V / 2) :
    ∃ r ∈ Finset.range R,
      V / 6 ≤ ‖∑ n ∈ Finset.Ioc N (2 * N),
        (a n * ((Real.log ((n : ℝ) / N) ^ r : ℝ) : ℂ)) *
          (n : ℂ) ^ (-((σ : ℂ) + (ρ.im : ℂ) * Complex.I))‖ := by
  set δ : ℝ := ρ.re - σ with hδ_def
  have hδ0 : 0 ≤ δ := by linarith
  have hδ1 : δ ≤ 1 := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set x : ℕ → ℝ := fun n => -δ * Real.log ((n : ℝ) / N) with hx_def
  set err : ℕ → ℝ := fun n => Real.exp (x n) - ∑ r ∈ Finset.range R, x n ^ r / (r.factorial : ℝ)
  set D : ℕ → ℂ := fun r => ∑ n ∈ Finset.Ioc N (2 * N),
    (a n * ((Real.log ((n : ℝ) / N) ^ r : ℝ) : ℂ)) *
      (n : ℂ) ^ (-((σ : ℂ) + (ρ.im : ℂ) * Complex.I))
  set E : ℂ := ∑ n ∈ Finset.Ioc N (2 * N),
    a n * (n : ℂ) ^ (-((σ : ℂ) + (ρ.im : ℂ) * Complex.I)) * ((err n : ℝ) : ℂ)
  have hlog2 : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
  have herr_bd : ∀ n ∈ Finset.Ioc N (2 * N), |err n| ≤ 2 * (3 / 4 : ℝ) ^ R := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
    have hratio1 : (1 : ℝ) ≤ (n : ℝ) / N := (one_le_div hNpos).mpr (by exact_mod_cast hn1.le)
    have hratio2 : (n : ℝ) / N ≤ 2 := (div_le_iff₀ hNpos).mpr (by exact_mod_cast hn2)
    have hlog0 : 0 ≤ Real.log ((n : ℝ) / N) := Real.log_nonneg hratio1
    have hlog_le : Real.log ((n : ℝ) / N) ≤ 3 / 4 :=
      (Real.log_le_log (by linarith) hratio2).trans hlog2
    have hxabs : |x n| ≤ 3 / 4 := by
      simp only [x, abs_mul, abs_neg, abs_of_nonneg hδ0, abs_of_nonneg hlog0]
      nlinarith
    have hb := Real.exp_bound (x := x n) (by linarith : |x n| ≤ 1) (by omega : 0 < R)
    have hfac : (R.succ : ℝ) / ((R.factorial : ℝ) * (R : ℝ)) ≤ 2 := by
      have hRf1 : (1 : ℝ) ≤ (R.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos R
      have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      rw [div_le_iff₀ (by positivity)]
      push_cast [Nat.succ_eq_add_one]
      nlinarith
    calc |err n| ≤ |x n| ^ R * ((R.succ : ℝ) / ((R.factorial : ℝ) * (R : ℝ))) := hb
      _ ≤ (3 / 4 : ℝ) ^ R * 2 :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hxabs R) hfac (by positivity) (by positivity)
      _ = 2 * (3 / 4 : ℝ) ^ R := by ring
  have hsplit : ∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-ρ) =
      (((N : ℝ) ^ (-δ) : ℝ) : ℂ) *
        (∑ r ∈ Finset.range R, (((-δ) ^ r / (r.factorial : ℝ) : ℝ) : ℂ) * D r + E) := by
    have hterm : ∀ n ∈ Finset.Ioc N (2 * N),
        a n * (n : ℂ) ^ (-ρ) =
          (((N : ℝ) ^ (-δ) : ℝ) : ℂ) *
            ((∑ r ∈ Finset.range R,
                (((-δ) ^ r / (r.factorial : ℝ) : ℝ) : ℂ) *
                  ((a n * ((Real.log ((n : ℝ) / N) ^ r : ℝ) : ℂ)) *
                    (n : ℂ) ^ (-((σ : ℂ) + (ρ.im : ℂ) * Complex.I)))) +
              a n * (n : ℂ) ^ (-((σ : ℂ) + (ρ.im : ℂ) * Complex.I)) * ((err n : ℝ) : ℂ)) := by
      intro n hn
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hcp : (n : ℂ) ^ (-ρ) =
          (n : ℂ) ^ (-((σ : ℂ) + (ρ.im : ℂ) * Complex.I)) * (((n : ℝ) ^ (-δ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow hnpos.le, Complex.ofReal_natCast, ← Complex.cpow_add _ _ hn0]
        congr 1
        conv_lhs => rw [← Complex.re_add_im ρ]
        dsimp [δ]; push_cast; ring
      have hrp : (n : ℝ) ^ (-δ) = (N : ℝ) ^ (-δ) * Real.exp (x n) := by
        rw [Real.rpow_def_of_pos hnpos, Real.rpow_def_of_pos hNpos, ← Real.exp_add]
        congr 1
        dsimp only [x]
        rw [Real.log_div hnpos.ne' hNpos.ne']
        ring
      have hexp : Real.exp (x n) = (∑ r ∈ Finset.range R, x n ^ r / (r.factorial : ℝ)) + err n := by
        simp only [err]; ring
      rw [hcp, hrp, hexp, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sum]
      have hsum_eq : (∑ r ∈ Finset.range R, ((x n ^ r / (r.factorial : ℝ) : ℝ) : ℂ)) *
            (a n * (n : ℂ) ^ (-((σ : ℂ) + (ρ.im : ℂ) * Complex.I))) =
          ∑ r ∈ Finset.range R,
            (((-δ) ^ r / (r.factorial : ℝ) : ℝ) : ℂ) *
              ((a n * ((Real.log ((n : ℝ) / N) ^ r : ℝ) : ℂ)) *
                (n : ℂ) ^ (-((σ : ℂ) + (ρ.im : ℂ) * Complex.I))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hxr : x n ^ r = (-δ) ^ r * Real.log ((n : ℝ) / N) ^ r := by
          rw [hx_def, mul_pow]
        rw [hxr, show (-δ) ^ r * Real.log ((n : ℝ) / N) ^ r / (r.factorial : ℝ) =
            ((-δ) ^ r / (r.factorial : ℝ)) * Real.log ((n : ℝ) / N) ^ r by ring,
          Complex.ofReal_mul]
        ring
      rw [← hsum_eq]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum]
  have hNδ : ‖(((N : ℝ) ^ (-δ) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hNpos.le _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hE : ‖E‖ ≤ V / 2 := by
    calc ‖E‖ ≤ ∑ n ∈ Finset.Ioc N (2 * N),
            ‖a n * (n : ℂ) ^ (-((σ : ℂ) + (ρ.im : ℂ) * Complex.I)) * ((err n : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ioc N (2 * N),
            ‖a n * (n : ℂ) ^ (-(σ : ℂ))‖ * (2 * (3 / 4 : ℝ) ^ R) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
          have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul,
            Complex.norm_natCast_cpow_of_pos (by omega),
            Complex.norm_natCast_cpow_of_pos (by omega)]
          have hre1 : (-((σ : ℂ) + (ρ.im : ℂ) * Complex.I)).re = -σ := by simp
          have hre2 : (-(σ : ℂ)).re = -σ := by simp
          rw [hre1, hre2]
          exact mul_le_mul_of_nonneg_left (herr_bd n hn) (by positivity)
      _ = 2 * (3 / 4 : ℝ) ^ R * ∑ n ∈ Finset.Ioc N (2 * N), ‖a n * (n : ℂ) ^ (-(σ : ℂ))‖ := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ V / 2 := herr
  have hsum_ge : V / 2 ≤ ∑ r ∈ Finset.range R, (1 / (r.factorial : ℝ)) * ‖D r‖ := by
    have hnorm : ‖∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-ρ)‖ ≤
        (∑ r ∈ Finset.range R, (1 / (r.factorial : ℝ)) * ‖D r‖) + ‖E‖ := by
      rw [hsplit, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) hNδ).trans ?_
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
        abs_of_nonneg hδ0, abs_of_pos (by exact_mod_cast Nat.factorial_pos r)]
      have hδp : δ ^ r ≤ 1 := pow_le_one₀ hδ0 hδ1
      gcongr
    linarith
  by_contra hno
  push Not at hno
  have hlt : ∑ r ∈ Finset.range R, (1 / (r.factorial : ℝ)) * ‖D r‖ <
      ∑ r ∈ Finset.range R, (1 / (r.factorial : ℝ)) * (V / 6) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ fun r hr => ?_
    exact mul_lt_mul_of_pos_left (hno r hr) (by positivity)
  rw [← Finset.sum_mul] at hlt
  have h3 := sum_inv_factorial_le_three R
  have hle : (∑ r ∈ Finset.range R, (1 : ℝ) / (r.factorial : ℝ)) * (V / 6) ≤ 3 * (V / 6) :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  linarith

private lemma choose_power_k {σ η α : ℝ} (hσ0 : 4 / 5 ≤ σ) (_hσ1 : σ ≤ 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 100) (hα0 : η / 2 ≤ α)
    (hα1 : α ≤ 3 / (4 * (3 * σ - 1)) * (1 + η)) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ max 2 ⌈2 / η⌉₊ ∧
      1 / (3 * σ - 1) ≤ (k : ℝ) * α ∧
      (k : ℝ) * α ≤ 3 / (2 * (3 * σ - 1)) + 2 * η := by
  have h3σ : (7 / 5 : ℝ) ≤ 3 * σ - 1 := by linarith
  have h3σ_pos : 0 < 3 * σ - 1 := by linarith
  have hα_pos : 0 < α := by linarith
  by_cases hcase : 1 / (2 * (3 * σ - 1)) ≤ α
  · refine ⟨2, le_rfl, le_max_left _ _, ?_, ?_⟩
    · push_cast
      have : 1 / (3 * σ - 1) = 2 * (1 / (2 * (3 * σ - 1))) := by field_simp
      linarith
    · push_cast
      have h1 : 2 * (3 / (4 * (3 * σ - 1)) * (1 + η)) =
          3 / (2 * (3 * σ - 1)) + 3 * η / (2 * (3 * σ - 1)) := by field_simp; ring
      have h2 : 3 * η / (2 * (3 * σ - 1)) ≤ 2 * η := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
  · push Not at hcase
    set A : ℝ := 1 / (3 * σ - 1) with hA_def
    have hA_pos : 0 < A := by positivity
    have hA_le1 : A ≤ 1 := (div_le_one h3σ_pos).mpr (by linarith)
    set k : ℕ := ⌈A / α⌉₊ with hk_def
    have h2lt : (2 : ℝ) < A / α := by
      rw [lt_div_iff₀ hα_pos]
      have : 1 / (2 * (3 * σ - 1)) = A / 2 := by simp [hA_def]; ring
      linarith
    have hk2 : 2 ≤ k := by
      have hlt : (2 : ℝ) < (k : ℝ) := h2lt.trans_le (Nat.le_ceil _)
      exact_mod_cast hlt.le
    have hratio : A / α ≤ 2 / η := by
      rw [div_le_div_iff₀ hα_pos hη0]
      nlinarith
    have hk_le : k ≤ max 2 ⌈2 / η⌉₊ :=
      (Nat.ceil_mono hratio).trans (le_max_right _ _)
    have hlow : A ≤ (k : ℝ) * α := by
      have := Nat.le_ceil (A / α)
      rwa [div_le_iff₀ hα_pos] at this
    have hhigh : (k : ℝ) * α ≤ 3 / (2 * (3 * σ - 1)) + 2 * η := by
      have hlt : (k : ℝ) < A / α + 1 := Nat.ceil_lt_add_one (by positivity)
      have hmul : (k : ℝ) * α < (A / α + 1) * α := mul_lt_mul_of_pos_right hlt hα_pos
      have hsimp : (A / α + 1) * α = A + α := by field_simp
      have h32 : A + 1 / (2 * (3 * σ - 1)) = 3 / (2 * (3 * σ - 1)) := by
        simp only [hA_def]; field_simp; ring
      linarith
    exact ⟨k, hk2, hk_le, hlow, hhigh⟩

private lemma typeI_subblock_huxley {C₁ A B_V σ T ε' : ℝ}
    (hC₁ : 0 < C₁) (hA : 1 ≤ A) (hBV : 1 ≤ B_V)
    (hσ0 : 4 / 5 ≤ σ) (hσ1 : σ ≤ 1) (hT : 25 ≤ T)
    (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1 / 100)
    (hHux : ∀ (T' : ℝ) (N' : ℕ) (a : ℕ → ℂ) (S : Finset ℝ) (V : ℝ),
      2 ≤ T' → 1 ≤ N' → 0 < V →
      (∀ t ∈ S, |t| ≤ T') →
      (∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      (∀ t ∈ S,
        V ≤ ‖∑ n ∈ Finset.Ioc N' (2 * N'), a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖) →
      (S.card : ℝ) ≤
        C₁ * (Real.log T') ^ 2 *
          ((∑ n ∈ Finset.Ioc N' (2 * N'), ‖a n‖ ^ 2) * (N' : ℝ) / V ^ 2 +
           (∑ n ∈ Finset.Ioc N' (2 * N'), ‖a n‖ ^ 2) ^ 3 * (N' : ℝ) * T' / V ^ 6))
    {K_max M : ℕ} (hM : 1 ≤ M)
    (hM_lo : T ^ (1 / (3 * σ - 1)) ≤ (M : ℝ))
    (hM_hi : (M : ℝ) ≤ (2 : ℝ) ^ K_max * T ^ (3 / (2 * (3 * σ - 1)) + 2 * (ε' / 200)))
    (powC : ℕ → ℂ)
    (hpowC : ∀ m : ℕ, 0 < m → ‖powC m‖ ≤ A * (m : ℝ) ^ (ε' / 200))
    {V₁ : ℝ} (hV₁0 : 0 < V₁) (hV₁_inv : 1 / V₁ ≤ B_V * Real.log T ^ K_max)
    (S : Finset ℝ)
    (hS_bd : ∀ t ∈ S, T < t ∧ t ≤ 2 * T)
    (hS_sep : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|)
    (hS_big : ∀ t ∈ S,
      V₁ ≤ ‖∑ m ∈ Finset.Ioc M (2 * M),
        (powC m * (m : ℂ) ^ (-(σ : ℂ))) * (m : ℂ) ^ (-(t : ℂ) * Complex.I)‖) :
    (S.card : ℝ) ≤
      (528 * C₁ * A ^ 6 * (2 : ℝ) ^ K_max * B_V ^ 6) *
        Real.log T ^ (6 * K_max + 2) * T ^ (3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 100) := by
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hℓ1 : 1 ≤ Real.log T := one_le_log (by linarith)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have h3σ : (7 / 5 : ℝ) ≤ 3 * σ - 1 := by linarith
  set δ : ℝ := ε' / 200 with hδ_def
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by linarith
  set a : ℕ → ℂ := fun m => powC m * (m : ℂ) ^ (-(σ : ℂ))
  set G : ℝ := ∑ m ∈ Finset.Ioc M (2 * M), ‖a m‖ ^ 2
  have hG_bd : G ≤ 4 * A ^ 2 * (M : ℝ) ^ (1 - 2 * σ + 2 * δ) := by
    have hterm : ∀ m ∈ Finset.Ioc M (2 * M),
        ‖a m‖ ^ 2 ≤ 4 * A ^ 2 * (M : ℝ) ^ (2 * δ - 2 * σ) := by
      intro m hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp hm
      have hmpos : 0 < m := by omega
      have h1 : ‖powC m‖ ≤ A * (2 * (M : ℝ)) ^ δ :=
        (hpowC m hmpos).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm2) hδ0.le) (by linarith))
      have h2δ : (2 : ℝ) ^ δ ≤ 2 := by
        calc (2 : ℝ) ^ δ ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
          _ = 2 := Real.rpow_one 2
      have h1' : ‖powC m‖ ≤ 2 * A * (M : ℝ) ^ δ := by
        rw [Real.mul_rpow (by norm_num) hMpos.le] at h1
        have : A * ((2 : ℝ) ^ δ * (M : ℝ) ^ δ) ≤ A * (2 * (M : ℝ) ^ δ) := by gcongr
        linarith
      have h2 : ‖(m : ℂ) ^ (-(σ : ℂ))‖ ≤ (M : ℝ) ^ (-σ) := by
        rw [Complex.norm_natCast_cpow_of_pos hmpos]
        have hre : (-(σ : ℂ)).re = -σ := by simp
        rw [hre]
        exact Real.rpow_le_rpow_of_nonpos hMpos (by exact_mod_cast hm1.le) (by linarith)
      have hprod : ‖a m‖ ≤ 2 * A * (M : ℝ) ^ (δ - σ) := by
        calc ‖a m‖ = ‖powC m‖ * ‖(m : ℂ) ^ (-(σ : ℂ))‖ := norm_mul _ _
          _ ≤ (2 * A * (M : ℝ) ^ δ) * (M : ℝ) ^ (-σ) :=
              mul_le_mul h1' h2 (norm_nonneg _) (by positivity)
          _ = 2 * A * ((M : ℝ) ^ δ * (M : ℝ) ^ (-σ)) := by ring
          _ = 2 * A * (M : ℝ) ^ (δ - σ) := by
              rw [← Real.rpow_add hMpos, sub_eq_add_neg]
      calc ‖a m‖ ^ 2 ≤ (2 * A * (M : ℝ) ^ (δ - σ)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hprod 2
        _ = 4 * A ^ 2 * ((M : ℝ) ^ (δ - σ)) ^ 2 := by ring
        _ = 4 * A ^ 2 * (M : ℝ) ^ (2 * δ - 2 * σ) := by
            rw [← Real.rpow_natCast ((M : ℝ) ^ (δ - σ)), ← Real.rpow_mul hMpos.le]
            congr 2; push_cast; ring
    calc G ≤ ∑ _m ∈ Finset.Ioc M (2 * M), 4 * A ^ 2 * (M : ℝ) ^ (2 * δ - 2 * σ) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Ioc M (2 * M)).card : ℝ) * (4 * A ^ 2 * (M : ℝ) ^ (2 * δ - 2 * σ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 4 * A ^ 2 * ((M : ℝ) * (M : ℝ) ^ (2 * δ - 2 * σ)) := by
          have hcard : (Finset.Ioc M (2 * M)).card = M := by rw [Nat.card_Ioc]; omega
          rw [hcard]; ring
      _ = 4 * A ^ 2 * (M : ℝ) ^ (1 - 2 * σ + 2 * δ) := by
          congr 1
          rw [mul_comm, ← Real.rpow_add_one hMpos.ne']
          congr 1; ring
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hHux' := hHux (2 * T) M a S V₁ (by linarith) hM hV₁0
    (fun t ht => by obtain ⟨h1, h2⟩ := hS_bd t ht; rw [abs_of_pos (by linarith)]; exact h2)
    hS_sep hS_big
  have hterm1_base : G * (M : ℝ) ≤
      4 * A ^ 2 * (2 : ℝ) ^ K_max * T ^ (3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 100) := by
    have hpow_pos : 0 < 2 - 2 * σ + 2 * δ := by linarith
    have hpow_le1 : 2 - 2 * σ + 2 * δ ≤ 1 := by linarith
    have hMpow : (M : ℝ) ^ (2 - 2 * σ + 2 * δ) ≤
        (2 : ℝ) ^ K_max * T ^ (3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 100) := by
      have h1 : (M : ℝ) ^ (2 - 2 * σ + 2 * δ) ≤
          ((2 : ℝ) ^ K_max * T ^ (3 / (2 * (3 * σ - 1)) + 2 * δ)) ^ (2 - 2 * σ + 2 * δ) :=
        Real.rpow_le_rpow hMpos.le hM_hi hpow_pos.le
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hT0.le] at h1
      have h2K : ((2 : ℝ) ^ K_max) ^ (2 - 2 * σ + 2 * δ) ≤ (2 : ℝ) ^ K_max := by
        calc ((2 : ℝ) ^ K_max) ^ (2 - 2 * σ + 2 * δ)
            ≤ ((2 : ℝ) ^ K_max) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le
                (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hpow_le1
          _ = (2 : ℝ) ^ K_max := Real.rpow_one _
      have hexp : (3 / (2 * (3 * σ - 1)) + 2 * δ) * (2 - 2 * σ + 2 * δ) ≤
          3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 100 := by
        have hid : (3 / (2 * (3 * σ - 1)) + 2 * δ) * (2 - 2 * σ + 2 * δ) =
            3 * (1 - σ) / (3 * σ - 1) + 3 * δ / (3 * σ - 1) +
              2 * δ * (2 - 2 * σ + 2 * δ) := by
          have h3σ_ne : 3 * σ - 1 ≠ 0 := by linarith
          field_simp [h3σ_ne]
        rw [hid]
        have h3d : 3 * δ / (3 * σ - 1) ≤ 3 * δ := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        have h2d : 2 * δ * (2 - 2 * σ + 2 * δ) ≤ 2 * δ := by nlinarith
        rw [hδ_def] at h3d h2d ⊢
        linarith
      exact h1.trans (mul_le_mul h2K (Real.rpow_le_rpow_of_exponent_le hT1 hexp)
        (by positivity) (by positivity))
    calc G * (M : ℝ) ≤ (4 * A ^ 2 * (M : ℝ) ^ (1 - 2 * σ + 2 * δ)) * (M : ℝ) :=
          mul_le_mul_of_nonneg_right hG_bd hMpos.le
      _ = 4 * A ^ 2 * ((M : ℝ) ^ (1 - 2 * σ + 2 * δ) * (M : ℝ)) := by ring
      _ = 4 * A ^ 2 * (M : ℝ) ^ (2 - 2 * σ + 2 * δ) := by
          congr 1; rw [← Real.rpow_add_one hMpos.ne']; congr 1; ring
      _ ≤ 4 * A ^ 2 * ((2 : ℝ) ^ K_max * T ^ (3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 100)) :=
          mul_le_mul_of_nonneg_left hMpow (by positivity)
      _ = 4 * A ^ 2 * (2 : ℝ) ^ K_max * T ^ (3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 100) := by ring
  have hterm2_base : G ^ 3 * (M : ℝ) * (2 * T) ≤
      128 * A ^ 6 * T ^ (3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 100) := by
    have hpow_neg : 4 - 6 * σ + 6 * δ ≤ 0 := by linarith
    have hG3 : G ^ 3 * (M : ℝ) ≤ 64 * A ^ 6 * (M : ℝ) ^ (4 - 6 * σ + 6 * δ) := by
      calc G ^ 3 * (M : ℝ) ≤ (4 * A ^ 2 * (M : ℝ) ^ (1 - 2 * σ + 2 * δ)) ^ 3 * (M : ℝ) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hG0 hG_bd 3) hMpos.le
        _ = 64 * A ^ 6 * (((M : ℝ) ^ (1 - 2 * σ + 2 * δ)) ^ 3 * (M : ℝ)) := by ring
        _ = 64 * A ^ 6 * (M : ℝ) ^ (4 - 6 * σ + 6 * δ) := by
            congr 1
            rw [← Real.rpow_natCast ((M : ℝ) ^ (1 - 2 * σ + 2 * δ)), ← Real.rpow_mul hMpos.le,
              ← Real.rpow_add_one hMpos.ne']
            congr 1; push_cast; ring
    have hMneg : (M : ℝ) ^ (4 - 6 * σ + 6 * δ) ≤
        T ^ ((4 - 6 * σ + 6 * δ) / (3 * σ - 1)) := by
      calc (M : ℝ) ^ (4 - 6 * σ + 6 * δ)
          ≤ (T ^ (1 / (3 * σ - 1))) ^ (4 - 6 * σ + 6 * δ) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hT0 _) hM_lo hpow_neg
        _ = T ^ ((4 - 6 * σ + 6 * δ) / (3 * σ - 1)) := by
            rw [← Real.rpow_mul hT0.le]; congr 1; ring
    have hTmul : T * T ^ ((4 - 6 * σ + 6 * δ) / (3 * σ - 1)) ≤
        T ^ (3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 100) := by
      rw [mul_comm, ← Real.rpow_add_one hT0.ne']
      refine Real.rpow_le_rpow_of_exponent_le hT1 ?_
      have hid : (4 - 6 * σ + 6 * δ) / (3 * σ - 1) + 1 =
          3 * (1 - σ) / (3 * σ - 1) + 6 * δ / (3 * σ - 1) := by
        have h3σ_ne : 3 * σ - 1 ≠ 0 := by linarith
        rw [div_add_one h3σ_ne, ← add_div]
        congr 1; ring
      rw [hid]
      have h6d : 6 * δ / (3 * σ - 1) ≤ 3 * ε' / 100 := by
        rw [div_le_iff₀ (by linarith), hδ_def]; nlinarith
      linarith
    calc G ^ 3 * (M : ℝ) * (2 * T) = 2 * T * (G ^ 3 * (M : ℝ)) := by ring
      _ ≤ 2 * T * (64 * A ^ 6 * (M : ℝ) ^ (4 - 6 * σ + 6 * δ)) :=
          mul_le_mul_of_nonneg_left hG3 (by positivity)
      _ = 128 * A ^ 6 * (T * (M : ℝ) ^ (4 - 6 * σ + 6 * δ)) := by ring
      _ ≤ 128 * A ^ 6 * (T * T ^ ((4 - 6 * σ + 6 * δ) / (3 * σ - 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMneg hT0.le) (by positivity)
      _ ≤ 128 * A ^ 6 * T ^ (3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 100) :=
          mul_le_mul_of_nonneg_left hTmul (by positivity)
  have hinv2 : 1 / V₁ ^ 2 ≤ B_V ^ 6 * Real.log T ^ (6 * K_max) := by
    have h1 : 1 / V₁ ^ 2 = (1 / V₁) ^ 2 := by rw [one_div_pow]
    have h2 : (1 / V₁) ^ 2 ≤ (B_V * Real.log T ^ K_max) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hV₁_inv 2
    have h3 : (B_V * Real.log T ^ K_max) ^ 2 = B_V ^ 2 * Real.log T ^ (2 * K_max) := by
      rw [mul_pow, ← pow_mul]; ring_nf
    have hBV6 : B_V ^ 2 ≤ B_V ^ 6 := pow_le_pow_right₀ hBV (by omega)
    have hℓ6 : Real.log T ^ (2 * K_max) ≤ Real.log T ^ (6 * K_max) :=
      pow_le_pow_right₀ hℓ1 (by omega)
    rw [h1]; exact h2.trans (h3.le.trans (mul_le_mul hBV6 hℓ6 (by positivity) (by positivity)))
  have hinv6 : 1 / V₁ ^ 6 ≤ B_V ^ 6 * Real.log T ^ (6 * K_max) := by
    have h1 : 1 / V₁ ^ 6 = (1 / V₁) ^ 6 := by rw [one_div_pow]
    have h2 : (1 / V₁) ^ 6 ≤ (B_V * Real.log T ^ K_max) ^ 6 :=
      pow_le_pow_left₀ (by positivity) hV₁_inv 6
    have h3 : (B_V * Real.log T ^ K_max) ^ 6 = B_V ^ 6 * Real.log T ^ (6 * K_max) := by
      rw [mul_pow, ← pow_mul]; ring_nf
    rw [h1]; exact h2.trans h3.le
  have hlog2T : Real.log (2 * T) ^ 2 ≤ 4 * Real.log T ^ 2 := by
    have h1 : 2 * T ≤ T ^ 2 := le_sq_of hT (by linarith)
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_pow] at h2; push_cast at h2
    have h0 : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
    calc Real.log (2 * T) ^ 2 ≤ (2 * Real.log T) ^ 2 := pow_le_pow_left₀ h0 h2 2
      _ = 4 * Real.log T ^ 2 := by ring
  have hA26 : A ^ 2 ≤ A ^ 6 := pow_le_pow_right₀ hA (by omega)
  have h2K1 : (1 : ℝ) ≤ (2 : ℝ) ^ K_max := one_le_pow₀ (by norm_num)
  have hsum_terms :
      G * (M : ℝ) / V₁ ^ 2 + G ^ 3 * (M : ℝ) * (2 * T) / V₁ ^ 6 ≤
      (132 * A ^ 6 * (2 : ℝ) ^ K_max * B_V ^ 6) *
        Real.log T ^ (6 * K_max) * T ^ (3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 100) := by
    have h1 : G * (M : ℝ) / V₁ ^ 2 ≤
        (4 * A ^ 2 * (2 : ℝ) ^ K_max * T ^ (3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 100)) *
          (B_V ^ 6 * Real.log T ^ (6 * K_max)) := by
      rw [div_eq_mul_inv, show (V₁ ^ 2)⁻¹ = 1 / V₁ ^ 2 by ring]
      exact mul_le_mul hterm1_base hinv2 (by positivity) (by positivity)
    have h2 : G ^ 3 * (M : ℝ) * (2 * T) / V₁ ^ 6 ≤
        (128 * A ^ 6 * T ^ (3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 100)) *
          (B_V ^ 6 * Real.log T ^ (6 * K_max)) := by
      rw [div_eq_mul_inv, show (V₁ ^ 6)⁻¹ = 1 / V₁ ^ 6 by ring]
      exact mul_le_mul hterm2_base hinv6 (by positivity) (by positivity)
    have hcoef : 4 * A ^ 2 * (2 : ℝ) ^ K_max + 128 * A ^ 6 ≤ 132 * A ^ 6 * (2 : ℝ) ^ K_max := by
      have ha1 : 4 * A ^ 2 * (2 : ℝ) ^ K_max ≤ 4 * A ^ 6 * (2 : ℝ) ^ K_max := by gcongr
      have ha2 : 128 * A ^ 6 ≤ 128 * A ^ 6 * (2 : ℝ) ^ K_max :=
        le_mul_of_one_le_right (by positivity) h2K1
      linarith
    have hTpos_pow : 0 ≤ T ^ (3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 100) := by positivity
    have hBℓ : 0 ≤ B_V ^ 6 * Real.log T ^ (6 * K_max) := by positivity
    calc G * (M : ℝ) / V₁ ^ 2 + G ^ 3 * (M : ℝ) * (2 * T) / V₁ ^ 6
        ≤ (4 * A ^ 2 * (2 : ℝ) ^ K_max * T ^ (3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 100)) *
            (B_V ^ 6 * Real.log T ^ (6 * K_max)) +
          (128 * A ^ 6 * T ^ (3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 100)) *
            (B_V ^ 6 * Real.log T ^ (6 * K_max)) := add_le_add h1 h2
      _ = (4 * A ^ 2 * (2 : ℝ) ^ K_max + 128 * A ^ 6) *
            T ^ (3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 100) *
            (B_V ^ 6 * Real.log T ^ (6 * K_max)) := by ring
      _ ≤ (132 * A ^ 6 * (2 : ℝ) ^ K_max) *
            T ^ (3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 100) *
            (B_V ^ 6 * Real.log T ^ (6 * K_max)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hTpos_pow) hBℓ
      _ = (132 * A ^ 6 * (2 : ℝ) ^ K_max * B_V ^ 6) *
            Real.log T ^ (6 * K_max) * T ^ (3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 100) := by ring
  calc (S.card : ℝ)
      ≤ C₁ * Real.log (2 * T) ^ 2 *
          (G * (M : ℝ) / V₁ ^ 2 + G ^ 3 * (M : ℝ) * (2 * T) / V₁ ^ 6) := hHux'
    _ ≤ (C₁ * (4 * Real.log T ^ 2)) *
          ((132 * A ^ 6 * (2 : ℝ) ^ K_max * B_V ^ 6) *
            Real.log T ^ (6 * K_max) * T ^ (3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 100)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlog2T hC₁.le) hsum_terms (by positivity) (by positivity)
    _ = (528 * C₁ * A ^ 6 * (2 : ℝ) ^ K_max * B_V ^ 6) *
          Real.log T ^ (6 * K_max + 2) * T ^ (3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 100) := by
        rw [pow_add]; ring

private lemma typeI_single_block_cover {N R k : ℕ} (hN : 1 ≤ N) (hR1 : 1 ≤ R) (hk_pos : 0 < k)
    {σ V₀ : ℝ} (hV₀0 : 0 < V₀) (a₀ : ℕ → ℂ)
    (herr_bd : 2 * (3 / 4 : ℝ) ^ R *
      (∑ n ∈ Finset.Ioc N (2 * N), ‖a₀ n * (n : ℂ) ^ (-(σ : ℂ))‖) ≤ V₀ / 2)
    (S' : Finset ℕ) (ρ : ℕ → ℂ)
    (hρ_re : ∀ idx ∈ S', σ ≤ (ρ idx).re ∧ (ρ idx).re ≤ σ + 1)
    (hbig : ∀ idx ∈ S', V₀ ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), a₀ n * (n : ℂ) ^ (-ρ idx)‖) :
    S' ⊆ (Finset.range R).biUnion (fun r => (Finset.range k).biUnion (fun q =>
      S'.filter (fun idx =>
        (V₀ / 6) ^ k / (k : ℝ) ≤
          ‖∑ m ∈ Finset.Ioc (2 ^ q * N ^ k) (2 * (2 ^ q * N ^ k)),
            ((∑ p ∈ (Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc N (2 * N))).filter
                (fun p => (∏ x : Fin k, p x) = m),
              ∏ x : Fin k,
                (if p x ∈ Finset.Ioc N (2 * N) then
                  a₀ (p x) * ((Real.log ((p x : ℝ) / N) ^ r : ℝ) : ℂ) else 0)) *
              (m : ℂ) ^ (-(σ : ℂ))) *
              (m : ℂ) ^ (-((ρ idx).im : ℂ) * Complex.I)‖))) := by
  classical
  set V₁ : ℝ := (V₀ / 6) ^ k / (k : ℝ) with hV₁_def
  set d : ℕ → ℕ → ℂ := fun r n =>
    if n ∈ Finset.Ioc N (2 * N) then a₀ n * ((Real.log ((n : ℝ) / N) ^ r : ℝ) : ℂ) else 0
  set powC : ℕ → ℕ → ℂ := fun r m =>
    ∑ p ∈ (Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc N (2 * N))).filter
        (fun p => (∏ x : Fin k, p x) = m),
      ∏ x : Fin k, d r (p x)
  intro idx hidx
  obtain ⟨hb1, hb2⟩ := hρ_re idx hidx
  obtain ⟨r, hr, hr_big⟩ := taylor_beta_removal hN hR1 hV₀0 a₀ (ρ idx) hb1 hb2
    (hbig idx hidx) herr_bd
  have hr_d : V₀ / 6 ≤ ‖∑ n ∈ Finset.Ioc N (2 * N),
      d r n * (n : ℂ) ^ (-((σ : ℂ) + ((ρ idx).im : ℂ) * Complex.I))‖ := by
    refine hr_big.trans_eq ?_
    congr 1; refine Finset.sum_congr rfl fun n hn => by simp only [d, if_pos hn]
  have hpow_big : (V₀ / 6) ^ k ≤ ‖∑ m ∈ Finset.Ioc (N ^ k) (2 ^ k * N ^ k),
      (powC r m * (m : ℂ) ^ (-(σ : ℂ))) * (m : ℂ) ^ (-((ρ idx).im : ℂ) * Complex.I)‖ := by
    have hid := polynomial_power_identity_Ioc_gen N k (d r)
      ((σ : ℂ) + ((ρ idx).im : ℂ) * Complex.I) hN hk_pos
    have h2Nk : (2 * N) ^ k = 2 ^ k * N ^ k := mul_pow 2 N k
    have h1 : (V₀ / 6) ^ k ≤
        ‖(∑ n ∈ Finset.Ioc N (2 * N),
          d r n * (n : ℂ) ^ (-((σ : ℂ) + ((ρ idx).im : ℂ) * Complex.I))) ^ k‖ := by
      rw [norm_pow]; exact pow_le_pow_left₀ (by positivity) hr_d k
    rw [hid, h2Nk] at h1
    refine h1.trans_eq ?_
    congr 1; refine Finset.sum_congr rfl fun m hm => ?_
    have hmpos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hm).1
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hmpos.ne'
    change powC r m * (m : ℂ) ^ (-((σ : ℂ) + ((ρ idx).im : ℂ) * Complex.I)) =
      powC r m * (m : ℂ) ^ (-(σ : ℂ)) * (m : ℂ) ^ (-((ρ idx).im : ℂ) * Complex.I)
    rw [mul_assoc, ← Complex.cpow_add _ _ hm0]
    congr 2; ring
  rw [wide_eq_sum_dyadic_blocks (N ^ k) k (fun m => powC r m * (m : ℂ) ^ (-(σ : ℂ)))
    (ρ idx).im] at hpow_big
  have hsum_tri : (V₀ / 6) ^ k ≤ ∑ q ∈ Finset.range k,
      ‖∑ m ∈ Finset.Ioc (2 ^ q * N ^ k) (2 * (2 ^ q * N ^ k)),
        (powC r m * (m : ℂ) ^ (-(σ : ℂ))) * (m : ℂ) ^ (-((ρ idx).im : ℂ) * Complex.I)‖ :=
    hpow_big.trans (norm_sum_le _ _)
  have hex_q : ∃ q ∈ Finset.range k,
      V₁ ≤ ‖∑ m ∈ Finset.Ioc (2 ^ q * N ^ k) (2 * (2 ^ q * N ^ k)),
        (powC r m * (m : ℂ) ^ (-(σ : ℂ))) * (m : ℂ) ^ (-((ρ idx).im : ℂ) * Complex.I)‖ := by
    by_contra hno
    push Not at hno
    have hlt : ∑ q ∈ Finset.range k,
        ‖∑ m ∈ Finset.Ioc (2 ^ q * N ^ k) (2 * (2 ^ q * N ^ k)),
          (powC r m * (m : ℂ) ^ (-(σ : ℂ))) * (m : ℂ) ^ (-((ρ idx).im : ℂ) * Complex.I)‖ <
        ∑ _q ∈ Finset.range k, V₁ :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hk_pos⟩ hno
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hV₁_def,
      mul_div_cancel₀ _ (by positivity)] at hlt
    linarith
  obtain ⟨q, hq, hq_big⟩ := hex_q
  simp only [Finset.mem_biUnion, Finset.mem_filter]
  exact ⟨r, hr, q, hq, hidx, hq_big⟩

private lemma typeI_single_block_huxley {C₁ C₃ A σ T ε' : ℝ}
    (hC₁ : 0 < C₁) (hC₃ : 0 < C₃) (hA : 1 ≤ A)
    (hσ0 : 4 / 5 ≤ σ) (hσ1 : σ ≤ 1) (hT : 25 ≤ T)
    (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1 / 100)
    (hT_tay : 48 * C₃ * Real.log T ≤ T)
    (hHux : ∀ (T' : ℝ) (N' : ℕ) (a : ℕ → ℂ) (S : Finset ℝ) (V : ℝ),
      2 ≤ T' → 1 ≤ N' → 0 < V →
      (∀ t ∈ S, |t| ≤ T') →
      (∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      (∀ t ∈ S,
        V ≤ ‖∑ n ∈ Finset.Ioc N' (2 * N'), a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖) →
      (S.card : ℝ) ≤
        C₁ * (Real.log T') ^ 2 *
          ((∑ n ∈ Finset.Ioc N' (2 * N'), ‖a n‖ ^ 2) * (N' : ℝ) / V ^ 2 +
           (∑ n ∈ Finset.Ioc N' (2 * N'), ‖a n‖ ^ 2) ^ 3 * (N' : ℝ) * T' / V ^ 6))
    {K_max : ℕ} (hKmax : K_max = max 2 ⌈2 / (ε' / 200)⌉₊)
    (hPowBd : ∀ (k N m : ℕ) (d : ℕ → ℂ),
      k ≤ K_max → 0 < m →
      (∀ n : ℕ, 0 < n → ‖d n‖ ≤ (n.divisors.card : ℝ)) →
      ‖∑ p ∈ (Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc N (2 * N))).filter
          (fun p => (∏ x : Fin k, p x) = m),
        ∏ x : Fin k, d (p x)‖ ≤ A * (m : ℝ) ^ (ε' / 200))
    {N J : ℕ} (hN : 1 ≤ N) (hJ1 : 1 ≤ J) (hJ_le : (J : ℝ) ≤ 3 * Real.log T)
    (hN_lo : T ^ ((ε' / 200) / 2) ≤ (N : ℝ))
    (hN_hi : (N : ℝ) ≤ T ^ (3 / (4 * (3 * σ - 1)) * (1 + ε' / 200)))
    (hN_T : (N : ℝ) ≤ T)
    (a₀ : ℕ → ℂ) (ha₀ : ∀ n, ‖a₀ n‖ ≤ (n.divisors.card : ℝ))
    (S' : Finset ℕ) (ρ : ℕ → ℂ)
    (hρ : ∀ idx ∈ S', σ ≤ (ρ idx).re ∧ (ρ idx).re ≤ 1 ∧ T < (ρ idx).im ∧ (ρ idx).im ≤ 2 * T)
    (hsep : ∀ idx ∈ S', ∀ idx' ∈ S', idx ≠ idx' → 1 ≤ |(ρ idx).im - (ρ idx').im|)
    (hbig : ∀ idx ∈ S', 1 / (2 * C₃ * (J : ℝ)) ≤
      ‖∑ n ∈ Finset.Ioc N (2 * N), a₀ n * (n : ℂ) ^ (-ρ idx)‖) :
    (S'.card : ℝ) ≤
      (10560 * (K_max : ℝ) * C₁ * A ^ 6 * (2 : ℝ) ^ K_max *
          ((K_max : ℝ) * (36 * max C₃ 1) ^ K_max) ^ 6) *
        Real.log T ^ (6 * K_max + 3) * T ^ (3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 100) := by
  classical
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hℓ1 : 1 ≤ Real.log T := one_le_log (by linarith)
  have hℓ0 : 0 < Real.log T := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set η : ℝ := ε' / 200 with hη_def
  set V₀ : ℝ := 1 / (2 * C₃ * (J : ℝ)) with hV₀_def
  have hV₀0 : 0 < V₀ := by positivity
  set R : ℕ := 4 * (⌈3 * Real.log T⌉₊ + 1) with hR_def
  have hR1 : 1 ≤ R := by omega
  have hR_le : (R : ℝ) ≤ 20 * Real.log T := by
    have hceil : (⌈3 * Real.log T⌉₊ : ℝ) < 3 * Real.log T + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    push_cast [hR_def]
    linarith
  have herr_sum : ∑ n ∈ Finset.Ioc N (2 * N), ‖a₀ n * (n : ℂ) ^ (-(σ : ℂ))‖ ≤ 2 * T ^ 2 := by
    have hterm : ∀ n ∈ Finset.Ioc N (2 * N), ‖a₀ n * (n : ℂ) ^ (-(σ : ℂ))‖ ≤ 2 * (N : ℝ) := by
      intro n hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
      have hnpos : 0 < n := by omega
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hnpos]
      have hre : (-(σ : ℂ)).re = -σ := by simp
      rw [hre]
      have h1 : (n : ℝ) ^ (-σ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hnpos) (by linarith)
      have hdiv : n.divisors.card ≤ n := by
        calc n.divisors.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card (fun d hd => by
              rw [Nat.mem_divisors] at hd
              rw [Finset.mem_Icc]
              exact ⟨Nat.pos_of_dvd_of_pos hd.1 hnpos, Nat.le_of_dvd hnpos hd.1⟩)
          _ = n := by rw [Nat.card_Icc]; omega
      have h2 : ‖a₀ n‖ ≤ 2 * (N : ℝ) :=
        (ha₀ n).trans (by exact_mod_cast hdiv.trans hn2)
      exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans h2
    calc ∑ n ∈ Finset.Ioc N (2 * N), ‖a₀ n * (n : ℂ) ^ (-(σ : ℂ))‖
        ≤ ∑ _n ∈ Finset.Ioc N (2 * N), 2 * (N : ℝ) := Finset.sum_le_sum hterm
      _ = ((Finset.Ioc N (2 * N)).card : ℝ) * (2 * (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 2 * (N : ℝ) ^ 2 := by
          have hc : (Finset.Ioc N (2 * N)).card = N := by rw [Nat.card_Ioc]; omega
          rw [hc]; ring
      _ ≤ 2 * T ^ 2 := by nlinarith only [hN_T, hNpos]
  have herr_bd : 2 * (3 / 4 : ℝ) ^ R *
      (∑ n ∈ Finset.Ioc N (2 * N), ‖a₀ n * (n : ℂ) ^ (-(σ : ℂ))‖) ≤ V₀ / 2 := by
    have hpow : (3 / 4 : ℝ) ^ R ≤ (T ^ 3)⁻¹ := by
      have h1 := three_fourths_pow_four_mul_le_exp_neg (⌈3 * Real.log T⌉₊ + 1)
      have h2 : Real.exp (-((⌈3 * Real.log T⌉₊ + 1 : ℕ) : ℝ)) ≤ Real.exp (-(3 * Real.log T)) := by
        refine Real.exp_le_exp.mpr ?_
        have := Nat.le_ceil (3 * Real.log T)
        push_cast; linarith
      have h3 : Real.exp (-(3 * Real.log T)) = (T ^ 3)⁻¹ := by
        rw [Real.exp_neg, show (3 : ℝ) * Real.log T = ((3 : ℕ) : ℝ) * Real.log T by norm_num,
          ← Real.log_pow, Real.exp_log (by positivity)]
      exact h1.trans (h2.trans h3.le)
    have h4T : 2 * (3 / 4 : ℝ) ^ R *
        (∑ n ∈ Finset.Ioc N (2 * N), ‖a₀ n * (n : ℂ) ^ (-(σ : ℂ))‖) ≤ 4 / T := by
      calc 2 * (3 / 4 : ℝ) ^ R *
            (∑ n ∈ Finset.Ioc N (2 * N), ‖a₀ n * (n : ℂ) ^ (-(σ : ℂ))‖)
          ≤ 2 * (T ^ 3)⁻¹ * (2 * T ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) herr_sum
              (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
        _ = 4 / T := by have hTne : T ≠ 0 := hT0.ne'; field_simp [hTne]; norm_num
    have hV0_lo : 4 / T ≤ V₀ / 2 := by
      rw [hV₀_def, div_div, div_le_div_iff₀ hT0 (by positivity)]
      have h16 : 16 * C₃ * (J : ℝ) ≤ 48 * C₃ * Real.log T := by
        have := mul_le_mul_of_nonneg_left hJ_le (show (0 : ℝ) ≤ 16 * C₃ by positivity)
        linarith
      linarith
    exact h4T.trans hV0_lo
  set α : ℝ := Real.log (N : ℝ) / Real.log T with hα_def
  have hα0 : η / 2 ≤ α := by
    rw [hα_def, le_div_iff₀ hℓ0]
    have h := Real.log_le_log (Real.rpow_pos_of_pos hT0 _) hN_lo
    rw [Real.log_rpow hT0] at h
    linarith
  have hα1 : α ≤ 3 / (4 * (3 * σ - 1)) * (1 + η) := by
    rw [hα_def, div_le_iff₀ hℓ0]
    have h := Real.log_le_log hNpos hN_hi
    rw [Real.log_rpow hT0] at h
    linarith
  obtain ⟨k, hk2, hk_le, hk_lo, hk_hi⟩ := choose_power_k hσ0 hσ1 (by positivity) (by linarith) hα0 hα1
  rw [← hKmax] at hk_le
  have hk_pos : 0 < k := by omega
  have hNk_eq : ((N ^ k : ℕ) : ℝ) = T ^ ((k : ℝ) * α) := by
    rw [Nat.cast_pow, Real.rpow_def_of_pos hT0]
    have h1 : Real.log T * ((k : ℝ) * α) = (k : ℝ) * Real.log (N : ℝ) := by
      rw [hα_def]; field_simp
    rw [h1, ← Real.log_pow, Real.exp_log (by positivity)]
  have hNk_lo : T ^ (1 / (3 * σ - 1)) ≤ ((N ^ k : ℕ) : ℝ) := by
    rw [hNk_eq]; exact Real.rpow_le_rpow_of_exponent_le hT1 hk_lo
  have hNk_hi : ((N ^ k : ℕ) : ℝ) ≤ T ^ (3 / (2 * (3 * σ - 1)) + 2 * η) := by
    rw [hNk_eq]; exact Real.rpow_le_rpow_of_exponent_le hT1 hk_hi
  set B_V : ℝ := (K_max : ℝ) * (36 * max C₃ 1) ^ K_max with hBV_def
  have hKmax2 : 2 ≤ K_max := by rw [hKmax]; exact le_max_left _ _
  have hBV1 : 1 ≤ B_V := by
    have h1 : (1 : ℝ) ≤ (K_max : ℝ) := by exact_mod_cast (by omega : 1 ≤ K_max)
    have h2 : (1 : ℝ) ≤ (36 * max C₃ 1) ^ K_max :=
      one_le_pow₀ (by linarith [le_max_right C₃ 1])
    exact one_le_mul_of_one_le_of_one_le h1 h2
  set V₁ : ℝ := (V₀ / 6) ^ k / (k : ℝ) with hV₁_def
  have hV₁0 : 0 < V₁ := by positivity
  have hV₁_inv : 1 / V₁ ≤ B_V * Real.log T ^ K_max := by
    have heq : 1 / V₁ = (k : ℝ) * (12 * C₃ * (J : ℝ)) ^ k := by
      have hV06 : V₀ / 6 = (12 * C₃ * (J : ℝ))⁻¹ := by
        rw [hV₀_def, div_div, one_div]; congr 1; ring
      rw [hV₁_def, hV06, inv_pow, one_div, inv_div, div_inv_eq_mul]
    rw [heq]
    have hbase : 12 * C₃ * (J : ℝ) ≤ 36 * max C₃ 1 * Real.log T := by
      have hC : C₃ ≤ max C₃ 1 := le_max_left _ _
      have h1 : 12 * C₃ * (J : ℝ) ≤ 12 * max C₃ 1 * (3 * Real.log T) :=
        mul_le_mul (by linarith) hJ_le (Nat.cast_nonneg _) (by positivity)
      linarith
    have hbase1 : 1 ≤ 36 * max C₃ 1 * Real.log T := by
      have h1 : (1 : ℝ) ≤ 36 * max C₃ 1 := by linarith [le_max_right C₃ 1]
      exact one_le_mul_of_one_le_of_one_le h1 hℓ1
    calc (k : ℝ) * (12 * C₃ * (J : ℝ)) ^ k
        ≤ (K_max : ℝ) * (36 * max C₃ 1 * Real.log T) ^ k :=
          mul_le_mul (by exact_mod_cast hk_le) (pow_le_pow_left₀ (by positivity) hbase k)
            (by positivity) (by positivity)
      _ ≤ (K_max : ℝ) * (36 * max C₃ 1 * Real.log T) ^ K_max :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase1 hk_le) (by positivity)
      _ = B_V * Real.log T ^ K_max := by rw [mul_pow, hBV_def]; ring
  set d : ℕ → ℕ → ℂ := fun r n =>
    if n ∈ Finset.Ioc N (2 * N) then a₀ n * ((Real.log ((n : ℝ) / N) ^ r : ℝ) : ℂ) else 0
  have hd_bd : ∀ r n, 0 < n → ‖d r n‖ ≤ (n.divisors.card : ℝ) := by
    intro r n _
    dsimp only [d]
    split_ifs with hn
    · obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
      have hratio1 : (1 : ℝ) ≤ (n : ℝ) / N := (one_le_div hNpos).mpr (by exact_mod_cast hn1.le)
      have hratio2 : (n : ℝ) / N ≤ 2 := (div_le_iff₀ hNpos).mpr (by exact_mod_cast hn2)
      have hlog0 : 0 ≤ Real.log ((n : ℝ) / N) := Real.log_nonneg hratio1
      have hlog1 : Real.log ((n : ℝ) / N) ≤ 1 :=
        (Real.log_le_log (by linarith) hratio2).trans (by linarith [Real.log_two_lt_d9])
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hlog0 r)]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hlog0 hlog1)).trans (ha₀ n)
    · simp
  set powC : ℕ → ℕ → ℂ := fun r m =>
    ∑ p ∈ (Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc N (2 * N))).filter
        (fun p => (∏ x : Fin k, p x) = m),
      ∏ x : Fin k, d r (p x)
  have hcov : S' ⊆ (Finset.range R).biUnion (fun r => (Finset.range k).biUnion (fun q =>
      S'.filter (fun idx =>
        V₁ ≤ ‖∑ m ∈ Finset.Ioc (2 ^ q * N ^ k) (2 * (2 ^ q * N ^ k)),
          (powC r m * (m : ℂ) ^ (-(σ : ℂ))) * (m : ℂ) ^ (-((ρ idx).im : ℂ) * Complex.I)‖))) :=
    typeI_single_block_cover hN hR1 hk_pos hV₀0 a₀ herr_bd S' ρ
      (fun idx hidx => by obtain ⟨h1, h2, -, -⟩ := hρ idx hidx; exact ⟨h1, by linarith only [h2, hσ0]⟩)
      hbig
  set B_sub : ℝ := (528 * C₁ * A ^ 6 * (2 : ℝ) ^ K_max * B_V ^ 6) *
      Real.log T ^ (6 * K_max + 2) * T ^ (3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 100)
  have hpart : ∀ r ∈ Finset.range R, ∀ q ∈ Finset.range k,
      ((S'.filter (fun idx =>
        V₁ ≤ ‖∑ m ∈ Finset.Ioc (2 ^ q * N ^ k) (2 * (2 ^ q * N ^ k)),
          (powC r m * (m : ℂ) ^ (-(σ : ℂ))) * (m : ℂ) ^ (-((ρ idx).im : ℂ) * Complex.I)‖)).card : ℝ) ≤
        B_sub := by
    intro r _ q hq
    set F := S'.filter (fun idx =>
      V₁ ≤ ‖∑ m ∈ Finset.Ioc (2 ^ q * N ^ k) (2 * (2 ^ q * N ^ k)),
        (powC r m * (m : ℂ) ^ (-(σ : ℂ))) * (m : ℂ) ^ (-((ρ idx).im : ℂ) * Complex.I)‖)
    have hinj : Set.InjOn (fun idx => (ρ idx).im) F := by
      intro i hi j hj hij
      by_contra hne
      have := hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hne
      dsimp only at hij
      rw [hij, sub_self, abs_zero] at this; linarith
    have hcard := Finset.card_image_of_injOn hinj
    rw [← hcard]
    set M : ℕ := 2 ^ q * N ^ k
    have hM1 : 1 ≤ M := Nat.mul_pos (pow_pos (by omega) q) (pow_pos hN k)
    have hM_lo : T ^ (1 / (3 * σ - 1)) ≤ (M : ℝ) := by
      refine hNk_lo.trans ?_
      exact_mod_cast Nat.le_mul_of_pos_left (N ^ k) (pow_pos (by omega) q)
    have hM_hi : (M : ℝ) ≤ (2 : ℝ) ^ K_max * T ^ (3 / (2 * (3 * σ - 1)) + 2 * η) := by
      have hqK : q ≤ K_max := le_trans (Finset.mem_range.mp hq).le hk_le
      calc (M : ℝ) = (2 : ℝ) ^ q * ((N ^ k : ℕ) : ℝ) := by push_cast [M]; rfl
        _ ≤ (2 : ℝ) ^ K_max * T ^ (3 / (2 * (3 * σ - 1)) + 2 * η) :=
            mul_le_mul (pow_le_pow_right₀ (by norm_num) hqK) hNk_hi (by positivity) (by positivity)
    exact typeI_subblock_huxley hC₁ hA hBV1 hσ0 hσ1 hT hε'0 hε'1 hHux hM1 hM_lo hM_hi
      (powC r) (fun m hm => hPowBd k N m (d r) hk_le hm (hd_bd r))
      hV₁0 hV₁_inv (F.image (fun idx => (ρ idx).im))
      (fun t ht => by
        obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨-, -, h3, h4⟩ := hρ idx (Finset.mem_filter.mp hidx).1
        exact ⟨h3, h4⟩)
      (fun t₁ ht₁ t₂ ht₂ hne => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht₁
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht₂
        exact hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
          (fun h => hne (h ▸ rfl)))
      (fun t ht => by
        obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp ht
        exact (Finset.mem_filter.mp hidx).2)
  have hnat : S'.card ≤ ∑ r ∈ Finset.range R, ∑ q ∈ Finset.range k,
      (S'.filter (fun idx =>
        V₁ ≤ ‖∑ m ∈ Finset.Ioc (2 ^ q * N ^ k) (2 * (2 ^ q * N ^ k)),
          (powC r m * (m : ℂ) ^ (-(σ : ℂ))) * (m : ℂ) ^ (-((ρ idx).im : ℂ) * Complex.I)‖)).card :=
    (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
  calc (S'.card : ℝ)
      ≤ ∑ r ∈ Finset.range R, ∑ q ∈ Finset.range k,
          ((S'.filter (fun idx =>
            V₁ ≤ ‖∑ m ∈ Finset.Ioc (2 ^ q * N ^ k) (2 * (2 ^ q * N ^ k)),
              (powC r m * (m : ℂ) ^ (-(σ : ℂ))) *
                (m : ℂ) ^ (-((ρ idx).im : ℂ) * Complex.I)‖)).card : ℝ) := by exact_mod_cast hnat
    _ ≤ ∑ _r ∈ Finset.range R, ∑ _q ∈ Finset.range k, B_sub :=
        Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun q hq => hpart r hr q hq
    _ = (R : ℝ) * (k : ℝ) * B_sub := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_range,
          nsmul_eq_mul, nsmul_eq_mul]; ring
    _ ≤ (20 * Real.log T) * (K_max : ℝ) * B_sub := by
        have hB0 : 0 ≤ B_sub := by positivity
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hR_le (by exact_mod_cast hk_le) (Nat.cast_nonneg _) (by positivity)) hB0
    _ = (10560 * (K_max : ℝ) * C₁ * A ^ 6 * (2 : ℝ) ^ K_max * B_V ^ 6) *
          Real.log T ^ (6 * K_max + 3) * T ^ (3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 100) := by
        simp only [B_sub, pow_succ]; ring

private lemma typeI_huxley_count {C₁ C₃ A σ T ε' : ℝ}
    (hC₁ : 0 < C₁) (hC₃ : 0 < C₃) (hA : 1 ≤ A)
    (hσ0 : 4 / 5 ≤ σ) (hσ1 : σ ≤ 1) (hT : 25 ≤ T)
    (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1 / 100)
    (hT_tay : 48 * C₃ * Real.log T ≤ T)
    (hHux : ∀ (T' : ℝ) (N' : ℕ) (a : ℕ → ℂ) (S : Finset ℝ) (V : ℝ),
      2 ≤ T' → 1 ≤ N' → 0 < V →
      (∀ t ∈ S, |t| ≤ T') →
      (∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      (∀ t ∈ S,
        V ≤ ‖∑ n ∈ Finset.Ioc N' (2 * N'), a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖) →
      (S.card : ℝ) ≤
        C₁ * (Real.log T') ^ 2 *
          ((∑ n ∈ Finset.Ioc N' (2 * N'), ‖a n‖ ^ 2) * (N' : ℝ) / V ^ 2 +
           (∑ n ∈ Finset.Ioc N' (2 * N'), ‖a n‖ ^ 2) ^ 3 * (N' : ℝ) * T' / V ^ 6))
    {K_max : ℕ} (hKmax : K_max = max 2 ⌈2 / (ε' / 200)⌉₊)
    (hPowBd : ∀ (k N m : ℕ) (d : ℕ → ℂ),
      k ≤ K_max → 0 < m →
      (∀ n : ℕ, 0 < n → ‖d n‖ ≤ (n.divisors.card : ℝ)) →
      ‖∑ p ∈ (Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc N (2 * N))).filter
          (fun p => (∏ x : Fin k, p x) = m),
        ∏ x : Fin k, d (p x)‖ ≤ A * (m : ℝ) ^ (ε' / 200))
    {X0 Zn : ℕ} (hX0 : 1 ≤ X0) (hX0Z : X0 ≤ Zn)
    (hX0_lo : T ^ ((ε' / 200) / 2) ≤ (X0 : ℝ))
    (hZn_hi : (Zn : ℝ) ≤ T ^ (3 / (4 * (3 * σ - 1)) * (1 + ε' / 200)))
    (hZn_T : (Zn : ℝ) ≤ T)
    (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ C₃ * (ArithmeticFunction.sigma 0 n : ℝ))
    (S : Finset ℕ) (ρ : ℕ → ℂ)
    (hρ : ∀ k ∈ S, σ ≤ (ρ k).re ∧ (ρ k).re ≤ 1 ∧ T < (ρ k).im ∧ (ρ k).im ≤ 2 * T ∧
      (k : ℝ) < (ρ k).im ∧ (ρ k).im ≤ k + 1)
    (hbig : ∀ k ∈ S, 1 / 2 ≤ ‖∑ n ∈ Finset.Ioc X0 Zn, c n * (n : ℂ) ^ (-ρ k)‖) :
    (S.card : ℝ) ≤
      (63360 * (K_max : ℝ) * C₁ * A ^ 6 * (2 : ℝ) ^ K_max *
          ((K_max : ℝ) * (36 * max C₃ 1) ^ K_max) ^ 6) *
        Real.log T ^ (6 * K_max + 4) * T ^ (3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 100) := by
  set J := Nat.log 2 Zn + 1 with hJ_def
  have hJ1 : 1 ≤ J := Nat.succ_pos _
  have hJ_le : (J : ℝ) ≤ 3 * Real.log T := by
    have h1 := natlog_le (le_trans hX0 hX0Z)
    have h2 : Real.log Zn ≤ Real.log T :=
      Real.log_le_log (by exact_mod_cast le_trans hX0 hX0Z) hZn_T
    have hℓ1 : 1 ≤ Real.log T := one_le_log (by linarith)
    push_cast [hJ_def]; linarith
  have hC : (C₃ : ℂ) ≠ 0 := by exact_mod_cast hC₃.ne'
  set a₀ : ℕ → ℂ := fun n => if n ≤ Zn then c n / (C₃ : ℂ) else 0
  have ha₀ : ∀ n, ‖a₀ n‖ ≤ (n.divisors.card : ℝ) := fun n => by
    dsimp only [a₀]
    split_ifs
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hC₃.le, div_le_iff₀ hC₃]
      have hsig : (ArithmeticFunction.sigma 0 n : ℝ) = (n.divisors.card : ℝ) := by
        simp [ArithmeticFunction.sigma_apply]
      rw [← hsig]; linarith [hc n]
    · simp
  set G : ℕ → ℂ → ℂ := fun j s =>
    ∑ n ∈ Finset.Ioc (X0 * 2 ^ j) (2 * (X0 * 2 ^ j)), a₀ n * (n : ℂ) ^ (-s)
  have hsplit : ∀ s, ∑ n ∈ Finset.Ioc X0 Zn, c n * (n : ℂ) ^ (-s) =
      (C₃ : ℂ) * ∑ j ∈ Finset.range J, G j s := by
    intro s
    have hZJ : Zn ≤ X0 * 2 ^ J := by
      have h1 : Zn < 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num) Zn
      have h2 : 2 ^ J ≤ X0 * 2 ^ J := Nat.le_mul_of_pos_left _ hX0
      omega
    have hz : ∀ n ∈ Finset.Ioc X0 (X0 * 2 ^ J), n ∉ Finset.Ioc X0 Zn →
        (C₃ : ℂ) * (a₀ n * (n : ℂ) ^ (-s)) = 0 := by
      intro n hn hn'
      have : ¬ n ≤ Zn := fun h => hn' (Finset.mem_Ioc.2 ⟨(Finset.mem_Ioc.1 hn).1, h⟩)
      simp only [a₀, if_neg this]; ring
    have e1 : ∑ n ∈ Finset.Ioc X0 Zn, c n * (n : ℂ) ^ (-s) =
        ∑ n ∈ Finset.Ioc X0 (X0 * 2 ^ J), (C₃ : ℂ) * (a₀ n * (n : ℂ) ^ (-s)) := by
      rw [← Finset.sum_subset (Finset.Ioc_subset_Ioc_right hZJ) hz]
      refine Finset.sum_congr rfl fun n hn => ?_
      have : n ≤ Zn := (Finset.mem_Ioc.1 hn).2
      simp only [a₀, if_pos this]; field_simp
    have hmono : Monotone fun j : ℕ => X0 * 2 ^ j := fun i j hij =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hij)
    have e2 := sum_Ioc_split (fun n => (C₃ : ℂ) * (a₀ n * (n : ℂ) ^ (-s)))
      (fun j : ℕ => X0 * 2 ^ j) hmono J
    simp only [pow_zero, mul_one] at e2
    rw [e1, e2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, show X0 * 2 ^ (j + 1) = 2 * (X0 * 2 ^ j) by ring]
  set V₀ : ℝ := 1 / (2 * C₃ * (J : ℝ))
  have hV₀0 : 0 < V₀ := by positivity
  have hexists : ∀ k ∈ S, ∃ j ∈ Finset.range J, V₀ ≤ ‖G j (ρ k)‖ := by
    intro k hk
    by_contra hne
    push Not at hne
    have h1 := hbig k hk
    rw [hsplit] at h1
    have h2 : ‖(C₃ : ℂ) * ∑ j ∈ Finset.range J, G j (ρ k)‖ ≤
        C₃ * ∑ j ∈ Finset.range J, ‖G j (ρ k)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hC₃.le]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hC₃.le
    have h3 : ∑ j ∈ Finset.range J, ‖G j (ρ k)‖ < ∑ _j ∈ Finset.range J, V₀ :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ hne
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
    have h4 := mul_lt_mul_of_pos_left h3 hC₃
    have h5 : C₃ * ((J : ℝ) * V₀) = 1 / 2 := by simp only [V₀]; field_simp
    linarith
  have hcov : S ⊆ (Finset.range J).biUnion (fun j => (Finset.range 2).biUnion
      (fun p => S.filter (fun k => k % 2 = p ∧ V₀ ≤ ‖G j (ρ k)‖))) := by
    intro k hk
    obtain ⟨j, hj, hjk⟩ := hexists k hk
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
    exact ⟨j, Finset.mem_range.1 hj, k % 2, Nat.mod_lt _ (by norm_num), hk, rfl, hjk⟩
  set B_blk : ℝ := (10560 * (K_max : ℝ) * C₁ * A ^ 6 * (2 : ℝ) ^ K_max *
      ((K_max : ℝ) * (36 * max C₃ 1) ^ K_max) ^ 6) *
    Real.log T ^ (6 * K_max + 3) * T ^ (3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 100)
  have hB0 : 0 ≤ B_blk := by
    have hℓ0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    positivity
  have hpart : ∀ j p, ((S.filter (fun k => k % 2 = p ∧ V₀ ≤ ‖G j (ρ k)‖)).card : ℝ) ≤ B_blk := by
    intro j p
    set S' := S.filter (fun k => k % 2 = p ∧ V₀ ≤ ‖G j (ρ k)‖)
    rcases S'.eq_empty_or_nonempty with he | ⟨k0, hk0⟩
    · rw [he]; simpa using hB0
    have hk0' := Finset.mem_filter.1 hk0
    have hpos : 0 < ‖G j (ρ k0)‖ := lt_of_lt_of_le hV₀0 hk0'.2.2
    have hne : G j (ρ k0) ≠ 0 := norm_pos_iff.1 hpos
    obtain ⟨n, hn, hn0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hnZ : n ≤ Zn := by
      by_contra h
      apply hn0
      simp only [a₀, if_neg h, zero_mul]
    have hNZ : X0 * 2 ^ j ≤ Zn := le_trans (Finset.mem_Ioc.1 hn).1.le hnZ
    have hN1 : 1 ≤ X0 * 2 ^ j := Nat.mul_pos hX0 (pow_pos (by omega) j)
    have hN_lo : T ^ ((ε' / 200) / 2) ≤ ((X0 * 2 ^ j : ℕ) : ℝ) :=
      hX0_lo.trans (Nat.cast_le.2 (Nat.le_mul_of_pos_right _ (by positivity)))
    have hN_hi : ((X0 * 2 ^ j : ℕ) : ℝ) ≤ T ^ (3 / (4 * (3 * σ - 1)) * (1 + ε' / 200)) :=
      (Nat.cast_le.2 hNZ).trans hZn_hi
    have hN_T : ((X0 * 2 ^ j : ℕ) : ℝ) ≤ T := (Nat.cast_le.2 hNZ).trans hZn_T
    exact typeI_single_block_huxley hC₁ hC₃ hA hσ0 hσ1 hT hε'0 hε'1 hT_tay hHux hKmax hPowBd
      hN1 hJ1 hJ_le hN_lo hN_hi hN_T a₀ ha₀ S' ρ
      (fun idx hidx => by
        obtain ⟨h1, h2, h3, h4, -, -⟩ := hρ idx (Finset.mem_filter.1 hidx).1
        exact ⟨h1, h2, h3, h4⟩)
      (fun i hi j' hj' hij => by
        have hp : i % 2 = j' % 2 := by
          rw [(Finset.mem_filter.1 hi).2.1, (Finset.mem_filter.1 hj').2.1]
        obtain ⟨-, -, -, -, a1, a2⟩ := hρ i (Finset.mem_filter.1 hi).1
        obtain ⟨-, -, -, -, b1, b2⟩ := hρ j' (Finset.mem_filter.1 hj').1
        exact sep_aux (γ := fun k => (ρ k).im) ⟨a1, a2⟩ ⟨b1, b2⟩ hij hp)
      (fun idx hidx => (Finset.mem_filter.1 hidx).2.2)
  have hnat : S.card ≤ ∑ j ∈ Finset.range J, ∑ p ∈ Finset.range 2,
      (S.filter (fun k => k % 2 = p ∧ V₀ ≤ ‖G j (ρ k)‖)).card :=
    (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
  calc (S.card : ℝ) ≤ ∑ j ∈ Finset.range J, ∑ p ∈ Finset.range 2,
        ((S.filter (fun k => k % 2 = p ∧ V₀ ≤ ‖G j (ρ k)‖)).card : ℝ) := by exact_mod_cast hnat
    _ ≤ ∑ _j ∈ Finset.range J, ∑ _p ∈ Finset.range 2, B_blk :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun p _ => hpart j p
    _ = 2 * (J : ℝ) * B_blk := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_range,
          nsmul_eq_mul, nsmul_eq_mul]; push_cast; ring
    _ ≤ 2 * (3 * Real.log T) * B_blk := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ_le (by norm_num)) hB0
    _ = (63360 * (K_max : ℝ) * C₁ * A ^ 6 * (2 : ℝ) ^ K_max *
          ((K_max : ℝ) * (36 * max C₃ 1) ^ K_max) ^ 6) *
        Real.log T ^ (6 * K_max + 4) * T ^ (3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 100) := by
        simp only [B_blk, pow_succ]; ring

end TypeIHuxley

/- ### Section 5: Band assembly -/

section BandAssembly

open Complex

private lemma typeII_combined_bound {C₂ C₃ C₄ σ T ε' : ℝ}
    (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hC₄ : 0 < C₄)
    (hσ0 : 4 / 5 ≤ σ) (hσ1 : σ ≤ 1) (hT : 25 ≤ T)
    (hε'0 : 0 < ε') (_hε'1 : ε' ≤ 1 / 100)
    (hTw : 16 * (4 : ℝ) ^ (1 / 6 : ℝ) * C₃ * C₄ * (160 / ε') ^ 2 + 1 ≤ T ^ (ε' / 80))
    (hMom : ∫ t in (0 : ℝ)..3 * T, ‖riemannZeta (1 / 2 + Complex.I * t)‖ ^ 4 ≤
      C₂ * (3 * T) * Real.log (3 * T) ^ 4)
    (hWeyl : ∀ t : ℝ,
      ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C₄ * (|t| + 2) ^ (1 / 6 : ℝ) * Real.log (|t| + 2))
    {K_max X0 : ℕ} (hKmax2 : 2 ≤ K_max) (hX0 : 1 ≤ X0) (hX0X : (X0 : ℝ) ≤ T ^ (ε' / 200))
    (O₂ : Finset ℕ) (γ : ℕ → ℝ)
    (hOK : ∀ k ∈ O₂, ⌊T⌋₊ ≤ k ∧ k ≤ ⌊2 * T⌋₊)
    (hγ : ∀ k ∈ O₂, (k : ℝ) < γ k ∧ γ k ≤ k + 1 ∧ T < γ k ∧ γ k ≤ 2 * T)
    (hdet2 : ∀ k ∈ O₂, 1 / 2 ≤ C₃ * T ^ (3 / (4 * (3 * σ - 1)) * (1 / 2 - σ)) *
      ∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)),
        ‖riemannZeta (1 / 2 + Complex.I * t) * ∑ n ∈ Finset.Icc 1 X0,
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖) :
    (O₂.card : ℝ) ≤
      (2 ^ 20 * C₂ * C₃ ^ 4) * Real.log T ^ (6 * K_max + 4) *
        T ^ (3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 5) := by
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hℓ1 : 1 ≤ Real.log T := one_le_log (by linarith)
  have h3σ : (7 / 5 : ℝ) ≤ 3 * σ - 1 := by linarith
  have h3σ_ne : 3 * σ - 1 ≠ 0 := by linarith
  set θ : ℝ := 3 / (4 * (3 * σ - 1)) with hθ_def
  set W : ℝ := T ^ (θ * (1 / 2 - σ)) with hW_def
  have hW0 : 0 < W := Real.rpow_pos_of_pos hT0 _
  by_cases hσ_mid : σ ≤ 5 / 6 + ε' / 4
  · have h1 := typeII_moment hC₂ hC₃ hW0 hT hMom X0 hX0 O₂ γ hOK hγ hdet2
    have hℓ_pow : Real.log T ^ 8 ≤ Real.log T ^ (6 * K_max + 4) :=
      pow_le_pow_right₀ hℓ1 (by omega)
    have hX4' : (X0 : ℝ) ^ 4 ≤ T ^ (4 * (ε' / 200)) := by
      calc (X0 : ℝ) ^ 4 ≤ (T ^ (ε' / 200)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hX0X 4
        _ = T ^ (4 * (ε' / 200)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; congr 1; push_cast; ring
    have hexp_mid : θ * (4 * (1 / 2 - σ)) + 1 + 4 * (ε' / 200) ≤
        3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 5 := by
      have hid : θ * (4 * (1 / 2 - σ)) + 1 - 3 * (1 - σ) / (3 * σ - 1) =
          (6 * σ - 5) / (2 * (3 * σ - 1)) := by
        rw [hθ_def]
        have h1 : 3 / (4 * (3 * σ - 1)) * (4 * (1 / 2 - σ)) =
            3 * (1 / 2 - σ) / (3 * σ - 1) := by field_simp [h3σ_ne]
        rw [h1, div_add_one h3σ_ne, ← sub_div]
        have h2 : (3 * (1 / 2 - σ) + (3 * σ - 1) - 3 * (1 - σ)) = (6 * σ - 5) / 2 := by ring
        rw [h2, div_div, mul_comm (2 : ℝ) (3 * σ - 1)]
      have hbd : (6 * σ - 5) / (2 * (3 * σ - 1)) ≤ 15 * ε' / 28 := by
        rw [div_le_iff₀ (by positivity)]
        have hnum : 6 * σ - 5 ≤ 3 * ε' / 2 := by linarith
        have hden : 15 * ε' / 28 * (2 * (3 * σ - 1)) ≥ 3 * ε' / 2 := by
          have : 3 * ε' / 2 = 15 * ε' / 28 * (2 * (7 / 5)) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      linarith
    have hTWX : T * W ^ 4 * (X0 : ℝ) ^ 4 ≤ T ^ (3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 5) := by
      have hTW : T * W ^ 4 = T ^ (θ * (4 * (1 / 2 - σ)) + 1) := by
        rw [Real.rpow_add hT0, Real.rpow_one, hW_def, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le,
          show θ * (1 / 2 - σ) * ((4 : ℕ) : ℝ) = θ * (4 * (1 / 2 - σ)) by push_cast; ring]
        ring
      calc T * W ^ 4 * (X0 : ℝ) ^ 4
          ≤ T ^ (θ * (4 * (1 / 2 - σ)) + 1) * T ^ (4 * (ε' / 200)) := by
            rw [hTW]; exact mul_le_mul_of_nonneg_left hX4' (by positivity)
        _ = T ^ (θ * (4 * (1 / 2 - σ)) + 1 + 4 * (ε' / 200)) := (Real.rpow_add hT0 _ _).symm
        _ ≤ T ^ (3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 5) :=
            Real.rpow_le_rpow_of_exponent_le hT1 hexp_mid
    calc (O₂.card : ℝ) ≤ (2 ^ 20 * C₂ * C₃ ^ 4) * Real.log T ^ 8 * (T * W ^ 4 * (X0 : ℝ) ^ 4) := h1
      _ ≤ (2 ^ 20 * C₂ * C₃ ^ 4) * Real.log T ^ (6 * K_max + 4) *
            T ^ (3 * (1 - σ) / (3 * σ - 1) + 3 * ε' / 5) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hℓ_pow (by positivity)) hTWX (by positivity)
            (by positivity)
  · push Not at hσ_mid
    have hsmall : 8 * (4 : ℝ) ^ (1 / 6 : ℝ) * C₃ * C₄ * W * (X0 : ℝ) *
        T ^ (1 / 6 : ℝ) * Real.log T ^ 2 < 1 / 2 := by
      have hWXT : W * (X0 : ℝ) * T ^ (1 / 6 : ℝ) ≤ T ^ (-(ε' / 40)) := by
        have h1 : W * (X0 : ℝ) * T ^ (1 / 6 : ℝ) ≤ W * T ^ (ε' / 200) * T ^ (1 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX0X hW0.le) (by positivity)
        have h2 : W * T ^ (ε' / 200) * T ^ (1 / 6 : ℝ) =
            T ^ (θ * (1 / 2 - σ) + ε' / 200 + 1 / 6) := by
          rw [hW_def, ← Real.rpow_add hT0, ← Real.rpow_add hT0]
        have hexp : θ * (1 / 2 - σ) + ε' / 200 + 1 / 6 ≤ -(ε' / 40) := by
          have hid : θ * (1 / 2 - σ) + 1 / 6 = (5 - 6 * σ) / (24 * (3 * σ - 1)) := by
            rw [hθ_def]
            have h24 : (24 * (3 * σ - 1) : ℝ) ≠ 0 := by positivity
            rw [div_mul_eq_mul_div, div_add_div _ _ (by positivity) (by norm_num)]
            field_simp [h3σ_ne]; ring
          have hneg : (5 - 6 * σ) / (24 * (3 * σ - 1)) ≤ -(ε' / 32) := by
            rw [div_le_iff₀ (by positivity)]
            have hnum : 5 - 6 * σ ≤ -(3 * ε' / 2) := by linarith
            have hden : -(3 * ε' / 2) ≤ -(ε' / 32) * (24 * (3 * σ - 1)) := by
              have h3le : 3 * σ - 1 ≤ 2 := by linarith
              have : -(3 * ε' / 2) = -(ε' / 32) * (24 * 2) := by ring
              rw [this]
              have hle : (ε' / 32) * (24 * (3 * σ - 1)) ≤ (ε' / 32) * (24 * 2) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              linarith
            linarith
          linarith
        exact h1.trans (h2.le.trans (Real.rpow_le_rpow_of_exponent_le hT1 hexp))
      have hℓ2 := log_pow_le hT1 (by positivity : 0 < ε' / 80) 2 (by norm_num)
      rw [show ((2 : ℕ) : ℝ) / (ε' / 80) = 160 / ε' by field_simp; norm_num] at hℓ2
      have hprod : T ^ (-(ε' / 40)) * Real.log T ^ 2 ≤ (160 / ε') ^ 2 * T ^ (-(ε' / 80)) := by
        calc T ^ (-(ε' / 40)) * Real.log T ^ 2
            ≤ T ^ (-(ε' / 40)) * ((160 / ε') ^ 2 * T ^ (ε' / 80)) :=
              mul_le_mul_of_nonneg_left hℓ2 (by positivity)
          _ = (160 / ε') ^ 2 * (T ^ (-(ε' / 40)) * T ^ (ε' / 80)) := by ring
          _ = (160 / ε') ^ 2 * T ^ (-(ε' / 80)) := by
              rw [← Real.rpow_add hT0]; congr 2; ring
      have hlt_w : 16 * (4 : ℝ) ^ (1 / 6 : ℝ) * C₃ * C₄ * (160 / ε') ^ 2 < T ^ (ε' / 80) := by
        linarith
      have hmain : 8 * (4 : ℝ) ^ (1 / 6 : ℝ) * C₃ * C₄ * W * (X0 : ℝ) *
          T ^ (1 / 6 : ℝ) * Real.log T ^ 2 ≤
          (8 * (4 : ℝ) ^ (1 / 6 : ℝ) * C₃ * C₄ * (160 / ε') ^ 2) * T ^ (-(ε' / 80)) := by
        calc 8 * (4 : ℝ) ^ (1 / 6 : ℝ) * C₃ * C₄ * W * (X0 : ℝ) * T ^ (1 / 6 : ℝ) * Real.log T ^ 2
            = 8 * (4 : ℝ) ^ (1 / 6 : ℝ) * C₃ * C₄ *
                (W * (X0 : ℝ) * T ^ (1 / 6 : ℝ) * Real.log T ^ 2) := by ring
          _ ≤ 8 * (4 : ℝ) ^ (1 / 6 : ℝ) * C₃ * C₄ * (T ^ (-(ε' / 40)) * Real.log T ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hWXT (sq_nonneg _))
                (by positivity)
          _ ≤ 8 * (4 : ℝ) ^ (1 / 6 : ℝ) * C₃ * C₄ *
                ((160 / ε') ^ 2 * T ^ (-(ε' / 80))) :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
          _ = (8 * (4 : ℝ) ^ (1 / 6 : ℝ) * C₃ * C₄ * (160 / ε') ^ 2) * T ^ (-(ε' / 80)) := by
              ring
      have hTpos_e : 0 < T ^ (ε' / 80) := Real.rpow_pos_of_pos hT0 _
      have hinv : T ^ (-(ε' / 80)) = (T ^ (ε' / 80))⁻¹ := Real.rpow_neg hT0.le _
      have hlt2 : (8 * (4 : ℝ) ^ (1 / 6 : ℝ) * C₃ * C₄ * (160 / ε') ^ 2) * T ^ (-(ε' / 80)) <
          1 / 2 := by
        rw [hinv, ← div_eq_mul_inv, div_lt_iff₀ hTpos_e]
        linarith
      exact hmain.trans_lt hlt2
    have hemp := typeII_weyl_empty hC₃ hC₄ hW0.le hT hWeyl X0 O₂ γ
      (fun k hk => by obtain ⟨-, -, a, b⟩ := hγ k hk; exact ⟨a, b⟩)
      hdet2 hsmall
    rw [hemp]; simp; positivity

private lemma band_bound_pointwise
    {A_rvm C₁ C₂ C₃ C₄ A_pow σ T ε' : ℝ}
    (hA_rvm : 0 < A_rvm) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hC₄ : 0 < C₄)
    (hA_pow : 1 ≤ A_pow)
    (hσ0 : 4 / 5 ≤ σ) (hσ1 : σ ≤ 1) (hT25 : 25 ≤ T)
    (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1 / 100)
    (hX2 : 2 ≤ T ^ ((ε' / 200) / 2))
    (hT_tay : 48 * C₃ * Real.log T ≤ T)
    (hTw : 16 * (4 : ℝ) ^ (1 / 6 : ℝ) * C₃ * C₄ * (160 / ε') ^ 2 + 1 ≤ T ^ (ε' / 80))
    (hRvM : ∀ k : ℕ,
      (Complex.zeroCountOn riemannZeta
        {z : ℂ | 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ (k : ℝ) < z.im ∧ z.im ≤ k + 1} : ℝ) ≤
        A_rvm * Real.log (k + 3))
    (hHux : ∀ (T' : ℝ) (N : ℕ) (a : ℕ → ℂ) (S : Finset ℝ) (V : ℝ),
      2 ≤ T' → 1 ≤ N → 0 < V →
      (∀ t ∈ S, |t| ≤ T') →
      (∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      (∀ t ∈ S,
        V ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖) →
      (S.card : ℝ) ≤
        C₁ * (Real.log T') ^ 2 *
          ((∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2) * (N : ℝ) / V ^ 2 +
           (∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2) ^ 3 * (N : ℝ) * T' / V ^ 6))
    (hMom : ∫ t in (0 : ℝ)..3 * T, ‖riemannZeta (1 / 2 + Complex.I * t)‖ ^ 4 ≤
      C₂ * (3 * T) * Real.log (3 * T) ^ 4)
    (hWeyl : ∀ t : ℝ,
      ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C₄ * (|t| + 2) ^ (1 / 6 : ℝ) * Real.log (|t| + 2))
    {K_max : ℕ} (hKmax_def : K_max = max 2 ⌈2 / (ε' / 200)⌉₊)
    (hPowBd : ∀ (k N m : ℕ) (d : ℕ → ℂ),
      k ≤ K_max → 0 < m →
      (∀ n : ℕ, 0 < n → ‖d n‖ ≤ (n.divisors.card : ℝ)) →
      ‖∑ p ∈ (Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc N (2 * N))).filter
          (fun p => (∏ x : Fin k, p x) = m),
        ∏ x : Fin k, d (p x)‖ ≤ A_pow * (m : ℝ) ^ (ε' / 200))
    (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ C₃ * (ArithmeticFunction.sigma 0 n : ℝ))
    (hdet : ∀ ρ : ℂ, riemannZeta ρ = 0 → 1 / 2 + ε' / 200 ≤ ρ.re →
      T ^ (ε' / 200) ≤ ρ.im → T ^ (3 / (4 * (3 * σ - 1))) ≤ ρ.im ^ 2 →
      1 ≤ ‖∑ n ∈ Finset.Ioc ⌊T ^ (ε' / 200)⌋₊
            ⌊(T ^ (3 / (4 * (3 * σ - 1)))) ^ (1 + ε' / 200)⌋₊, c n * (n : ℂ) ^ (-ρ)‖ +
        C₃ * (T ^ (3 / (4 * (3 * σ - 1)))) ^ (1 / 2 - ρ.re) *
          ∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im),
            ‖riemannZeta (1 / 2 + Complex.I * t) *
              ∑ n ∈ Finset.Icc 1 ⌊T ^ (ε' / 200)⌋₊,
                ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖) :
    (Complex.zeroCountOn riemannZeta
      {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} : ℝ) ≤
      (2 * A_rvm *
        (63360 * (K_max : ℝ) * C₁ * A_pow ^ 6 * (2 : ℝ) ^ K_max *
            ((K_max : ℝ) * (36 * max C₃ 1) ^ K_max) ^ 6 +
          2 ^ 20 * C₂ * C₃ ^ 4) *
        (((6 * K_max + 5 : ℕ) : ℝ) / (2 * ε' / 5)) ^ (6 * K_max + 5)) *
        T ^ (3 * (1 - σ) / (3 * σ - 1) + ε') := by
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hKmax2 : 2 ≤ K_max := by rw [hKmax_def]; exact le_max_left _ _
  set η : ℝ := ε' / 200 with hη_def
  set ℓ := Real.log T with hℓ_def
  have hℓ1 : 1 ≤ ℓ := one_le_log (by linarith)
  set θ : ℝ := 3 / (4 * (3 * σ - 1)) with hθ_def
  have hθ_lo : 3 / 8 ≤ θ := by
    rw [hθ_def, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hθ_hi : θ ≤ 15 / 28 := by
    rw [hθ_def, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  set X : ℝ := T ^ η with hX_def
  set Y : ℝ := T ^ θ with hY_def
  have hXY : X ≤ Y := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hXT : X ≤ T := by
    calc X ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
      _ = T := Real.rpow_one T
  have hYT : Y ≤ T := by
    calc Y ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
      _ = T := Real.rpow_one T
  have hY1 : 1 ≤ Y := Real.one_le_rpow hT1 (by linarith)
  have hYη : Y ^ (1 + η) = T ^ (θ * (1 + η)) := by rw [hY_def, ← Real.rpow_mul hT0.le]
  have hYηT : Y ^ (1 + η) ≤ T := by
    rw [hYη]
    have hmul : θ * (1 + η) ≤ 1 := by
      have h1 : θ * (1 + η) ≤ (15 / 28) * (1 + 1 / 20000) :=
        mul_le_mul hθ_hi (by linarith) (by linarith) (by norm_num)
      linarith
    calc T ^ (θ * (1 + η)) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 hmul
      _ = T := Real.rpow_one T
  have hYYη : Y ≤ Y ^ (1 + η) := by
    calc Y = Y ^ (1 : ℝ) := (Real.rpow_one Y).symm
      _ ≤ Y ^ (1 + η) := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
  set X0 := ⌊X⌋₊
  set Zn := ⌊Y ^ (1 + η)⌋₊
  have hXsq : X = T ^ (η / 2) * T ^ (η / 2) := by
    rw [hX_def, ← Real.rpow_add hT0]; congr 1; ring
  have hX4 : 4 ≤ X := by
    rw [hXsq]
    have := mul_le_mul hX2 hX2 (by norm_num) (by linarith)
    linarith
  have hX0 : 1 ≤ X0 := Nat.le_floor (by norm_num; linarith)
  have hX0X : (X0 : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hX0l : X - 1 < X0 := by have := Nat.lt_floor_add_one X; linarith
  have hX0_lo : T ^ (η / 2) ≤ (X0 : ℝ) := by
    have h2 : 2 * T ^ (η / 2) ≤ T ^ (η / 2) * T ^ (η / 2) :=
      mul_le_mul_of_nonneg_right hX2 (by linarith)
    linarith
  have hX0Z : X0 ≤ Zn := Nat.floor_le_floor (hXY.trans hYYη)
  have hZnY : (Zn : ℝ) ≤ Y ^ (1 + η) := Nat.floor_le (by positivity)
  have hZnT : (Zn : ℝ) ≤ T := hZnY.trans hYηT
  have hocc := band_occ hRvM hA_rvm (by linarith : (1 / 2 : ℝ) ≤ σ) hT1
  set O := (Finset.Icc ⌊T⌋₊ ⌊2 * T⌋₊).filter (fun k : ℕ =>
    Complex.zeroCountOn riemannZeta ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} ∩
      {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) ≠ 0)
  have hex : ∀ k ∈ O, ∃ ρ ∈ ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} ∩
      {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}), riemannZeta ρ = 0 := fun k hk =>
    exists_zero (Finset.mem_filter.1 hk).2
  choose! ρ hρB hρz using hex
  have hP : ∀ k ∈ O, σ ≤ (ρ k).re ∧ (ρ k).re ≤ 1 ∧ T < (ρ k).im ∧ (ρ k).im ≤ 2 * T ∧
      (k : ℝ) < (ρ k).im ∧ (ρ k).im ≤ k + 1 := fun k hk => by
    obtain ⟨⟨a, b, c', d⟩, e, f⟩ := hρB k hk; exact ⟨a, b, c', d, e, f⟩
  have hOK : ∀ k ∈ O, ⌊T⌋₊ ≤ k ∧ k ≤ ⌊2 * T⌋₊ := fun k hk =>
    Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1
  set F : ℂ → ℂ := fun s => ∑ n ∈ Finset.Ioc X0 Zn, c n * (n : ℂ) ^ (-s)
  set O₁ := O.filter (fun k => 1 / 2 ≤ ‖F (ρ k)‖)
  set O₂ := O.filter (fun k => ¬ 1 / 2 ≤ ‖F (ρ k)‖)
  have hcard : (O.card : ℝ) = O₁.card + O₂.card := by
    rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not]
  set a0 : ℝ := 3 * (1 - σ) / (3 * σ - 1) with ha0_def
  set E : ℝ := T ^ (a0 + 3 * ε' / 5) with hE_def
  set K₁ : ℝ := 63360 * (K_max : ℝ) * C₁ * A_pow ^ 6 * (2 : ℝ) ^ K_max *
      ((K_max : ℝ) * (36 * max C₃ 1) ^ K_max) ^ 6
  set K₂ : ℝ := 2 ^ 20 * C₂ * C₃ ^ 4
  have hO₁c : (O₁.card : ℝ) ≤ K₁ * ℓ ^ (6 * K_max + 4) * E := by
    have hI := typeI_huxley_count hC₁ hC₃ hA_pow hσ0 hσ1 hT25 hε'0 hε'1 hT_tay hHux
      hKmax_def hPowBd hX0 hX0Z hX0_lo (by rw [← hYη]; exact hZnY) hZnT c hc O₁ ρ
      (fun k hk => hP k (Finset.mem_filter.1 hk).1)
      (fun k hk => (Finset.mem_filter.1 hk).2)
    refine hI.trans ?_
    have hE_le : T ^ (a0 + 3 * ε' / 100) ≤ E :=
      Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
    exact mul_le_mul_of_nonneg_left hE_le (by positivity)
  set W : ℝ := T ^ (θ * (1 / 2 - σ)) with hW_def
  have hdet2 : ∀ k ∈ O₂, 1 / 2 ≤ C₃ * W *
      ∫ t in ((ρ k).im - Real.log (ρ k).im)..((ρ k).im + Real.log (ρ k).im),
        ‖riemannZeta (1 / 2 + Complex.I * t) * ∑ n ∈ Finset.Icc 1 X0,
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖ := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
    obtain ⟨a, b, c', d, -, -⟩ := hP k hk1
    have hd' : 1 ≤ ‖F (ρ k)‖ + C₃ * Y ^ (1 / 2 - (ρ k).re) *
        ∫ t in ((ρ k).im - Real.log (ρ k).im)..((ρ k).im + Real.log (ρ k).im),
          ‖riemannZeta (1 / 2 + Complex.I * t) * ∑ n ∈ Finset.Icc 1 X0,
            ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖ :=
      hdet (ρ k) (hρz k hk1) (by linarith) (by linarith)
        (hYT.trans ((le_sq_of hT25 (by linarith)).trans (pow_le_pow_left₀ hT0.le c'.le 2)))
    have hI0 : 0 ≤ ∫ t in ((ρ k).im - Real.log (ρ k).im)..((ρ k).im + Real.log (ρ k).im),
        ‖riemannZeta (1 / 2 + Complex.I * t) * ∑ n ∈ Finset.Icc 1 X0,
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖ :=
      intervalIntegral.integral_nonneg (by
        have := Real.log_nonneg (show (1 : ℝ) ≤ (ρ k).im by linarith); linarith)
        (fun t _ => norm_nonneg _)
    have hYW : Y ^ (1 / 2 - (ρ k).re) ≤ W := by
      rw [hY_def, ← Real.rpow_mul hT0.le]
      exact Real.rpow_le_rpow_of_exponent_le hT1
        (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYW hC₃.le) hI0
    push Not at hk2
    linarith
  have hO₂c : (O₂.card : ℝ) ≤ K₂ * ℓ ^ (6 * K_max + 4) * E :=
    typeII_combined_bound hC₂ hC₃ hC₄ hσ0 hσ1 hT25 hε'0 hε'1 hTw hMom hWeyl hKmax2 hX0 hX0X
      O₂ (fun k => (ρ k).im) (fun k hk => hOK k (Finset.mem_filter.1 hk).1)
      (fun k hk => by
        obtain ⟨-, -, a, b, c', d⟩ := hP k (Finset.mem_filter.1 hk).1; exact ⟨c', d, a, b⟩)
      hdet2
  have hlog23 : Real.log (2 * T + 3) ≤ 2 * ℓ := by
    have h1 : 2 * T + 3 ≤ T ^ 2 := le_sq_of hT25 (by linarith)
    have := Real.log_le_log (by linarith) h1; rw [Real.log_pow] at this; push_cast at this
    exact this
  have hO_bd : (O.card : ℝ) ≤ (K₁ + K₂) * ℓ ^ (6 * K_max + 4) * E := by
    rw [hcard]; linarith
  set p : ℕ := 6 * K_max + 5
  have hℓp := log_pow_le hT1 (by positivity : 0 < 2 * ε' / 5) p (by omega)
  have hexp : T ^ (2 * ε' / 5) * E = T ^ (a0 + ε') := by
    rw [hE_def, ← Real.rpow_add hT0]; congr 1; ring
  calc (Complex.zeroCountOn riemannZeta
          {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} : ℝ)
      ≤ A_rvm * Real.log (2 * T + 3) * O.card := hocc
    _ ≤ A_rvm * (2 * ℓ) * ((K₁ + K₂) * ℓ ^ (6 * K_max + 4) * E) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlog23 hA_rvm.le) hO_bd (Nat.cast_nonneg _)
          (by positivity)
    _ = 2 * A_rvm * (K₁ + K₂) * E * ℓ ^ p := by simp only [p, pow_succ]; ring
    _ ≤ 2 * A_rvm * (K₁ + K₂) * E * (((p : ℝ) / (2 * ε' / 5)) ^ p * T ^ (2 * ε' / 5)) :=
        mul_le_mul_of_nonneg_left hℓp (by positivity)
    _ = 2 * A_rvm * (K₁ + K₂) * ((p : ℝ) / (2 * ε' / 5)) ^ p * (T ^ (2 * ε' / 5) * E) := by ring
    _ = 2 * A_rvm * (K₁ + K₂) * ((p : ℝ) / (2 * ε' / 5)) ^ p * T ^ (a0 + ε') := by rw [hexp]

private lemma band_bound_large
    {C₁ C₂ C₄ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₄ : 0 < C₄)
    (hHux : ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ) (S : Finset ℝ) (V : ℝ),
      2 ≤ T → 1 ≤ N → 0 < V →
      (∀ t ∈ S, |t| ≤ T) →
      (∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      (∀ t ∈ S,
        V ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖) →
      (S.card : ℝ) ≤
        C₁ * (Real.log T) ^ 2 *
          ((∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2) * (N : ℝ) / V ^ 2 +
           (∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2) ^ 3 * (N : ℝ) * T / V ^ 6))
    (hMom : ∀ T : ℝ, 2 ≤ T →
      ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + Complex.I * t)‖ ^ 4 ≤ C₂ * T * Real.log T ^ 4)
    (hDet : ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∃ C T₀ : ℝ, 0 < C ∧ ∀ X Y : ℝ, T₀ ≤ X → X ≤ Y →
      ∃ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ C * (ArithmeticFunction.sigma 0 n : ℝ)) ∧
      ∀ ρ : ℂ, riemannZeta ρ = 0 → 1 / 2 + η ≤ ρ.re → X ≤ ρ.im → Y ≤ ρ.im ^ 2 →
        1 ≤ ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊Y ^ (1 + η)⌋₊, c n * (n : ℂ) ^ (-ρ)‖ +
          C * Y ^ (1 / 2 - ρ.re) *
            ∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im),
              ‖riemannZeta (1 / 2 + Complex.I * t) *
                ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
                  ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖)
    (hWeyl : ∀ t : ℝ,
      ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C₄ * (|t| + 2) ^ (1 / 6 : ℝ) * Real.log (|t| + 2))
    {ε' : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1 / 100) :
    ∃ D T₁ : ℝ, 0 < D ∧ ∀ σ T : ℝ, 4 / 5 ≤ σ → σ ≤ 1 → T₁ ≤ T →
      (Complex.zeroCountOn riemannZeta
        {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} : ℝ) ≤
        D * T ^ (3 * (1 - σ) / (3 * σ - 1) + ε') := by
  obtain ⟨A_rvm, hA_rvm, hRvM⟩ := local_rvm
  set η : ℝ := ε' / 200 with hη_def
  have hη0 : 0 < η := by positivity
  obtain ⟨C₃, T₀, hC₃, hC3⟩ := hDet η hη0 (by linarith)
  set K_max : ℕ := max 2 ⌈2 / η⌉₊ with hKmax_def
  obtain ⟨A_pow, hA_pow, hPowBd⟩ := uniform_powCoeff_bound K_max η hη0
  set K_w : ℝ := 16 * (4 : ℝ) ^ (1 / 6 : ℝ) * C₃ * C₄ * (160 / ε') ^ 2 + 1
  have ev : ∀ᶠ T in Filter.atTop,
      25 ≤ T ∧ T₀ ≤ T ^ η ∧ 2 ≤ T ^ (η / 2) ∧ 48 * C₃ * Real.log T ≤ T ∧
        K_w ≤ T ^ (ε' / 80) := by
    have e1 := Filter.eventually_ge_atTop (25 : ℝ)
    have e2 := (tendsto_rpow_atTop hη0).eventually_ge_atTop T₀
    have e3 := (tendsto_rpow_atTop (by positivity : 0 < η / 2)).eventually_ge_atTop 2
    have e4 : ∀ᶠ T in Filter.atTop, 48 * C₃ * Real.log T ≤ T := by
      filter_upwards [ev_log one_pos (48 * C₃), Filter.eventually_ge_atTop (1 : ℝ)] with T h1 _
      simpa [Real.rpow_one] using h1
    have e5 := (tendsto_rpow_atTop (by positivity : 0 < ε' / 80)).eventually_ge_atTop K_w
    exact e1.and (e2.and (e3.and (e4.and e5)))
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.1 ev
  refine ⟨2 * A_rvm *
      (63360 * (K_max : ℝ) * C₁ * A_pow ^ 6 * (2 : ℝ) ^ K_max *
          ((K_max : ℝ) * (36 * max C₃ 1) ^ K_max) ^ 6 +
        2 ^ 20 * C₂ * C₃ ^ 4) *
      (((6 * K_max + 5 : ℕ) : ℝ) / (2 * ε' / 5)) ^ (6 * K_max + 5),
    T₁, by positivity, ?_⟩
  intro σ T hσ0 hσ1 hT
  obtain ⟨hT25, hTT₀, hX2, hT_tay, hTw⟩ := hT₁ T hT
  have hXY : T ^ η ≤ T ^ (3 / (4 * (3 * σ - 1))) := by
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have hθ : 3 / 8 ≤ 3 / (4 * (3 * σ - 1)) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    linarith
  obtain ⟨c, hc, hdet⟩ := hC3 (T ^ η) (T ^ (3 / (4 * (3 * σ - 1)))) hTT₀ hXY
  exact band_bound_pointwise hA_rvm hC₁ hC₂ hC₃ hC₄ hA_pow hσ0 hσ1 hT25 hε'0 hε'1 hX2
    hT_tay hTw hRvM hHux (hMom (3 * T) (by linarith)) hWeyl hKmax_def hPowBd c hc hdet

private lemma band_bound_all
    {C₁ C₂ C₄ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₄ : 0 < C₄)
    (hHux : ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ) (S : Finset ℝ) (V : ℝ),
      2 ≤ T → 1 ≤ N → 0 < V →
      (∀ t ∈ S, |t| ≤ T) →
      (∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      (∀ t ∈ S,
        V ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖) →
      (S.card : ℝ) ≤
        C₁ * (Real.log T) ^ 2 *
          ((∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2) * (N : ℝ) / V ^ 2 +
           (∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2) ^ 3 * (N : ℝ) * T / V ^ 6))
    (hMom : ∀ T : ℝ, 2 ≤ T →
      ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + Complex.I * t)‖ ^ 4 ≤ C₂ * T * Real.log T ^ 4)
    (hDet : ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∃ C T₀ : ℝ, 0 < C ∧ ∀ X Y : ℝ, T₀ ≤ X → X ≤ Y →
      ∃ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ C * (ArithmeticFunction.sigma 0 n : ℝ)) ∧
      ∀ ρ : ℂ, riemannZeta ρ = 0 → 1 / 2 + η ≤ ρ.re → X ≤ ρ.im → Y ≤ ρ.im ^ 2 →
        1 ≤ ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊Y ^ (1 + η)⌋₊, c n * (n : ℂ) ^ (-ρ)‖ +
          C * Y ^ (1 / 2 - ρ.re) *
            ∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im),
              ‖riemannZeta (1 / 2 + Complex.I * t) *
                ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
                  ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖)
    (hWeyl : ∀ t : ℝ,
      ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C₄ * (|t| + 2) ^ (1 / 6 : ℝ) * Real.log (|t| + 2))
    {ε' : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1 / 100) :
    ∃ D : ℝ, 0 < D ∧ ∀ σ T : ℝ, 4 / 5 ≤ σ → σ ≤ 1 → 2 ≤ T →
      (Complex.zeroCountOn riemannZeta
        {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} : ℝ) ≤
        D * T ^ (3 * (1 - σ) / (3 * σ - 1) + ε') := by
  obtain ⟨D, T₁, hD, hB⟩ := band_bound_large hC₁ hC₂ hC₄ hHux hMom hDet hWeyl hε'0 hε'1
  refine ⟨D + Complex.zeroCountOn riemannZeta
    {z : ℂ | 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ 2 * T₁}, by positivity,
    fun σ T hσ0 hσ1 hT => ?_⟩
  have ha : 0 ≤ 3 * (1 - σ) / (3 * σ - 1) := div_nonneg (by linarith) (by linarith)
  have hT1 : 1 ≤ T ^ (3 * (1 - σ) / (3 * σ - 1) + ε') :=
    Real.one_le_rpow (by linarith) (by linarith)
  have hN0 : (0 : ℝ) ≤ Complex.zeroCountOn riemannZeta
      {z : ℂ | 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ 2 * T₁} := Nat.cast_nonneg _
  by_cases h : T₁ ≤ T
  · calc _ ≤ D * T ^ (3 * (1 - σ) / (3 * σ - 1) + ε') := hB σ T hσ0 hσ1 h
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hle : (Complex.zeroCountOn riemannZeta
        {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} : ℝ) ≤
        Complex.zeroCountOn riemannZeta
          {z : ℂ | 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ 2 * T₁} := by
      exact_mod_cast zc_mono
        (S := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T})
        (S' := {z : ℂ | 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ 2 * T₁})
        (fun z hz => ⟨by linarith [hz.1], hz.2.1, by linarith [hz.2.2.1],
        by linarith [hz.2.2.2]⟩) (bx_bdd _ _ _)
    calc _ ≤ (Complex.zeroCountOn riemannZeta
          {z : ℂ | 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ 2 * T₁} : ℝ) := hle
      _ ≤ (D + Complex.zeroCountOn riemannZeta
          {z : ℂ | 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ 2 * T₁}) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hT1 (by positivity)

end BandAssembly

/- ### Hypotheses and main theorem -/

/-- Huxley's large values theorem for dyadic Dirichlet polynomials. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ) (S : Finset ℝ) (V : ℝ),
      2 ≤ T → 1 ≤ N → 0 < V →
      (∀ t ∈ S, |t| ≤ T) →
      (∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      (∀ t ∈ S,
        V ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖) →
      (S.card : ℝ) ≤
        C * (Real.log T) ^ 2 *
          ((∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2) * (N : ℝ) / V ^ 2 +
           (∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2) ^ 3 * (N : ℝ) * T / V ^ 6)

/-- Upper bound for the fourth moment of zeta on the critical line (Ingham 1926). -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + Complex.I * t)‖ ^ 4 ≤ C * T * Real.log T ^ 4

/-- Zero detection with the Mobius mollifier on the critical strip. -/
def H3 : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∃ C T₀ : ℝ, 0 < C ∧ ∀ X Y : ℝ, T₀ ≤ X → X ≤ Y →
    ∃ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ C * (ArithmeticFunction.sigma 0 n : ℝ)) ∧
    ∀ ρ : ℂ, riemannZeta ρ = 0 → 1 / 2 + η ≤ ρ.re → X ≤ ρ.im → Y ≤ ρ.im ^ 2 →
      1 ≤ ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊Y ^ (1 + η)⌋₊, c n * (n : ℂ) ^ (-ρ)‖ +
        C * Y ^ (1 / 2 - ρ.re) *
          ∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im),
            ‖riemannZeta (1 / 2 + Complex.I * t) *
              ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
                ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖

/-- Weyl-Hardy-Littlewood subconvexity bound on the critical line. -/
def H4 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
    ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      C * (|t| + 2) ^ (1 / 6 : ℝ) * Real.log (|t| + 2)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3.H1 := by
  intro hH1 hH2 hH3 hH4 ε hε
  obtain ⟨C₁, hC₁, hHux⟩ := hH1
  obtain ⟨C₂, hC₂, hMom⟩ := hH2
  obtain ⟨C₄, hC₄, hWeyl⟩ := hH4
  set ε' := min ε (1 / 100 : ℝ) with hε'def
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 1 / 100 := min_le_right _ _
  have hε'e : ε' ≤ ε := min_le_left _ _
  obtain ⟨D, hD, hband⟩ := band_bound_all hC₁ hC₂ hC₄ hHux hMom hH3 hWeyl hε'0 hε'1
  refine ⟨D, hD, fun σ T hσ0 hσ1 hT => ?_⟩
  have hTe : T ^ (3 * (1 - σ) / (3 * σ - 1) + ε') ≤ T ^ (3 * (1 - σ) / (3 * σ - 1) + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  exact (hband σ T hσ0 hσ1 hT).trans (mul_le_mul_of_nonneg_left hTe hD.le)

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3_H1_R1
