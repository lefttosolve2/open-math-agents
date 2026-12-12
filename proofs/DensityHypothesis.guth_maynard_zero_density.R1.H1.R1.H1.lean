import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1_H1_R1
import Mathlib

-- Reference: google-deepmind/formal-papers (PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv)
-- Credit: @Oceanswave

/-!
# Local Riemann-von Mangoldt Zero Count in Unit Boxes

Proves `OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H1_R1.H1`:
there exists `A > 0` such that for every `k : ℕ`, the multiplicity-weighted zero count
of `riemannZeta` in `[1/2, 1] × (k, k + 1]` is at most `A * Real.log (k + 3)`.

The proof applies Jensen's inequality (`AnalyticOnNhd.sum_divisor_le`) to the holomorphic
continuation `zetaOne s = s - s * (s - 1) * ∫ t in Ioi 1, {t} * t ^ (-(s + 1))` of
`(s - 1) * riemannZeta s` on the half-plane `Re s > 0`, centered at `2 + (k + 1/2) * I`
with inner radius `7/4` and outer radius `15/8` (so `Re z ≥ 1/8 > 0` throughout the outer disk).
-/

namespace LocalZetaZeroCount

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology

/- ### Lower bound for `riemannZeta` on `Re s ≥ 2` -/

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

/- ### Euler-Maclaurin holomorphic continuation of `(s - 1) * riemannZeta s` on `Re s > 0` -/

private noncomputable def sawtoothTail (t : ℝ) : ℂ :=
  if (1 : ℝ) ≤ t then ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) else 0

private lemma norm_sawtoothTail_le (t : ℝ) : ‖sawtoothTail t‖ ≤ 1 := by
  dsimp only [sawtoothTail]
  split_ifs with h
  · rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (by linarith)))]
    linarith [Nat.lt_floor_add_one t]
  · simp

private lemma measurable_sawtoothTail : Measurable sawtoothTail := by
  change Measurable (fun t : ℝ ↦ if (1 : ℝ) ≤ t then ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) else 0)
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  have hfloor : Measurable (fun t : ℝ ↦ (⌊t⌋₊ : ℝ)) :=
    measurable_from_top.comp Nat.measurable_floor
  exact Complex.continuous_ofReal.measurable.comp (measurable_id.sub hfloor)

private lemma locallyIntegrableOn_sawtoothTail :
    LocallyIntegrableOn sawtoothTail (Set.Ioi 0) volume := by
  have hconst : LocallyIntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi 0) volume :=
    locallyIntegrableOn_const 1
  refine hconst.mono measurable_sawtoothTail.aestronglyMeasurable ?_
  filter_upwards with t
  simpa using norm_sawtoothTail_le t

private lemma integral_Ioi_sawtooth_eq_mellin (s : ℂ) :
    ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      mellin sawtoothTail (-s) := by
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

private lemma differentiableOn_sawtooth_integral :
    DifferentiableOn ℂ
      (fun s : ℂ ↦
        ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      {s : ℂ | 0 < s.re} := by
  intro s hs
  have hO_inf : sawtoothTail =O[atTop] fun t : ℝ ↦ t ^ (-(0 : ℝ)) :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ by
      simpa using norm_sawtoothTail_le t)
  have hO_zero :
      sawtoothTail =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-((-s.re - 1) : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hlt : ¬ (1 : ℝ) ≤ t := not_le.mpr ht.2
    simp [sawtoothTail, hlt]
  have hmellin : DifferentiableAt ℂ (fun z : ℂ ↦ mellin sawtoothTail (-z)) s :=
    (mellin_differentiableAt_of_isBigO_rpow (a := (0 : ℝ)) (b := -s.re - 1)
      locallyIntegrableOn_sawtoothTail hO_inf (by simpa using hs) hO_zero
      (by simp only [neg_re]; linarith)).comp s differentiableAt_id.neg
  simp_rw [integral_Ioi_sawtooth_eq_mellin]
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

private noncomputable def zetaOne (s : ℂ) : ℂ :=
  s - s * (s - 1) * ∫ t in Set.Ioi (1 : ℝ),
    ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))

private lemma analyticOnNhd_zetaOne : AnalyticOnNhd ℂ zetaOne {s : ℂ | 0 < s.re} := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const continuous_re)
  exact differentiable_id.differentiableOn.sub
    (((differentiable_id.mul (differentiable_id.sub_const 1)).differentiableOn).mul
      differentiableOn_sawtooth_integral)

private lemma zetaOne_eq_mul_riemannZeta_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    zetaOne s = (s - 1) * riemannZeta s := by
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
  dsimp only [zetaOne]
  field_simp [hs1']

private lemma zetaOne_eq_mul_riemannZeta_of_pos {s : ℂ} (hre : 0 < s.re) (him : 0 < s.im) :
    zetaOne s = (s - 1) * riemannZeta s := by
  set Q : Set ℂ := {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im}
  have hQ_open : IsOpen Q :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_im)
  have hQ_pre : IsPreconnected Q :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have h1 : AnalyticOnNhd ℂ zetaOne Q := analyticOnNhd_zetaOne.mono Set.inter_subset_left
  have h2 : AnalyticOnNhd ℂ (fun z : ℂ ↦ (z - 1) * riemannZeta z) Q := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hQ_open
    have hz1 : z ≠ 1 := fun h ↦ by
      have him_pos : 0 < z.im := hz.2
      rw [h] at him_pos
      simp at him_pos
    exact ((differentiableAt_id.sub (differentiableAt_const 1)).mul
      (differentiableAt_riemannZeta hz1)).differentiableWithinAt
  have hbase : ((2 : ℂ) + Complex.I) ∈ Q := by simp [Q]
  have heq : zetaOne =ᶠ[𝓝 ((2 : ℂ) + Complex.I)] (fun z : ℂ ↦ (z - 1) * riemannZeta z) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : ((2 : ℂ) + Complex.I) ∈ {z : ℂ | 1 < z.re})] with z hz
    exact zetaOne_eq_mul_riemannZeta_of_one_lt_re hz
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 hQ_pre hbase heq ⟨hre, him⟩

/- ### Lower and upper bounds on `zetaOne` -/

private lemma one_fourth_le_norm_zetaOne_two_add (t : ℝ) :
    (1 / 4 : ℝ) ≤ ‖zetaOne ((2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  set c : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
  have hc_re : c.re = 2 := by simp [c]
  rw [zetaOne_eq_mul_riemannZeta_of_one_lt_re (by rw [hc_re]; norm_num), norm_mul]
  have h1 : (1 : ℝ) ≤ ‖c - 1‖ := by
    have hre : (c - 1).re = 1 := by simp [c]; norm_num
    calc (1 : ℝ) = |(c - 1).re| := by rw [hre, abs_one]
      _ ≤ ‖c - 1‖ := Complex.abs_re_le_norm _
  have h2 : (1 / 4 : ℝ) ≤ ‖riemannZeta c‖ :=
    one_fourth_le_norm_riemannZeta_of_two_le_re (by rw [hc_re])
  nlinarith

private lemma norm_zetaOne_le_of_re_ge {z : ℂ} (hz : (1 / 8 : ℝ) ≤ z.re) :
    ‖zetaOne z‖ ≤ ‖z‖ + 8 * ‖z‖ * ‖z - 1‖ := by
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
  dsimp only [zetaOne]
  calc ‖z - z * (z - 1) * ∫ t in Set.Ioi (1 : ℝ),
          ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))‖
      ≤ ‖z‖ + ‖z * (z - 1) * ∫ t in Set.Ioi (1 : ℝ),
          ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))‖ := norm_sub_le _ _
    _ = ‖z‖ + ‖z‖ * ‖z - 1‖ * ‖∫ t in Set.Ioi (1 : ℝ),
          ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ ‖z‖ + ‖z‖ * ‖z - 1‖ * 8 := by gcongr
    _ = ‖z‖ + 8 * ‖z‖ * ‖z - 1‖ := by ring

/- ### Connecting `Complex.zeroCountOn` to Jensen's inequality -/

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

private lemma zeroCountOn_riemannZeta_eq_zetaOne {S : Set ℂ}
    (hS : ∀ z ∈ S, 0 < z.re ∧ 0 < z.im) :
    Complex.zeroCountOn riemannZeta S = Complex.zeroCountOn zetaOne S := by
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
      exact zetaOne_eq_mul_riemannZeta_of_pos hw.1 hw.2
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

end LocalZetaZeroCount

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H1_R1.H1 := by
  open Complex Real Metric LocalZetaZeroCount in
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
      analyticOnNhd_zetaOne.mono fun z hz ↦ by
        show 0 < z.re
        linarith [hball_re z hz]
    have hc_ge : (1 / 4 : ℝ) ≤ ‖zetaOne c‖ := one_fourth_le_norm_zetaOne_two_add t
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
      have hbd := norm_zetaOne_le_of_re_ge (hball_re z hz_cl)
      have hprod : 8 * ‖z‖ * ‖z - 1‖ ≤ 8 * (2 * ((k : ℝ) + 3)) * (3 * ((k : ℝ) + 3)) := by
        have h1 : 0 ≤ 8 * ‖z‖ := by positivity
        have h2 : 0 ≤ ‖z - 1‖ := norm_nonneg _
        nlinarith
      dsimp only [M]
      nlinarith
    have hJ := zeroCountOn_le_of_jensen (f := zetaOne) (c := c) (r := 7 / 4) (R := 15 / 8)
      (M := M) (by norm_num) (by norm_num) hM1 han hc_ne hMb hS_ball
    rw [← zeroCountOn_riemannZeta_eq_zetaOne hS_pos] at hJ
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
