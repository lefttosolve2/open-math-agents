import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3_H1_R1
import Mathlib

-- Reference: google-deepmind/formal-papers (PaperLib.NumberTheory.ExplicitPrimeAbundancy.HuxleyLargeValues)
-- Credit: @Oceanswave

/-!
# Huxley's Large Values Theorem for Dyadic Dirichlet Polynomials

Proves Huxley's large values theorem with an explicit logarithmic factor
`(Real.log T) ^ 2` via a Gaussian-weighted Halasz-Montgomery duality argument
and a vertical contour shift to `Re(z) = 0`:
- Euler-Maclaurin continuation and right-half-plane linear bound for `riemannZeta`.
- Vertical-strip Stirling upper bound for `Complex.Gamma` and functional-equation growth.
- Polynomial vertical-strip bound and Phragmen-Lindelof convexity bound on the imaginary axis.
- Rectangular contour integral helpers and unit-interval packing.
- Gaussian Mellin inversion kernel and Halasz-Montgomery duality on sub-intervals.
-/

namespace HuxleyLargeValuesH5

open Complex Real Filter Set Finset MeasureTheory
open scoped Topology


/-- On `Re s > 1`, `‖riemannZeta s‖ ≤ 1 + 1 / (s.re - 1)`. -/
private lemma norm_riemannZeta_le_one_add_inv {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ 1 + 1 / (s.re - 1) := by
  have hsum : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-s.re)) := by
    have h := (Real.summable_nat_rpow.mpr (by linarith : -s.re < -1)).comp_injective
      (add_right_injective 1)
    refine h.congr fun n ↦ ?_
    simp [Nat.cast_add, Nat.cast_one, add_comm]
  have hterm : ∀ n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ = ((n : ℝ) + 1) ^ (-s.re) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, one_div, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hn, Real.rpow_neg hn.le]
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖) := by
    simpa only [hterm] using hsum
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
  simp_rw [hterm]
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, Real.one_rpow]
  have htail : ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) ^ (-s.re) ≤ 1 / (s.re - 1) := by
    have hshift : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) + 1) ^ (-s.re)) :=
      (summable_nat_add_iff 1).mpr hsum
    have hle_int : ∀ n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) ^ (-s.re) ≤
        ∫ t in ((n : ℝ) + 1)..((n : ℝ) + 2), t ^ (-s.re) := by
      intro n
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : (n : ℝ) + 1 ≤ (n : ℝ) + 2 := by linarith
      have hint :
          IntervalIntegrable (fun t : ℝ ↦ t ^ (-s.re)) volume ((n : ℝ) + 1) ((n : ℝ) + 2) :=
        ContinuousOn.intervalIntegrable fun t ht ↦ by
          rw [Set.uIcc_of_le h2] at ht
          exact ContinuousAt.continuousWithinAt (Real.continuousAt_rpow_const t (-s.re)
            (Or.inl (by linarith [ht.1])))
      calc (((n + 1 : ℕ) : ℝ) + 1) ^ (-s.re)
          = ∫ _ in ((n : ℝ) + 1)..((n : ℝ) + 2), (((n + 1 : ℕ) : ℝ) + 1) ^ (-s.re) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ t in ((n : ℝ) + 1)..((n : ℝ) + 2), t ^ (-s.re) := by
              refine intervalIntegral.integral_mono_on h2
                intervalIntegrable_const hint fun t ht ↦ ?_
              have ht_pos : 0 < t := lt_of_lt_of_le h1 ht.1
              have ht_le : t ≤ ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith [ht.2]
              exact Real.rpow_le_rpow_of_nonpos ht_pos ht_le (by linarith)
    have hpartial : ∀ N : ℕ,
        ∑ n ∈ range N, (((n + 1 : ℕ) : ℝ) + 1) ^ (-s.re) ≤ 1 / (s.re - 1) := by
      intro N
      calc ∑ n ∈ range N, (((n + 1 : ℕ) : ℝ) + 1) ^ (-s.re)
          ≤ ∑ n ∈ range N, ∫ t in ((n : ℝ) + 1)..((n : ℝ) + 2), t ^ (-s.re) :=
            Finset.sum_le_sum fun n _ ↦ hle_int n
        _ = ∫ t in (1 : ℝ)..((N : ℝ) + 1), t ^ (-s.re) := by
            induction N with
            | zero => simp
            | succ k ih =>
              rw [Finset.sum_range_succ, ih, Nat.cast_succ]
              have h_eq : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
              rw [h_eq]
              refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
              · exact ContinuousOn.intervalIntegrable fun t ht ↦ by
                  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
                    linarith [Nat.cast_nonneg (α := ℝ) k]
                  rw [Set.uIcc_of_le hk1] at ht
                  exact (Real.continuousAt_rpow_const t (-s.re)
                    (Or.inl (by linarith [ht.1]))).continuousWithinAt
              · exact ContinuousOn.intervalIntegrable fun t ht ↦ by
                  rw [Set.uIcc_of_le (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 2)] at ht
                  exact (Real.continuousAt_rpow_const t (-s.re)
                    (Or.inl (by linarith [ht.1]))).continuousWithinAt
        _ = (((N : ℝ) + 1) ^ (1 - s.re) - (1 : ℝ) ^ (1 - s.re)) / (1 - s.re) := by
            have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) ((N : ℝ) + 1) :=
              Set.notMem_uIcc_of_lt (by positivity) (by positivity)
            rw [integral_rpow (Or.inr ⟨by linarith, h0⟩)]
            ring_nf
        _ ≤ 1 / (s.re - 1) := by
            rw [Real.one_rpow]
            have hpow_nn : 0 ≤ ((N : ℝ) + 1) ^ (1 - s.re) := Real.rpow_nonneg (by positivity) _
            rw [show (((N : ℝ) + 1) ^ (1 - s.re) - 1) / (1 - s.re) =
                (1 - ((N : ℝ) + 1) ^ (1 - s.re)) / (s.re - 1) by
                  have hne : s.re - 1 ≠ 0 := by linarith
                  have hne' : 1 - s.re ≠ 0 := by linarith
                  field_simp; ring]
            gcongr
            linarith
    exact hshift.tsum_le_of_sum_range_le hpartial
  linarith

/- ### Section 2: Euler–Maclaurin continuation formula for `riemannZeta` -/

private noncomputable def sawtoothTail (N : ℕ) (t : ℝ) : ℂ :=
  if (N : ℝ) ≤ t then ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) else 0

private lemma norm_sawtoothTail_le (N : ℕ) (t : ℝ) : ‖sawtoothTail N t‖ ≤ 1 := by
  dsimp only [sawtoothTail]
  split_ifs with h
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le
      (le_trans (Nat.cast_nonneg N) h)))]
    have hlt := Nat.lt_floor_add_one t
    linarith
  · simp

private lemma measurable_sawtoothTail (N : ℕ) : Measurable (sawtoothTail N) := by
  change Measurable (fun t : ℝ ↦ if (N : ℝ) ≤ t then ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) else 0)
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  have hfloor : Measurable (fun t : ℝ ↦ (⌊t⌋₊ : ℝ)) :=
    (measurable_from_top.comp Nat.measurable_floor)
  exact Complex.continuous_ofReal.measurable.comp (measurable_id.sub hfloor)

private lemma locallyIntegrableOn_sawtoothTail (N : ℕ) :
    LocallyIntegrableOn (sawtoothTail N) (Set.Ioi 0) volume := by
  have hconst : LocallyIntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi 0) volume :=
    locallyIntegrableOn_const 1
  refine hconst.mono (measurable_sawtoothTail N).aestronglyMeasurable ?_
  filter_upwards with t
  simpa using norm_sawtoothTail_le N t

private lemma integral_Ioi_sawtooth_eq_mellin {N : ℕ} (hN : 1 ≤ N) (s : ℂ) :
    ∫ t in Set.Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      mellin (sawtoothTail N) (-s) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hEq : Set.EqOn (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) • sawtoothTail N t)
      ((Set.Ici (N : ℝ)).indicator fun t ↦
        ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 0) := by
    intro t _
    dsimp only [sawtoothTail]
    by_cases h : (N : ℝ) ≤ t
    · simp only [Set.indicator_of_mem (Set.mem_Ici.mpr h), h, ↓reduceIte, smul_eq_mul, mul_comm,
        neg_add']
    · have hnot : t ∉ Set.Ici (N : ℝ) := fun ht ↦ h ht
      simp only [Set.indicator_of_notMem hnot, h, ↓reduceIte, smul_zero]
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi hEq,
    setIntegral_indicator measurableSet_Ici,
    Set.inter_eq_right.mpr (Set.Ici_subset_Ioi.mpr hNpos), integral_Ici_eq_integral_Ioi]

private lemma differentiableOn_sawtooth_integral {N : ℕ} (hN : 1 ≤ N) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦
        ∫ t in Set.Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      {s : ℂ | 0 < s.re} := by
  intro s hs
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hO_inf : sawtoothTail N =O[atTop] fun t : ℝ ↦ t ^ (-(0 : ℝ)) :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ by
      simpa using norm_sawtoothTail_le N t)
  have hO_zero :
      sawtoothTail N =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-((-s.re - 1) : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT hNpos] with t ht
    have hlt : ¬ (N : ℝ) ≤ t := not_le.mpr ht.2
    simp [sawtoothTail, hlt]
  have hmellin : DifferentiableAt ℂ (fun z : ℂ ↦ mellin (sawtoothTail N) (-z)) s :=
    (mellin_differentiableAt_of_isBigO_rpow (a := (0 : ℝ)) (b := -s.re - 1)
      (locallyIntegrableOn_sawtoothTail N) hO_inf (by simpa using hs) hO_zero
      (by simp only [neg_re]; linarith)).comp s differentiableAt_id.neg
  simp_rw [integral_Ioi_sawtooth_eq_mellin hN]
  exact hmellin.differentiableWithinAt

private lemma aestronglyMeasurable_ofReal_cpow_Ioi {N : ℕ} (hN : 1 ≤ N) (c : ℂ) :
    AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ c) (volume.restrict (Set.Ioi (N : ℝ))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  intro t ht
  exact (Complex.continuousAt_ofReal_cpow_const t c
    (Or.inr (hNpos.trans ht).ne')).continuousWithinAt

private lemma integrableOn_sawtooth_mul_cpow {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (Set.Ioi (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-(s.re + 1))) (Set.Ioi (N : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hNpos
  refine hdom.mono' ?_ ?_
  · have hm : Measurable (fun t : ℝ ↦ ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (measurable_id.sub (measurable_from_top.comp Nat.measurable_floor))
    exact hm.aestronglyMeasurable.mul (aestronglyMeasurable_ofReal_cpow_Ioi hN (-(s + 1)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := hNpos.trans ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht_pos.le)),
      Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    simp only [neg_re, add_re, one_re]
    have hlt : t - (⌊t⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one t]
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht_pos.le _) hlt

private lemma integral_Ioi_cpow_eq {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s) = (N : ℂ) ^ (1 - s) / (s - 1) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : (-(s.re)) < -1 := by linarith
  have hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-s)) (Set.Ioi (N : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt h1 hNpos).mono'
      (aestronglyMeasurable_ofReal_cpow_Ioi hN (-s)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hNpos.trans ht)]
    simp
  have hlim : Tendsto (fun R : ℝ ↦ ∫ t in (N : ℝ)..R, (t : ℂ) ^ (-s)) atTop
      (𝓝 (∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s))) :=
    intervalIntegral_tendsto_integral_Ioi (N : ℝ) hint tendsto_id
  have heval : ∀ᶠ R : ℝ in atTop,
      ∫ t in (N : ℝ)..R, (t : ℂ) ^ (-s) =
        ((R : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) := by
    filter_upwards [eventually_ge_atTop (N : ℝ)] with R hR
    have hF : ∀ t ∈ Set.uIcc (N : ℝ) R,
        HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (1 - s) / (1 - s)) ((t : ℂ) ^ (-s)) t := by
      intro t ht
      rw [Set.uIcc_of_le hR] at ht
      have ht_pos : 0 < t := hNpos.trans_le ht.1
      have hne : -s ≠ -1 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      have hd := hasDerivAt_ofReal_cpow_const' ht_pos.ne' hne
      simpa only [show -s + 1 = 1 - s by ring] using hd
    have hcont : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (-s)) volume (N : ℝ) R := by
      refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
      rw [Set.uIcc_of_le hR] at ht
      have ht_pos : 0 < t := hNpos.trans_le ht.1
      exact ((Complex.continuousAt_ofReal_cpow_const t (-s)
        (Or.inr ht_pos.ne')).continuousWithinAt)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont]
    simp only [Complex.ofReal_natCast]
    ring
  have hlim2 : Tendsto (fun R : ℝ ↦ ((R : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s)) atTop
      (𝓝 ((N : ℂ) ^ (1 - s) / (s - 1))) := by
    have hR0 : Tendsto (fun R : ℝ ↦ (R : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hre : (1 - s).re < 0 := by simp; linarith
      refine (tendsto_rpow_neg_atTop (neg_pos.mpr hre)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hR, neg_neg]
    have hlim' := (hR0.sub_const ((N : ℂ) ^ (1 - s))).div_const (1 - s)
    convert hlim' using 2
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hs
    have hne' : 1 - s ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hs
    field_simp [hne, hne']
    ring
  exact tendsto_nhds_unique hlim (hlim2.congr' (heval.mono fun _ h ↦ h.symm))

/-- **Euler–Maclaurin continuation formula for `riemannZeta`** on `Re s > 0, s ≠ 1`:
for any `N ≥ 1`,
`ζ(s) = ∑_{1 ≤ n ≤ N} n^{-s} + N^{1 - s} / (s - 1) - s ∫_N^∞ {t} t^{-(s + 1)} dt`. -/
private lemma riemannZeta_eq_sum_add_div_sub_mul_integral {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      (∑ n ∈ Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
        s * ∫ t in Set.Ioi (N : ℝ),
          ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set RHS : ℂ → ℂ := fun z ↦
    (z - 1) * (∑ n ∈ Icc 1 N, (n : ℂ) ^ (-z)) + (N : ℂ) ^ (1 - z) -
      (z - 1) * z * ∫ t in Set.Ioi (N : ℝ),
        ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hRHS_an : AnalyticOnNhd ℂ RHS {z : ℂ | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd ?_ hopen
    have hsum_d : Differentiable ℂ (fun z : ℂ ↦ ∑ n ∈ Icc 1 N, (n : ℂ) ^ (-z)) := by
      refine Differentiable.fun_sum fun n hn ↦ ?_
      have hn0 : (n : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
      exact (differentiable_id.neg).const_cpow (Or.inl hn0)
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNpow : Differentiable ℂ (fun z : ℂ ↦ (N : ℂ) ^ (1 - z)) :=
      (differentiable_const 1 |>.sub differentiable_id).const_cpow (Or.inl hN0)
    exact (((differentiable_id.sub_const 1).mul hsum_d).add hNpow).differentiableOn.sub
      ((((differentiable_id.sub_const 1).mul differentiable_id).differentiableOn).mul
        (differentiableOn_sawtooth_integral hN))
  have hZ_an : AnalyticOnNhd ℂ riemannZeta₁ {z : ℂ | 0 < z.re} :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hopen
  have heq : RHS =ᶠ[𝓝 2] riemannZeta₁ := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_re] at hz; linarith
    -- Prove the identity on Re z > 1
    have hO1 : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, (1 : ℂ)) =O[atTop]
        fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
      simp
    have hL1 : riemannZeta z =
        z * ∫ t in Set.Ioi (1 : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
      have h := LSeries_eq_mul_integral (1 : ℕ → ℂ) (r := 1) zero_le_one hz
        (LSeriesSummable_one_iff.mpr hz) hO1
      rw [LSeries_one_eq_riemannZeta hz] at h
      rw [h]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp
    have hfloor_int :
        IntegrableOn (fun t : ℝ ↦ (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1))) (Set.Ioi 1) := by
      refine (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re < -1) zero_lt_one).mono' ?_ ?_
      · have hm : Measurable (fun t : ℝ ↦ (⌊t⌋₊ : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp
            (measurable_from_top.comp Nat.measurable_floor)
        exact hm.aestronglyMeasurable.mul (by simpa using aestronglyMeasurable_ofReal_cpow_Ioi (N := 1) le_rfl (-(z + 1)))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := zero_lt_one.trans ht
        rw [norm_mul, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        simp only [neg_re, add_re, one_re]
        calc (⌊t⌋₊ : ℝ) * t ^ (-(z.re + 1))
            ≤ t * t ^ (-(z.re + 1)) :=
              mul_le_mul_of_nonneg_right (Nat.floor_le ht_pos.le) (Real.rpow_nonneg ht_pos.le _)
          _ = t ^ (-z.re) := by
              rw [show -z.re = 1 + -(z.re + 1) by ring, Real.rpow_add ht_pos, Real.rpow_one]
    have hsplit : ∫ t in Set.Ioi (1 : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) =
        (∫ t in Set.Ioc (1 : ℝ) (N : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1))) +
        (∫ t in Set.Ioi (N : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1))) := by
      have hunion : Set.Ioi (1 : ℝ) = Set.Ioc (1 : ℝ) (N : ℝ) ∪ Set.Ioi (N : ℝ) :=
        (Set.Ioc_union_Ioi_eq_Ioi (by exact_mod_cast hN)).symm
      rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
        (hfloor_int.mono_set (Set.Ioc_subset_Ioi_self))
        (hfloor_int.mono_set (Set.Ioi_subset_Ioi (by exact_mod_cast hN)))]
    -- Compute finite part on Ioc 1 N
    have hfin :
        z * ∫ t in Set.Ioc (1 : ℝ) (N : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) =
          (∑ n ∈ Icc 1 N, (n : ℂ) ^ (-z)) - (N : ℂ) ^ (1 - z) := by
      have hrec : ∀ M : ℕ, 1 ≤ M →
          z * ∫ t in (1 : ℝ)..(M : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) =
            (∑ n ∈ Icc 1 M, (n : ℂ) ^ (-z)) - (M : ℂ) ^ (1 - z) := by
        intro M hM
        induction M with
        | zero => omega
        | succ k ih =>
          rcases eq_or_ne k 0 with rfl | hk0
          · simp
          · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
            have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
            have hstep : ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
                (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) =
                (k : ℂ) * ∫ t in (k : ℝ)..((k : ℝ) + 1), (t : ℂ) ^ (-(z + 1)) := by
              rw [Nat.cast_succ, ← intervalIntegral.integral_const_mul]
              rw [intervalIntegral.integral_of_le (by linarith),
                intervalIntegral.integral_of_le (by linarith)]
              have hae :
                  ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioc (k : ℝ) ((k : ℝ) + 1))),
                    (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) =
                      (k : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
                have hne_pt : ({(k : ℝ) + 1} : Set ℝ)ᶜ ∈ ae volume :=
                  compl_mem_ae_iff.mpr (measure_singleton _)
                filter_upwards [ae_restrict_mem measurableSet_Ioc,
                  ae_restrict_of_ae hne_pt] with t ht hneq
                have hlt : t < (k : ℝ) + 1 := lt_of_le_of_ne ht.2 hneq
                have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff (by linarith [ht.1])).mpr
                  ⟨ht.1.le, hlt⟩
                rw [hfl]
              exact integral_congr_ae hae
            have hpow_int : z * ∫ t in (k : ℝ)..((k : ℝ) + 1), (t : ℂ) ^ (-(z + 1)) =
                (k : ℂ) ^ (-z) - ((k : ℂ) + 1) ^ (-z) := by
              have hF : ∀ t ∈ Set.uIcc (k : ℝ) ((k : ℝ) + 1),
                  HasDerivAt (fun x : ℝ ↦ -((x : ℂ) ^ (-z)) / z)
                    ((t : ℂ) ^ (-(z + 1))) t := by
                intro t ht
                rw [Set.uIcc_of_le (by linarith)] at ht
                have ht_pos : 0 < t := hk_pos.trans_le ht.1
                have hne : -(z + 1) ≠ -1 := fun h ↦ hz0 (by linear_combination -h)
                have hd := hasDerivAt_ofReal_cpow_const' ht_pos.ne' hne
                convert hd using 1
                ext x
                rw [show -(z + 1) + 1 = -z by ring, div_neg, neg_div]
              have hci : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (-(z + 1))) volume
                  (k : ℝ) ((k : ℝ) + 1) := by
                refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
                rw [Set.uIcc_of_le (by linarith)] at ht
                exact (Complex.continuousAt_ofReal_cpow_const t (-(z + 1))
                  (Or.inr (hk_pos.trans_le ht.1).ne')).continuousWithinAt
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hci]
              have hcast : (((k : ℝ) + 1 : ℝ) : ℂ) = (k : ℂ) + 1 := by push_cast; ring
              rw [hcast, Complex.ofReal_natCast]
              field_simp [hz0]
              ring
            have hint1 : IntervalIntegrable
                (fun t : ℝ ↦ (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)))
                volume (1 : ℝ) (k : ℝ) :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast hk1)).mpr
                (hfloor_int.mono_set Set.Ioc_subset_Ioi_self)
            have hint2 : IntervalIntegrable
                (fun t : ℝ ↦ (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1))) volume
                (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le (by push_cast; linarith)).mpr
                (hfloor_int.mono_set fun t ht ↦ by
                  have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
                  exact lt_of_le_of_lt this ht.1)
            have hassoc :
                z * ((k : ℂ) * ∫ t in (k : ℝ)..((k : ℝ) + 1), (t : ℂ) ^ (-(z + 1))) =
                (k : ℂ) * (z * ∫ t in (k : ℝ)..((k : ℝ) + 1), (t : ℂ) ^ (-(z + 1))) := by
              ring
            rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, mul_add, ih hk1,
              hstep, hassoc, hpow_int]
            rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
                  ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
              Finset.sum_insert (by simp)]
            have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
            have hk1_ne : ((k : ℂ) + 1) ≠ 0 := by
              have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
              exact_mod_cast this.ne'
            have hkp : (k : ℂ) ^ (1 - z) = (k : ℂ) * (k : ℂ) ^ (-z) := by
              rw [sub_eq_add_neg, Complex.cpow_add _ _ hk_ne, Complex.cpow_one]
            have hk1p :
                ((k + 1 : ℕ) : ℂ) ^ (1 - z) = ((k : ℂ) + 1) * ((k : ℂ) + 1) ^ (-z) := by
              push_cast
              rw [sub_eq_add_neg, Complex.cpow_add _ _ hk1_ne, Complex.cpow_one]
            rw [hkp, hk1p]
            push_cast
            ring
      rw [← intervalIntegral.integral_of_le (by exact_mod_cast hN : (1 : ℝ) ≤ N)]
      exact hrec N hN
    -- Compute tail part on Ioi N
    have htail : z * ∫ t in Set.Ioi (N : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) =
        z * ((N : ℂ) ^ (1 - z) / (z - 1)) -
        z * ∫ t in Set.Ioi (N : ℝ),
          ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
      have ht_int : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-z)) (Set.Ioi (N : ℝ)) := by
        refine (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re < -1) hNpos).mono'
          (aestronglyMeasurable_ofReal_cpow_Ioi hN (-z)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (hNpos.trans ht)]; simp
      have hsub_eq : Set.EqOn (fun t : ℝ ↦ (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)))
          (fun t : ℝ ↦
            (t : ℂ) ^ (-z) - ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)))
          (Set.Ioi (N : ℝ)) := by
        intro t ht
        dsimp only
        have ht_pos : 0 < t := hNpos.trans ht
        have ht_ne : (t : ℂ) ≠ 0 := by exact_mod_cast ht_pos.ne'
        have hpow : (t : ℂ) ^ (-z) = (t : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
          rw [show (-z : ℂ) = 1 + -(z + 1) by ring, Complex.cpow_add _ _ ht_ne, Complex.cpow_one]
        rw [hpow, Complex.ofReal_sub, Complex.ofReal_natCast]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi hsub_eq,
        integral_sub ht_int (integrableOn_sawtooth_mul_cpow hN (zero_lt_one.trans hz)),
        integral_Ioi_cpow_eq hN hz, mul_sub]
    rw [hsplit, mul_add, hfin, htail] at hL1
    have hzeta1 : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz1]; field_simp [hz1']
    rw [hzeta1, hL1]
    dsimp only [RHS]
    field_simp [hz1']
    ring
  have hident := hRHS_an.eqOn_of_preconnected_of_eventuallyEq hZ_an
    (convex_halfSpace_re_gt 0).isPreconnected
    (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) heq hs
  dsimp only [RHS] at hident
  rw [riemannZeta_eq_inv_sub_mul hs1, ← hident]
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp [hs1']

/-- Quantitative error bound for the Euler–Maclaurin partial sum of `riemannZeta s` on
`Re s > 0`, `Im s ≠ 0`. -/
private lemma norm_riemannZeta_sub_sum_le {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 0 < s.re) (ht : s.im ≠ 0) :
    ‖riemannZeta s - ∑ n ∈ Icc 1 N, (n : ℂ) ^ (-s)‖ ≤
      (N : ℝ) ^ (1 - s.re) / |s.im| + ‖s‖ / s.re * (N : ℝ) ^ (-s.re) := by
  have hs1 : s ≠ 1 := fun h ↦ ht (by simp [h])
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [riemannZeta_eq_sum_add_div_sub_mul_integral hN hs hs1, add_sub_assoc, add_sub_cancel_left]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
    simp only [sub_re, one_re]
    have him : |s.im| ≤ ‖s - 1‖ := by
      simpa using Complex.abs_im_le_norm (s - 1)
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hNpos.le _) (abs_pos.mpr ht) him
  · rw [norm_mul]
    set I_saw : ℂ :=
      ∫ t in Set.Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))
    have hint_le : ‖I_saw‖ ≤ (N : ℝ) ^ (-s.re) / s.re := by
      have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-(s.re + 1))) (Set.Ioi (N : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) hNpos
      have hle : ‖I_saw‖ ≤ ∫ t in Set.Ioi (N : ℝ), t ^ (-(s.re + 1)) := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine setIntegral_mono_on (integrableOn_sawtooth_mul_cpow hN hs).norm hdom
          measurableSet_Ioi fun t ht ↦ ?_
        have ht_pos : 0 < t := hNpos.trans ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht_pos.le)),
          Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        simp only [neg_re, add_re, one_re]
        exact mul_le_of_le_one_left (Real.rpow_nonneg ht_pos.le _)
          (by linarith [Nat.lt_floor_add_one t])
      refine hle.trans_eq ?_
      rw [integral_Ioi_rpow_of_lt (by linarith) hNpos]
      have h1 : -(s.re + 1) + 1 = -s.re := by ring
      rw [h1]
      ring
    calc ‖s‖ * ‖I_saw‖ ≤ ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re) :=
          mul_le_mul_of_nonneg_left hint_le (norm_nonneg s)
      _ = ‖s‖ / s.re * (N : ℝ) ^ (-s.re) := by ring

/-- Crude linear growth bound on the right half-plane `Re s ≥ 1 / 2`, `|Im s| ≥ 1`:
`‖riemannZeta s‖ ≤ 4 * (1 + |s.im|) + 2 * s.re`. -/
private lemma norm_riemannZeta_le_of_half_le_re {s : ℂ} (hre : (1 / 2 : ℝ) ≤ s.re)
    (him : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 4 * (1 + |s.im|) + 2 * s.re := by
  have hs_pos : 0 < s.re := by linarith
  have ht_ne : s.im ≠ 0 := by intro h; rw [h, abs_zero] at him; linarith
  have h := norm_riemannZeta_sub_sum_le (N := 1) le_rfl hs_pos ht_ne
  simp only [Nat.cast_one, Real.one_rpow, Finset.Icc_self, Finset.sum_singleton, Complex.one_cpow,
    mul_one] at h
  have hnorm_le : ‖riemannZeta s‖ ≤ 1 + (1 / |s.im| + ‖s‖ / s.re) := by
    have htri2 := norm_le_norm_sub_add (riemannZeta s) (1 : ℂ)
    rw [norm_one] at htri2
    linarith
  have hs_le : ‖s‖ ≤ s.re + |s.im| := by
    calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ = s.re + |s.im| := by rw [abs_of_pos hs_pos]
  have hdiv1 : 1 / |s.im| ≤ 1 := by
    rw [div_le_one (by linarith)]; exact him
  have hdiv2 : ‖s‖ / s.re ≤ 2 * (s.re + |s.im|) := by
    calc ‖s‖ / s.re ≤ (s.re + |s.im|) / s.re := div_le_div_of_nonneg_right hs_le hs_pos.le
      _ ≤ (s.re + |s.im|) / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hre
      _ = 2 * (s.re + |s.im|) := by ring
  linarith


private lemma im_mul_arg_sub_pi_div_two_abs_le {s : ℂ} (hre : 0 < s.re) :
    |s.im * s.arg - (π / 2) * (|s.im|)| ≤ s.re := by
  rcases eq_or_ne s.im 0 with him0 | him_ne
  · simp [him0, hre.le]
  · have hpos : 0 < |s.im| := abs_pos.mpr him_ne
    have hs_ne : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hre; exact lt_irrefl 0 hre
    have hnorm_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
    have harg_nonneg : ∀ z : ℂ, 0 < z.im → 0 ≤ z.arg := fun z hz ↦
      Complex.arg_nonneg_iff.mpr hz.le
    have hsign : s.im * s.arg = |s.im| * |s.arg| := by
      rcases lt_or_gt_of_ne him_ne with hneg | hpos'
      · have harg_neg : s.arg < 0 := Complex.arg_neg_iff.mpr hneg
        rw [abs_of_neg hneg, abs_of_neg harg_neg]; ring
      · have harg_nn : 0 ≤ s.arg := harg_nonneg s hpos'
        rw [abs_of_pos hpos', abs_of_nonneg harg_nn]
    have habs_arg_le : |s.arg| ≤ π / 2 := by
      rw [Complex.arg_of_re_nonneg hre.le]
      exact abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    have hsin_abs : Real.sin |s.arg| = |s.im| / ‖s‖ := by
      rcases lt_or_gt_of_ne him_ne with hneg | hpos'
      · have harg_neg : s.arg < 0 := Complex.arg_neg_iff.mpr hneg
        rw [abs_of_neg harg_neg, Real.sin_neg, Complex.sin_arg, abs_of_neg hneg, neg_div]
      · have harg_nn : 0 ≤ s.arg := harg_nonneg s hpos'
        rw [abs_of_nonneg harg_nn, Complex.sin_arg, abs_of_pos hpos']
    have hcos_abs : Real.cos |s.arg| = s.re / ‖s‖ := by
      rw [Real.cos_abs, Complex.cos_arg hs_ne]
    set θ : ℝ := π / 2 - |s.arg|
    have hθ_nonneg : 0 ≤ θ := by dsimp only [θ]; linarith
    have hθ_lt : θ < π / 2 := by
      have harg_pos : 0 < |s.arg| := by
        by_contra h0
        have hzero : |s.arg| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
        rw [hzero, Real.sin_zero] at hsin_abs
        exact (div_pos hpos hnorm_pos).ne' hsin_abs.symm
      dsimp only [θ]; linarith
    have htan_θ : Real.tan θ = s.re / |s.im| := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
        hcos_abs, hsin_abs, div_div_div_cancel_right₀ hnorm_pos.ne']
    have hθ_eq : θ = Real.arctan (s.re / |s.im|) := by
      rw [← htan_θ, Real.arctan_tan (by linarith [Real.pi_pos]) hθ_lt]
    rw [hsign, show |s.im| * |s.arg| - π / 2 * |s.im| = -(|s.im| * θ) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg hpos.le hθ_nonneg), hθ_eq]
    have harctan : Real.arctan (s.re / |s.im|) ≤ s.re / |s.im| := by
      have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) (s.re / |s.im|),
          HasDerivAt (fun u : ℝ ↦ u - Real.arctan u) (1 - 1 / (1 + x ^ 2)) x := fun x _ ↦
        (hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)
      have hmono : MonotoneOn (fun u : ℝ ↦ u - Real.arctan u) (Set.Icc 0 (s.re / |s.im|)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun x _ ↦ (continuousAt_id.sub Real.continuous_arctan.continuousAt).continuousWithinAt)
          (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
          fun x hx ↦ ?_
        rw [(hderiv x (interior_subset hx)).deriv, one_div]
        have : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
        linarith
      have h0 := hmono (Set.left_mem_Icc.mpr (div_pos hre hpos).le)
        (Set.right_mem_Icc.mpr (div_pos hre hpos).le) (div_pos hre hpos).le
      simp only [Real.arctan_zero, sub_zero] at h0
      linarith
    calc |s.im| * Real.arctan (s.re / |s.im|) ≤ |s.im| * (s.re / |s.im|) :=
            mul_le_mul_of_nonneg_left harctan hpos.le
      _ = s.re := mul_div_cancel₀ s.re hpos.ne'

private lemma norm_Gamma_re_half_le {s : ℂ} (hs : s.re = 1 / 2) :
    ‖Complex.Gamma s‖ ≤ √(2 * π) * Real.exp (-π * |s.im| / 2) := by
  have hconj : 1 - s = starRingEnd ℂ s := by
    apply Complex.ext
    · simp [hs]; norm_num
    · simp
  have hrefl : Complex.Gamma s * starRingEnd ℂ (Complex.Gamma s) =
      (π : ℂ) / Complex.sin ((π : ℂ) * s) := by
    rw [← Complex.Gamma_conj, ← hconj, Complex.Gamma_mul_Gamma_one_sub]
  have hsin_eq : Complex.sin ((π : ℂ) * s) = (Real.cosh (π * s.im) : ℂ) := by
    have hs_eq : (π : ℂ) * s = (π : ℂ) / 2 + ((π * s.im : ℝ) : ℂ) * I := by
      apply Complex.ext
      · simp [hs]; ring
      · simp
    rw [hs_eq, add_comm, Complex.sin_add_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]
  have hcosh_pos : 0 < Real.cosh (π * s.im) := Real.cosh_pos _
  have hcosh_ge : Real.exp (π * |s.im|) / 2 ≤ Real.cosh (π * s.im) := by
    rw [Real.cosh_eq]
    rcases le_or_gt 0 s.im with h | h
    · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-(π * s.im))]
    · rw [abs_of_neg h, mul_neg]; linarith [Real.exp_pos (π * s.im)]
  have hsq : ‖Complex.Gamma s‖ ^ 2 ≤ 2 * π * Real.exp (-π * |s.im|) := by
    have hn : ‖Complex.Gamma s‖ ^ 2 = ‖Complex.Gamma s * starRingEnd ℂ (Complex.Gamma s)‖ := by
      rw [norm_mul, Complex.norm_conj, sq]
    rw [hn, hrefl, hsin_eq, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hcosh_pos.le]
    calc π / Real.cosh (π * s.im) ≤ π / (Real.exp (π * |s.im|) / 2) :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hcosh_ge
      _ = 2 * π * Real.exp (-π * |s.im|) := by
          rw [show -π * |s.im| = -(π * |s.im|) by ring, Real.exp_neg, div_div_eq_mul_div,
            div_eq_mul_inv]
          ring
  have hrhs : (√(2 * π) * Real.exp (-π * |s.im| / 2)) ^ 2 = 2 * π * Real.exp (-π * |s.im|) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), sq, ← Real.exp_add]
    congr 2; ring
  have hnn : 0 ≤ √(2 * π) * Real.exp (-π * |s.im| / 2) := by positivity
  nlinarith [norm_nonneg (Complex.Gamma s)]

private lemma norm_Gamma_re_three_halves_le {s : ℂ} (hs : s.re = 3 / 2) :
    ‖Complex.Gamma s‖ ≤ √(2 * π) * (1 + |s.im|) * Real.exp (-π * |s.im| / 2) := by
  have hsm1_re : (s - 1).re = 1 / 2 := by simp [hs]; norm_num
  have hsm1_ne : s - 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; rw [hsm1_re, zero_re] at this; norm_num at this
  have hrec : Complex.Gamma s = (s - 1) * Complex.Gamma (s - 1) := by
    simpa using Complex.Gamma_add_one (s - 1) hsm1_ne
  have hnorm_sm1 : ‖s - 1‖ ≤ 1 + |s.im| := by
    have h1 : ‖s - 1‖ ≤ |(s - 1).re| + |(s - 1).im| := Complex.norm_le_abs_re_add_abs_im _
    rw [hsm1_re, abs_of_nonneg (by norm_num)] at h1
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at h1
    linarith
  have hhalf := norm_Gamma_re_half_le hsm1_re
  simp only [Complex.sub_im, Complex.one_im, sub_zero] at hhalf
  rw [hrec, norm_mul]
  calc ‖s - 1‖ * ‖Complex.Gamma (s - 1)‖
      ≤ (1 + |s.im|) * (√(2 * π) * Real.exp (-π * |s.im| / 2)) := by gcongr
    _ = √(2 * π) * (1 + |s.im|) * Real.exp (-π * |s.im| / 2) := by ring

private lemma norm_Gamma_le_real_Gamma {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx_pos : 0 < x := hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
  simp

private lemma exists_norm_Gamma_le_on_base_strip :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 3 / 2 →
      ‖Complex.Gamma s‖ ≤ C * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-π * |s.im| / 2) := by
  set f : ℂ → ℂ := fun s ↦
    Complex.Gamma s * Complex.exp (-(s - 1 / 2) * Complex.log (s + 1))
  have hlog_re : ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 3 / 2 →
      (-(s.re - 1 / 2) * Real.log (1 + |s.im|) + π * |s.im| / 2 - 5 ≤
        (-(s - 1 / 2) * Complex.log (s + 1)).re ∧
      (-(s - 1 / 2) * Complex.log (s + 1)).re ≤
        -(s.re - 1 / 2) * Real.log (1 + |s.im|) + π * |s.im| / 2 + 5) := by
    intro s hs_lo hs_hi
    set w : ℂ := s + 1
    have hw_re : w.re = s.re + 1 := by simp [w]
    have hw_im : w.im = s.im := by simp [w]
    have hw_re_pos : 0 < w.re := by linarith
    have hre_calc : (-(s - 1 / 2) * Complex.log w).re =
        -(s.re - 1 / 2) * Real.log ‖w‖ + s.im * w.arg := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.sub_re, Complex.div_ofNat_re,
        Complex.one_re, Complex.neg_im, Complex.sub_im, Complex.div_ofNat_im, Complex.one_im,
        Complex.log_re, Complex.log_im]
      ring
    rw [hre_calc]
    have harg := im_mul_arg_sub_pi_div_two_abs_le hw_re_pos
    rw [hw_im, hw_re] at harg
    have harg_b := abs_le.mp harg
    have hnorm_lo : (1 + |s.im|) / 2 ≤ ‖w‖ := by
      have h1 : (1 : ℝ) ≤ ‖w‖ := by
        calc (1 : ℝ) ≤ w.re := by linarith
          _ ≤ |w.re| := le_abs_self _
          _ ≤ ‖w‖ := Complex.abs_re_le_norm w
      have h2 : |s.im| ≤ ‖w‖ := by rw [← hw_im]; exact Complex.abs_im_le_norm w
      linarith
    have hnorm_pos : 0 < ‖w‖ := by linarith [abs_nonneg s.im]
    have hnorm_hi : ‖w‖ ≤ 3 * (1 + |s.im|) := by
      have h1 : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      rw [abs_of_pos hw_re_pos, hw_re, hw_im] at h1
      linarith [abs_nonneg s.im]
    have hlog_lo : Real.log (1 + |s.im|) - Real.log 2 ≤ Real.log ‖w‖ := by
      have h := Real.log_le_log (by positivity) hnorm_lo
      rwa [Real.log_div (by positivity) two_ne_zero] at h
    have hlog_hi : Real.log ‖w‖ ≤ Real.log (1 + |s.im|) + Real.log 3 := by
      have h := Real.log_le_log hnorm_pos hnorm_hi
      rw [Real.log_mul (by norm_num) (by positivity)] at h
      linarith
    have hlog2 : Real.log 2 ≤ 2 := by
      have : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      simpa [Real.log_exp] using Real.log_le_log zero_lt_two this
    have hlog3 : Real.log 3 ≤ 2 := by
      have : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) this
    have hc_nn : 0 ≤ s.re - 1 / 2 := by linarith
    have hc_le : s.re - 1 / 2 ≤ 1 := by linarith
    constructor <;> nlinarith [Real.log_pos one_lt_two, Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  have hf_diff : DiffContOnCl ℂ f (Complex.re ⁻¹' Set.Ioo (1 / 2) (3 / 2)) := by
    have hdiff_strip : DifferentiableOn ℂ f (Complex.re ⁻¹' Set.Icc (1 / 2) (3 / 2)) := by
      intro s hs
      have hs_re : (1 / 2 : ℝ) ≤ s.re := hs.1
      have hG : DifferentiableAt ℂ Complex.Gamma s :=
        Complex.differentiableAt_Gamma s fun m hm ↦ by
          have := congrArg Complex.re hm
          simp only [Complex.neg_re, Complex.natCast_re] at this
          linarith [Nat.cast_nonneg (α := ℝ) m]
      have hsp : s + 1 ∈ Complex.slitPlane := Or.inl (by simp; linarith)
      have hL : DifferentiableAt ℂ (fun z ↦ Complex.log (z + 1)) s :=
        (Complex.hasDerivAt_log hsp).differentiableAt.comp s (differentiableAt_id.add_const 1)
      have hE : DifferentiableAt ℂ (fun z ↦ Complex.exp (-(z - 1 / 2) * Complex.log (z + 1))) s :=
        ((differentiableAt_id.sub_const (1 / 2 : ℂ)).neg.mul hL).cexp
      exact (hG.mul hE).differentiableWithinAt
    have hcl : closure (Complex.re ⁻¹' Set.Ioo (1 / 2) (3 / 2)) ⊆
        Complex.re ⁻¹' Set.Icc (1 / 2) (3 / 2) :=
      closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
        (isClosed_Icc.preimage Complex.continuous_re)
    exact ⟨hdiff_strip.mono (Set.preimage_mono Set.Ioo_subset_Icc_self),
      hdiff_strip.continuousOn.mono hcl⟩
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 3 / 2)).exists_bound_of_continuousOn
    (f := Real.Gamma) fun x hx ↦
      (Real.differentiableAt_Gamma fun m hm ↦ by
        linarith [hx.1, Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt
  have hB : ∃ c < π / (3 / 2 - 1 / 2), ∃ B,
      f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo (1 / 2) (3 / 2))]
        fun z ↦ Real.exp (B * Real.exp (c * |z.im|)) := by
    refine ⟨1, by rw [show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, div_one]; linarith [Real.two_le_pi],
      π / 2, Asymptotics.IsBigO.of_bound (max M₀ 0 * Real.exp 5) ?_⟩
    rw [Filter.eventually_inf_principal]
    filter_upwards with z hz
    have hz_lo : (1 / 2 : ℝ) ≤ z.re := hz.1.le
    have hz_hi : z.re ≤ 3 / 2 := hz.2.le
    have hG : ‖Complex.Gamma z‖ ≤ max M₀ 0 := by
      have h1 := norm_Gamma_le_real_Gamma (by linarith : 0 < z.re)
      have h2 := hM₀ z.re ⟨hz_lo, hz_hi⟩
      rw [Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by linarith)).le] at h2
      exact h1.trans (h2.trans (le_max_left _ _))
    have hE : ‖Complex.exp (-(z - 1 / 2) * Complex.log (z + 1))‖ ≤
        Real.exp 5 * Real.exp (π / 2 * Real.exp (1 * |z.im|)) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hre_hi := (hlog_re z hz_lo hz_hi).2
      have hlog_nn : 0 ≤ Real.log (1 + |z.im|) := Real.log_nonneg (by linarith [abs_nonneg z.im])
      have hexp_ge : |z.im| ≤ Real.exp (1 * |z.im|) := by
        rw [one_mul]; linarith [Real.add_one_le_exp |z.im|]
      have hterm_nn : 0 ≤ (z.re - 1 / 2) * Real.log (1 + |z.im|) :=
        mul_nonneg (by linarith) hlog_nn
      nlinarith [Real.pi_pos]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    dsimp only [f]
    rw [norm_mul]
    calc ‖Complex.Gamma z‖ * ‖Complex.exp (-(z - 1 / 2) * Complex.log (z + 1))‖
        ≤ max M₀ 0 * (Real.exp 5 * Real.exp (π / 2 * Real.exp (1 * |z.im|))) := by gcongr
      _ = max M₀ 0 * Real.exp 5 * Real.exp (π / 2 * Real.exp (1 * |z.im|)) := by ring
  set C₀ : ℝ := √(2 * π) * Real.exp 5
  have hleft : ∀ z : ℂ, z.re = 1 / 2 → ‖f z‖ ≤ C₀ := by
    intro z hz
    have hG := norm_Gamma_re_half_le hz
    have hre_hi := (hlog_re z (by linarith) (by linarith)).2
    rw [hz, sub_self, neg_zero, zero_mul, zero_add] at hre_hi
    dsimp only [f]
    rw [norm_mul, Complex.norm_exp]
    calc ‖Complex.Gamma z‖ * Real.exp (-(z - 1 / 2) * Complex.log (z + 1)).re
        ≤ (√(2 * π) * Real.exp (-π * |z.im| / 2)) * Real.exp (π * |z.im| / 2 + 5) := by
          gcongr
      _ = C₀ * (Real.exp (-π * |z.im| / 2) * Real.exp (π * |z.im| / 2)) := by
          dsimp only [C₀]; rw [Real.exp_add]; ring
      _ = C₀ := by
          rw [← Real.exp_add, show -π * |z.im| / 2 + π * |z.im| / 2 = 0 by ring,
            Real.exp_zero, mul_one]
  have hright : ∀ z : ℂ, z.re = 3 / 2 → ‖f z‖ ≤ C₀ := by
    intro z hz
    have hG := norm_Gamma_re_three_halves_le hz
    have hre_hi := (hlog_re z (by linarith) (by linarith)).2
    rw [hz, show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, neg_one_mul] at hre_hi
    dsimp only [f]
    rw [norm_mul, Complex.norm_exp]
    have hpow : Real.exp (-Real.log (1 + |z.im|) + π * |z.im| / 2 + 5) =
        (1 + |z.im|)⁻¹ * Real.exp (π * |z.im| / 2) * Real.exp 5 := by
      rw [Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)]
    calc ‖Complex.Gamma z‖ * Real.exp (-(z - 1 / 2) * Complex.log (z + 1)).re
        ≤ (√(2 * π) * (1 + |z.im|) * Real.exp (-π * |z.im| / 2)) *
            Real.exp (-Real.log (1 + |z.im|) + π * |z.im| / 2 + 5) := by gcongr
      _ = C₀ * ((1 + |z.im|) * (1 + |z.im|)⁻¹) *
            (Real.exp (-π * |z.im| / 2) * Real.exp (π * |z.im| / 2)) := by
          dsimp only [C₀]; rw [hpow]; ring
      _ = C₀ := by
          rw [mul_inv_cancel₀ (by positivity), ← Real.exp_add,
            show -π * |z.im| / 2 + π * |z.im| / 2 = 0 by ring, Real.exp_zero, mul_one, mul_one]
  refine ⟨C₀ * Real.exp 5, by positivity, fun s hs_lo hs_hi ↦ ?_⟩
  have hmid := PhragmenLindelof.vertical_strip hf_diff hB hleft hright hs_lo hs_hi
  have hrecover : Complex.Gamma s = f s * Complex.exp ((s - 1 / 2) * Complex.log (s + 1)) := by
    dsimp only [f]
    rw [mul_assoc, ← Complex.exp_add, show -(s - 1 / 2) * Complex.log (s + 1) +
      (s - 1 / 2) * Complex.log (s + 1) = 0 by ring, Complex.exp_zero, mul_one]
  have hre_lo := (hlog_re s hs_lo hs_hi).1
  have hre_pos : ((s - 1 / 2) * Complex.log (s + 1)).re ≤
      (s.re - 1 / 2) * Real.log (1 + |s.im|) - π * |s.im| / 2 + 5 := by
    have : ((s - 1 / 2) * Complex.log (s + 1)).re = -(-(s - 1 / 2) * Complex.log (s + 1)).re := by
      rw [← Complex.neg_re, neg_mul, neg_neg]
    linarith
  rw [hrecover, norm_mul, Complex.norm_exp]
  have hpow : Real.exp ((s.re - 1 / 2) * Real.log (1 + |s.im|) - π * |s.im| / 2 + 5) =
      Real.exp 5 * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-π * |s.im| / 2) := by
    rw [show (s.re - 1 / 2) * Real.log (1 + |s.im|) - π * |s.im| / 2 + 5 =
      5 + (s.re - 1 / 2) * Real.log (1 + |s.im|) + (-π * |s.im| / 2) by ring,
      Real.exp_add, Real.exp_add, mul_comm (s.re - 1 / 2),
      ← Real.rpow_def_of_pos (by positivity)]
  calc ‖f s‖ * Real.exp ((s - 1 / 2) * Complex.log (s + 1)).re
      ≤ C₀ * Real.exp ((s.re - 1 / 2) * Real.log (1 + |s.im|) - π * |s.im| / 2 + 5) := by
        gcongr
    _ = C₀ * Real.exp 5 * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-π * |s.im| / 2) := by
        rw [hpow]; ring

private lemma exists_norm_Gamma_le_on_strip {B : ℝ} (_hB : (1 / 4 : ℝ) ≤ B) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ s : ℂ, (1 / 4 : ℝ) ≤ s.re → s.re ≤ B →
      ‖Complex.Gamma s‖ ≤ c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-π * |s.im| / 2) := by
  have hright_ind : ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re →
      s.re ≤ 3 / 2 + (n : ℝ) →
      ‖Complex.Gamma s‖ ≤ C * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-π * |s.im| / 2) := by
    intro n
    induction n with
    | zero =>
      simpa using exists_norm_Gamma_le_on_base_strip
    | succ k ih =>
      obtain ⟨C, hC, hbd⟩ := ih
      refine ⟨max C (C * (3 / 2 + (k : ℝ))), by positivity, fun s hs_lo hs_hi ↦ ?_⟩
      by_cases hle : s.re ≤ 3 / 2 + (k : ℝ)
      · exact (hbd s hs_lo hle).trans (by gcongr; exact le_max_left _ _)
      · push Not at hle
        have hkr : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hsm1_lo : (1 / 2 : ℝ) ≤ (s - 1).re := by simp; linarith
        have hsm1_hi : (s - 1).re ≤ 3 / 2 + (k : ℝ) := by simp; push_cast at hs_hi; linarith
        have hsm1_ne : s - 1 ≠ 0 := fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith
        have hrec : Complex.Gamma s = (s - 1) * Complex.Gamma (s - 1) := by
          have := Complex.Gamma_add_one (s - 1) hsm1_ne
          simpa using this
        have hnorm_sm1 : ‖s - 1‖ ≤ (3 / 2 + (k : ℝ)) * (1 + |s.im|) := by
          have h1 : ‖s - 1‖ ≤ |(s - 1).re| + |(s - 1).im| := Complex.norm_le_abs_re_add_abs_im _
          rw [abs_of_pos (by linarith : 0 < (s - 1).re)] at h1
          simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
            sub_zero] at h1 hsm1_hi
          nlinarith [abs_nonneg s.im]
        have hprev := hbd (s - 1) hsm1_lo hsm1_hi
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at hprev
        rw [hrec, norm_mul]
        calc ‖s - 1‖ * ‖Complex.Gamma (s - 1)‖
            ≤ ((3 / 2 + (k : ℝ)) * (1 + |s.im|)) *
                (C * (1 + |s.im|) ^ (s.re - 1 - 1 / 2) * Real.exp (-π * |s.im| / 2)) := by gcongr
          _ = C * (3 / 2 + (k : ℝ)) * ((1 + |s.im|) ^ (s.re - 1 - 1 / 2) * (1 + |s.im|)) *
                Real.exp (-π * |s.im| / 2) := by ring
          _ = C * (3 / 2 + (k : ℝ)) * (1 + |s.im|) ^ (s.re - 1 / 2) *
                Real.exp (-π * |s.im| / 2) := by
              rw [show s.re - 1 / 2 = (s.re - 1 - 1 / 2) + 1 by ring,
                Real.rpow_add (by positivity), Real.rpow_one]
          _ ≤ max C (C * (3 / 2 + (k : ℝ))) * (1 + |s.im|) ^ (s.re - 1 / 2) *
                Real.exp (-π * |s.im| / 2) := by gcongr; exact le_max_right _ _
  set N : ℕ := ⌈B⌉₊
  obtain ⟨C, hC, hbd⟩ := hright_ind N
  refine ⟨8 * C, by positivity, fun s hs_lo hs_hi ↦ ?_⟩
  by_cases hhalf : (1 / 2 : ℝ) ≤ s.re
  · have hleN : s.re ≤ 3 / 2 + (N : ℝ) := by
      have h1 : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
      linarith
    exact (hbd s hhalf hleN).trans (by gcongr; linarith)
  · push Not at hhalf
    have hs_ne : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs_lo; linarith
    have hs1_lo : (1 / 2 : ℝ) ≤ (s + 1).re := by simp; linarith
    have hs1_hi : (s + 1).re ≤ 3 / 2 + (N : ℝ) := by
      have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      simp; linarith
    have hprev := hbd (s + 1) hs1_lo hs1_hi
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at hprev
    have hnorm_s : (1 / 8 : ℝ) * (1 + |s.im|) ≤ ‖s‖ := by
      have h1 : (1 / 4 : ℝ) ≤ ‖s‖ :=
        hs_lo.trans ((le_abs_self s.re).trans (Complex.abs_re_le_norm s))
      have h2 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
      linarith
    have hrec : ‖Complex.Gamma s‖ = ‖Complex.Gamma (s + 1)‖ / ‖s‖ := by
      rw [Complex.Gamma_add_one s hs_ne, norm_mul, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hs_ne)]
    rw [hrec]
    calc ‖Complex.Gamma (s + 1)‖ / ‖s‖
        ≤ (C * (1 + |s.im|) ^ (s.re + 1 - 1 / 2) * Real.exp (-π * |s.im| / 2)) /
            ((1 / 8 : ℝ) * (1 + |s.im|)) :=
          div_le_div₀ (by positivity) hprev (by positivity) hnorm_s
      _ = 8 * C * ((1 + |s.im|) ^ (s.re + 1 - 1 / 2) / (1 + |s.im|)) *
            Real.exp (-π * |s.im| / 2) := by
          rw [div_mul_eq_div_div_swap, show (1 / 8 : ℝ) = (8 : ℝ)⁻¹ by norm_num, div_inv_eq_mul]
          ring
      _ = 8 * C * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-π * |s.im| / 2) := by
          rw [show s.re + 1 - 1 / 2 = (s.re - 1 / 2) + 1 by ring,
            Real.rpow_add (by positivity), Real.rpow_one, mul_div_cancel_right₀ _ (by positivity)]

/- ### Section 4: Functional-equation growth and imaginary-axis convexity bound -/

/-- Upper bound for the functional-equation factor `2 * (2π)^{-s} * Γ(s) * cos(π s / 2)`
on `1 / 2 ≤ Re s ≤ B`. -/
private lemma exists_norm_chi_factor_le {B : ℝ} (hB : (1 / 2 : ℝ) ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ B →
      ‖(2 : ℂ) * (2 * (π : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos (π * s / 2)‖ ≤
        C * (1 + |s.im|) ^ (s.re - 1 / 2) := by
  obtain ⟨c₂, hc₂, hst⟩ := exists_norm_Gamma_le_on_strip (B := B) (by linarith)
  refine ⟨2 * c₂, by positivity, fun s hs_lo hs_hi ↦ ?_⟩
  have hGamma := hst s (by linarith) hs_hi
  have h2pi : ‖(2 * (π : ℂ)) ^ (-s)‖ ≤ 1 := by
    have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos, neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by linarith)
  have hcos : ‖Complex.cos (π * s / 2)‖ ≤ Real.exp (π * |s.im| / 2) := by
    rw [Complex.cos]
    have him1 : (π * s / 2 * I).re = -(π * s.im / 2) := by
      simp [Complex.mul_re, Complex.div_ofNat_re]
    have him2 : (-(π * s / 2) * I).re = π * s.im / 2 := by
      simp [Complex.mul_re, Complex.div_ofNat_re]
    calc ‖(Complex.exp (π * s / 2 * I) + Complex.exp (-(π * s / 2) * I)) / 2‖
        = ‖Complex.exp (π * s / 2 * I) + Complex.exp (-(π * s / 2) * I)‖ / 2 := by
            rw [norm_div, Complex.norm_ofNat]
      _ ≤ (‖Complex.exp (π * s / 2 * I)‖ + ‖Complex.exp (-(π * s / 2) * I)‖) / 2 := by
            gcongr; exact norm_add_le _ _
      _ = (Real.exp (-(π * s.im / 2)) + Real.exp (π * s.im / 2)) / 2 := by
            rw [Complex.norm_exp, Complex.norm_exp, him1, him2]
      _ ≤ (Real.exp (π * |s.im| / 2) + Real.exp (π * |s.im| / 2)) / 2 := by
            gcongr
            · have : -s.im ≤ |s.im| := neg_le_abs s.im
              nlinarith [Real.pi_pos]
            · have : s.im ≤ |s.im| := le_abs_self s.im
              nlinarith [Real.pi_pos]
      _ = Real.exp (π * |s.im| / 2) := by ring
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  calc 2 * ‖(2 * (π : ℂ)) ^ (-s)‖ * ‖Complex.Gamma s‖ * ‖Complex.cos (π * s / 2)‖
      ≤ 2 * 1 * (c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-π * |s.im| / 2)) *
          Real.exp (π * |s.im| / 2) := by gcongr
    _ = 2 * c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) *
          (Real.exp (-π * |s.im| / 2) * Real.exp (π * |s.im| / 2)) := by ring
    _ = 2 * c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) := by
          rw [← Real.exp_add, show -π * |s.im| / 2 + π * |s.im| / 2 = 0 by ring, Real.exp_zero,
            mul_one]

/-- Polynomial vertical-strip bound for `riemannZeta` on any strip `a ≤ s.re ≤ b` at height
`1 ≤ |s.im|`. -/
private lemma exists_norm_riemannZeta_le_on_strip (a b : ℝ) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * (1 + |s.im|) ^ A := by
  set B : ℝ := max (1 / 2) (max b (1 - a))
  obtain ⟨Cχ, hCχ, hχ⟩ := exists_norm_chi_factor_le (B := B) (le_max_left _ _)
  set C₀ : ℝ := max (4 + 2 * B) (Cχ * (4 + 2 * B))
  set A₀ : ℝ := max 1 (B + 1 / 2)
  refine ⟨C₀, A₀, by positivity, by positivity, fun s hsa hsb him ↦ ?_⟩
  rcases le_or_gt (1 / 2 : ℝ) s.re with hge | hlt
  · have h1 := norm_riemannZeta_le_of_half_le_re hge him
    have hsb' : s.re ≤ B := hsb.trans ((le_max_left _ _).trans (le_max_right _ _))
    have hbase : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
    calc ‖riemannZeta s‖ ≤ 4 * (1 + |s.im|) + 2 * B * (1 + |s.im|) := by
            nlinarith [abs_nonneg s.im]
      _ = (4 + 2 * B) * (1 + |s.im|) ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
      _ ≤ C₀ * (1 + |s.im|) ^ A₀ := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_left _ _
  · -- Use functional equation `ζ(s) = χ(1 - s) * ζ(1 - s)`
    set w : ℂ := 1 - s
    have hw_re_lo : (1 / 2 : ℝ) ≤ w.re := by simp [w]; linarith
    have hw_re_hi : w.re ≤ B := by
      simp only [w, sub_re, one_re]
      exact (by linarith : 1 - s.re ≤ 1 - a).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hw_im : |w.im| = |s.im| := by simp [w]
    have hw_not_neg : ∀ n : ℕ, w ≠ -n := fun n h ↦ by
      have := congrArg Complex.re h
      simp only [neg_re, natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw_ne_one : w ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h
      simp only [w, sub_im, one_im, zero_sub, neg_eq_zero] at this
      rw [this, abs_zero] at him; linarith
    have hfe := riemannZeta_one_sub hw_not_neg hw_ne_one
    rw [show 1 - w = s by simp [w]] at hfe
    rw [hfe, norm_mul]
    have hχ_bd := hχ w hw_re_lo hw_re_hi
    have hζ_bd := norm_riemannZeta_le_of_half_le_re hw_re_lo (by rwa [hw_im])
    rw [hw_im] at hχ_bd hζ_bd
    have hbase : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
    calc ‖(2 : ℂ) * (2 * (π : ℂ)) ^ (-w) * Complex.Gamma w * Complex.cos (π * w / 2)‖ *
          ‖riemannZeta w‖
        ≤ (Cχ * (1 + |s.im|) ^ (w.re - 1 / 2)) * ((4 + 2 * B) * (1 + |s.im|)) := by
          gcongr; nlinarith [abs_nonneg s.im]
      _ = (Cχ * (4 + 2 * B)) * (1 + |s.im|) ^ (w.re + 1 / 2) := by
          rw [show (1 + |s.im|) ^ (w.re + 1 / 2) =
            (1 + |s.im|) ^ (w.re - 1 / 2) * (1 + |s.im|) by
              rw [show w.re + 1 / 2 = (w.re - 1 / 2) + 1 by ring,
                Real.rpow_add (by positivity), Real.rpow_one]]
          ring
      _ ≤ C₀ * (1 + |s.im|) ^ A₀ := by
          gcongr
          · exact le_max_right _ _
          · exact (by linarith : w.re + 1 / 2 ≤ B + 1 / 2).trans (le_max_right _ _)


/-- **Convexity bound on the imaginary axis**: there exists an absolute constant `C > 0` such
that for all `t : ℝ`,
`‖riemannZeta (t * I)‖ ≤ C * (1 + |t|) ^ (1 / 2 : ℝ) * Real.log (2 + |t|)`. -/
private lemma exists_norm_riemannZeta_im_le :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖riemannZeta ((t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ (1 / 2 : ℝ) * Real.log (2 + |t|) := by
  -- Get Stirling functional-equation constant on `[1/2, 2]`
  obtain ⟨Cχ, hCχ, hχ⟩ := exists_norm_chi_factor_le (B := 2) (by norm_num)
  -- Get polynomial bound on `[-1/2, 3/2]` for `|Im s| ≥ 1`
  obtain ⟨Cs, As, hCs, hAs, hstrip⟩ := exists_norm_riemannZeta_le_on_strip (-1 / 2) (3 / 2)
  -- Compact bound for `riemannZeta₁` on `[-1/2, 3/2] × [-2, 2]`
  have hcomp : IsCompact (Set.Icc (-1 / 2 : ℝ) (3 / 2) ×ℂ Set.Icc (-2 : ℝ) 2) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn
    differentiable_riemannZeta₁.continuous.continuousOn
  set M₁ : ℝ := max 1 M₀
  -- Compact bound for `riemannZeta (t * I)` on `|t| ≤ 3`
  have hcomp0 : IsCompact (Set.Icc (-3 : ℝ) 3) := isCompact_Icc
  have hcont0 :
      ContinuousOn (fun t : ℝ ↦ riemannZeta ((t : ℂ) * I)) (Set.Icc (-3 : ℝ) 3) := by
    intro t _
    have hne : (t : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    exact ((differentiableAt_riemannZeta hne).continuousAt.comp
      (f := fun u : ℝ ↦ (u : ℂ) * I) (by fun_prop)).continuousWithinAt
  obtain ⟨M₂, hM₂⟩ := hcomp0.exists_bound_of_continuousOn hcont0
  -- Gaussian peak bound: `∀ u ≥ 0, exp (-u^2) * (1 + u) ≤ 2`
  have hgauss : ∀ u : ℝ, 0 ≤ u → Real.exp (-(u ^ 2)) * (1 + u) ≤ 2 := by
    intro u hu
    have h1 : 1 + u ^ 2 ≤ Real.exp (u ^ 2) := by
      linarith [Real.add_one_le_exp (u ^ 2)]
    have h2 : 1 + u ≤ 2 * (1 + u ^ 2) := by nlinarith [sq_nonneg (u - 1)]
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith
  set C_big : ℝ := max (M₂ / Real.log 2 + 1)
    (2 * Real.exp 4 * max 1 (Cχ * 2) * (2 * Real.exp 1) * 4)
  refine ⟨C_big, by positivity, fun t ↦ ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge : Real.log 2 ≤ Real.log (2 + |t|) :=
    Real.log_le_log zero_lt_two (by linarith [abs_nonneg t])
  by_cases ht3 : |t| ≤ 3
  · have hmem : t ∈ Set.Icc (-3 : ℝ) 3 := abs_le.mp ht3
    have hb := hM₂ t hmem
    have hpow1 : (1 : ℝ) ≤ (1 + |t|) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
    calc ‖riemannZeta ((t : ℂ) * I)‖ ≤ M₂ := hb
      _ ≤ (M₂ / Real.log 2 + 1) * 1 * Real.log 2 := by
          have : M₂ / Real.log 2 * Real.log 2 = M₂ := div_mul_cancel₀ M₂ hlog2.ne'
          nlinarith
      _ ≤ C_big * (1 + |t|) ^ (1 / 2 : ℝ) * Real.log (2 + |t|) := by
          gcongr
          exact le_max_left _ _
  · push Not at ht3
    set δ : ℝ := 1 / (2 * Real.log (2 + |t|))
    have hlog_gt1 : 1 < Real.log (2 + |t|) := by
      have : Real.exp 1 < 2 + |t| := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) this
    have hδ_pos : 0 < δ := by positivity
    have hδ_le : δ ≤ 1 / 2 := by
      dsimp only [δ]
      rw [div_le_iff₀ (by positivity)]
      linarith
    -- Define `h z = exp ((z - t * I)^2) * riemannZeta₁ z / (z + 2)` on strip `[-δ, 1 + δ]`
    set h : ℂ → ℂ := fun z ↦
      Complex.exp ((z - (t : ℂ) * I) ^ 2) * riemannZeta₁ z / (z + 2)
    have h_diff_strip : DifferentiableOn ℂ h (Complex.re ⁻¹' Set.Icc (-δ) (1 + δ)) := by
      intro z hz
      have hz2 : z + 2 ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0
        simp only [add_re, re_ofNat, zero_re] at this
        have : -δ ≤ z.re := hz.1
        linarith
      refine DifferentiableAt.differentiableWithinAt ?_
      exact (((differentiableAt_id.sub_const _).pow 2).cexp.mul
        (differentiable_riemannZeta₁ z)).div (differentiableAt_id.add_const 2) hz2
    have h_diffCont : DiffContOnCl ℂ h (Complex.re ⁻¹' Set.Ioo (-δ) (1 + δ)) := by
      have hcl : closure (Complex.re ⁻¹' Set.Ioo (-δ) (1 + δ)) ⊆
          Complex.re ⁻¹' Set.Icc (-δ) (1 + δ) := by
        refine closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self) ?_
        exact isClosed_Icc.preimage Complex.continuous_re
      exact ⟨h_diff_strip.mono (Set.preimage_mono Set.Ioo_subset_Icc_self),
        (h_diff_strip.continuousOn).mono hcl⟩
    -- Helper bound on `‖(w - 1) / (w + 2)‖ ≤ 1` for `w.re ≥ -1/2`
    have hrat_le : ∀ w : ℂ, (-1 / 2 : ℝ) ≤ w.re → ‖(w - 1) / (w + 2)‖ ≤ 1 := by
      intro w hw
      rw [norm_div, div_le_one (by
        rw [norm_pos_iff]; intro h0; have := congrArg Complex.re h0; simp at this; linarith)]
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [sub_re, one_re, sub_im, one_im, sub_zero, add_re, re_ofNat, add_im, im_ofNat,
        add_zero]
      nlinarith
    -- Growth bound on strip `[-δ, 1 + δ]`
    have h_growth : ∃ c < π / ((1 + δ) - (-δ)), ∃ B,
        h =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo (-δ) (1 + δ))]
          fun w ↦ Real.exp (B * Real.exp (c * |w.im|)) := by
      have hc_lt : (1 : ℝ) < π / ((1 + δ) - (-δ)) := by
        rw [lt_div_iff₀ (by linarith)]
        linarith [Real.pi_gt_three]
      refine ⟨1, hc_lt, As, Asymptotics.IsBigO.of_bound (Real.exp 4 * (M₁ + Cs)) ?_⟩
      rw [Filter.eventually_inf_principal]
      filter_upwards with w hw_mem
      have hw_re_lo : (-1 / 2 : ℝ) ≤ w.re := by linarith [hw_mem.1]
      have hw_re_hi : w.re ≤ 3 / 2 := by linarith [hw_mem.2]
      have hexp_bd : ‖Complex.exp ((w - (t : ℂ) * I) ^ 2)‖ ≤ Real.exp 4 := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        have hsq : ((w - (t : ℂ) * I) ^ 2).re = w.re ^ 2 - (w.im - t) ^ 2 := by
          simp [sq, Complex.mul_re]
        rw [hsq]
        nlinarith [sq_nonneg (w.im - t)]
      have hzeta_bd : ‖riemannZeta₁ w / (w + 2)‖ ≤ M₁ + Cs * (1 + |w.im|) ^ As := by
        by_cases him1 : |w.im| ≤ 1
        · have hmem : w ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2) ×ℂ Set.Icc (-2 : ℝ) 2 :=
            ⟨⟨hw_re_lo, hw_re_hi⟩, by have := abs_le.mp him1; constructor <;> linarith⟩
          have hw2 : (1 : ℝ) ≤ ‖w + 2‖ := by
            calc (1 : ℝ) ≤ w.re + 2 := by linarith
              _ ≤ |w.re + 2| := le_abs_self _
              _ ≤ ‖w + 2‖ := by simpa using Complex.abs_re_le_norm (w + 2)
          rw [norm_div]
          have hM0_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ w hmem)
          calc ‖riemannZeta₁ w‖ / ‖w + 2‖ ≤ M₀ / 1 :=
                  div_le_div₀ hM0_nn (hM₀ w hmem) zero_lt_one hw2
            _ = M₀ := div_one _
            _ ≤ M₁ + Cs * (1 + |w.im|) ^ As := by
                  have : 0 ≤ Cs * (1 + |w.im|) ^ As := by positivity
                  linarith [le_max_right 1 M₀]
        · push Not at him1
          have hw1 : w ≠ 1 := fun h0 ↦ by rw [h0, one_im, abs_zero] at him1; linarith
          have hz1 : riemannZeta₁ w = (w - 1) * riemannZeta w := by
            rw [riemannZeta_eq_inv_sub_mul hw1]; field_simp [sub_ne_zero.mpr hw1]
          rw [hz1, mul_div_right_comm, norm_mul]
          calc ‖(w - 1) / (w + 2)‖ * ‖riemannZeta w‖
              ≤ 1 * (Cs * (1 + |w.im|) ^ As) :=
                mul_le_mul (hrat_le w hw_re_lo) (hstrip w hw_re_lo hw_re_hi him1.le)
                  (norm_nonneg _) zero_le_one
            _ ≤ M₁ + Cs * (1 + |w.im|) ^ As := by linarith [le_max_left 1 M₀]
      have hpow_le_exp : (1 + |w.im|) ^ As ≤ Real.exp (As * Real.exp (1 * |w.im|)) := by
        rw [Real.rpow_def_of_pos (by positivity)]
        refine Real.exp_le_exp.mpr ?_
        have hlog : Real.log (1 + |w.im|) ≤ |w.im| := by
          have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + |w.im|)
          linarith
        have hexp1 : |w.im| ≤ Real.exp (1 * |w.im|) := by
          rw [one_mul]; linarith [Real.add_one_le_exp |w.im|]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hlog.trans hexp1) hAs
      have hexp_ge1 : 1 ≤ Real.exp (As * Real.exp (1 * |w.im|)) :=
        Real.one_le_exp (by positivity)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      dsimp only [h]
      rw [mul_div_assoc, norm_mul]
      calc ‖Complex.exp ((w - (t : ℂ) * I) ^ 2)‖ * ‖riemannZeta₁ w / (w + 2)‖
          ≤ Real.exp 4 * (M₁ + Cs * (1 + |w.im|) ^ As) := by gcongr
        _ ≤ Real.exp 4 * (M₁ * Real.exp (As * Real.exp (1 * |w.im|)) +
            Cs * Real.exp (As * Real.exp (1 * |w.im|))) := by
            gcongr
            exact le_mul_of_one_le_right (by positivity) hexp_ge1
        _ = Real.exp 4 * (M₁ + Cs) * Real.exp (As * Real.exp (1 * |w.im|)) := by ring
    -- Unified edge constant `C_edge`
    set C_edge : ℝ := 2 * Real.exp 4 * max 1 Cχ * (1 + |t|) ^ (1 / 2 + δ) * (1 + 1 / δ)
    have h_right : ∀ w : ℂ, w.re = 1 + δ → ‖h w‖ ≤ C_edge := by
      intro w hw
      have hw1 : w ≠ 1 := fun h0 ↦ by rw [h0, one_re] at hw; linarith
      have hw_gt1 : 1 < w.re := by linarith
      have hzeta := norm_riemannZeta_le_one_add_inv hw_gt1
      rw [hw, add_sub_cancel_left] at hzeta
      have hz1 : riemannZeta₁ w = (w - 1) * riemannZeta w := by
        rw [riemannZeta_eq_inv_sub_mul hw1]; field_simp [sub_ne_zero.mpr hw1]
      have hexp_bd : ‖Complex.exp ((w - (t : ℂ) * I) ^ 2)‖ ≤ Real.exp 4 := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        have hsq : ((w - (t : ℂ) * I) ^ 2).re = w.re ^ 2 - (w.im - t) ^ 2 := by
          simp [sq, Complex.mul_re]
        rw [hsq, hw]
        nlinarith [sq_nonneg (w.im - t)]
      dsimp only [h]
      rw [hz1, show Complex.exp ((w - (t : ℂ) * I) ^ 2) * ((w - 1) * riemannZeta w) / (w + 2) =
          Complex.exp ((w - (t : ℂ) * I) ^ 2) * ((w - 1) / (w + 2)) * riemannZeta w by ring,
        norm_mul, norm_mul]
      have hpow1 : 1 ≤ (1 + |t|) ^ (1 / 2 + δ) :=
        Real.one_le_rpow (by linarith [abs_nonneg t]) (by linarith)
      calc ‖Complex.exp ((w - (t : ℂ) * I) ^ 2)‖ *
              ‖(w - 1) / (w + 2)‖ * ‖riemannZeta w‖
          ≤ Real.exp 4 * 1 * (1 + 1 / δ) := by
            gcongr
            exact hrat_le w (by linarith)
        _ ≤ 2 * Real.exp 4 * max 1 Cχ * (1 + |t|) ^ (1 / 2 + δ) * (1 + 1 / δ) := by
            have h1 : 1 ≤ max 1 Cχ := le_max_left _ _
            have h2 : 0 ≤ 1 + 1 / δ := by positivity
            have h3 : Real.exp 4 ≤ 2 * Real.exp 4 * max 1 Cχ * (1 + |t|) ^ (1 / 2 + δ) := by
              have hexp_pos : 0 < Real.exp 4 := Real.exp_pos 4
              calc Real.exp 4 = 1 * Real.exp 4 * 1 * 1 := by ring
                _ ≤ 2 * Real.exp 4 * max 1 Cχ * (1 + |t|) ^ (1 / 2 + δ) := by gcongr; norm_num
            nlinarith
    have h_left : ∀ w : ℂ, w.re = -δ → ‖h w‖ ≤ C_edge := by
      intro w hw
      have hw1 : w ≠ 1 := fun h0 ↦ by rw [h0, one_re] at hw; linarith
      have hz1 : riemannZeta₁ w = (w - 1) * riemannZeta w := by
        rw [riemannZeta_eq_inv_sub_mul hw1]; field_simp [sub_ne_zero.mpr hw1]
      set v : ℂ := 1 - w
      have hv_re : v.re = 1 + δ := by simp [v, hw]
      have hv_im : |v.im| = |w.im| := by simp [v]
      have hv_not_neg : ∀ n : ℕ, v ≠ -n := fun n h0 ↦ by
        have := congrArg Complex.re h0
        simp only [neg_re, natCast_re] at this
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hv_ne_one : v ≠ 1 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith
      have hfe := riemannZeta_one_sub hv_not_neg hv_ne_one
      rw [show 1 - v = w by simp [v]] at hfe
      have hχ_bd := hχ v (by linarith) (by linarith)
      rw [hv_re, hv_im, show 1 + δ - 1 / 2 = 1 / 2 + δ by ring] at hχ_bd
      have hζ_bd := norm_riemannZeta_le_one_add_inv (by linarith : 1 < v.re)
      rw [hv_re, add_sub_cancel_left] at hζ_bd
      have hζw : ‖riemannZeta w‖ ≤ Cχ * (1 + |w.im|) ^ (1 / 2 + δ) * (1 + 1 / δ) := by
        rw [hfe, norm_mul]
        exact mul_le_mul hχ_bd hζ_bd (norm_nonneg _) (by positivity)
      have hexp_bd : ‖Complex.exp ((w - (t : ℂ) * I) ^ 2)‖ ≤
          Real.exp 4 * Real.exp (-((w.im - t) ^ 2)) := by
        rw [Complex.norm_exp, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hsq : ((w - (t : ℂ) * I) ^ 2).re = w.re ^ 2 - (w.im - t) ^ 2 := by
          simp [sq, Complex.mul_re]
        rw [hsq, hw]
        nlinarith
      have him_split : (1 + |w.im|) ^ (1 / 2 + δ) ≤
          (1 + |t|) ^ (1 / 2 + δ) * (1 + |w.im - t|) := by
        have h1 : 1 + |w.im| ≤ (1 + |t|) * (1 + |w.im - t|) := by
          have htri : |w.im| ≤ |t| + |w.im - t| := by
            calc |w.im| = |t + (w.im - t)| := by ring_nf
              _ ≤ |t| + |w.im - t| := abs_add_le _ _
          nlinarith [abs_nonneg t, abs_nonneg (w.im - t)]
        calc (1 + |w.im|) ^ (1 / 2 + δ)
            ≤ ((1 + |t|) * (1 + |w.im - t|)) ^ (1 / 2 + δ) :=
              Real.rpow_le_rpow (by positivity) h1 (by linarith)
          _ = (1 + |t|) ^ (1 / 2 + δ) * (1 + |w.im - t|) ^ (1 / 2 + δ) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ ≤ (1 + |t|) ^ (1 / 2 + δ) * (1 + |w.im - t|) := by
              gcongr
              exact (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (w.im - t)])
                (by linarith : 1 / 2 + δ ≤ 1)).trans_eq (Real.rpow_one _)
      have hgauss_w : Real.exp (-((w.im - t) ^ 2)) * (1 + |w.im - t|) ≤ 2 := by
        simpa [sq_abs] using hgauss |w.im - t| (abs_nonneg _)
      dsimp only [h]
      rw [hz1, show Complex.exp ((w - (t : ℂ) * I) ^ 2) * ((w - 1) * riemannZeta w) / (w + 2) =
          Complex.exp ((w - (t : ℂ) * I) ^ 2) * ((w - 1) / (w + 2)) * riemannZeta w by ring,
        norm_mul, norm_mul]
      calc ‖Complex.exp ((w - (t : ℂ) * I) ^ 2)‖ *
              ‖(w - 1) / (w + 2)‖ * ‖riemannZeta w‖
          ≤ (Real.exp 4 * Real.exp (-((w.im - t) ^ 2))) * 1 *
              (Cχ * ((1 + |t|) ^ (1 / 2 + δ) * (1 + |w.im - t|)) * (1 + 1 / δ)) := by
            gcongr
            · exact hrat_le w (by linarith)
            · exact hζw.trans (by gcongr)
        _ = (Real.exp (-((w.im - t) ^ 2)) * (1 + |w.im - t|)) * Real.exp 4 * Cχ *
              (1 + |t|) ^ (1 / 2 + δ) * (1 + 1 / δ) := by ring
        _ ≤ 2 * Real.exp 4 * max 1 Cχ * (1 + |t|) ^ (1 / 2 + δ) * (1 + 1 / δ) := by
            gcongr
            exact le_max_right _ _
    have h_mid := PhragmenLindelof.vertical_strip h_diffCont h_growth h_left h_right
      (show -δ ≤ ((t : ℂ) * I).re by
        simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self]; linarith)
      (show ((t : ℂ) * I).re ≤ 1 + δ by
        simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self]; linarith)
    -- Unpack `‖h (t * I)‖`
    have ht_ne1 : (t : ℂ) * I ≠ 1 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this
    have hz1 :
        riemannZeta₁ ((t : ℂ) * I) = ((t : ℂ) * I - 1) * riemannZeta ((t : ℂ) * I) := by
      rw [riemannZeta_eq_inv_sub_mul ht_ne1]; field_simp [sub_ne_zero.mpr ht_ne1]
    have hrat_ge : (1 / 2 : ℝ) ≤ ‖((t : ℂ) * I - 1) / ((t : ℂ) * I + 2)‖ := by
      rw [norm_div, div_le_div_iff₀ (by norm_num) (by
        rw [norm_pos_iff]; intro h0; have := congrArg Complex.re h0; simp at this)]
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Complex.sq_norm,
        Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [sub_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        one_re, zero_sub, sub_im, mul_im, add_zero, one_im, add_re, re_ofNat, add_im, im_ofNat]
      nlinarith
    have hexp_mid : Complex.exp (((t : ℂ) * I - (t : ℂ) * I) ^ 2) = 1 := by simp
    have h_norm_mid : (1 / 2 : ℝ) * ‖riemannZeta ((t : ℂ) * I)‖ ≤ C_edge := by
      have heq_h : h ((t : ℂ) * I) = (((t : ℂ) * I - 1) / ((t : ℂ) * I + 2)) *
          riemannZeta ((t : ℂ) * I) := by
        dsimp only [h]; rw [hexp_mid, one_mul, hz1]; ring
      rw [heq_h, norm_mul] at h_mid
      exact (mul_le_mul_of_nonneg_right hrat_ge (norm_nonneg _)).trans h_mid
    -- Bound `(1 + |t|)^δ ≤ exp 1` and `1 + 1/δ ≤ 4 * log (2 + |t|)`
    have hpow_delta : (1 + |t|) ^ δ ≤ Real.exp 1 := by
      rw [Real.rpow_def_of_pos (by positivity)]
      refine Real.exp_le_exp.mpr ?_
      have hlog_le : Real.log (1 + |t|) ≤ Real.log (2 + |t|) :=
        Real.log_le_log (by positivity) (by linarith)
      dsimp only [δ]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith
    have hinv_delta : 1 + 1 / δ ≤ 4 * Real.log (2 + |t|) := by
      dsimp only [δ]
      rw [one_div_one_div]
      linarith
    have hC_edge_le : C_edge ≤ (C_big / 2) * (1 + |t|) ^ (1 / 2 : ℝ) * Real.log (2 + |t|) := by
      dsimp only [C_edge]
      rw [Real.rpow_add (by positivity)]
      have h1 : 2 * Real.exp 4 * max 1 Cχ * ((1 + |t|) ^ (1 / 2 : ℝ) * (1 + |t|) ^ δ) *
          (1 + 1 / δ) ≤
          2 * Real.exp 4 * max 1 Cχ * ((1 + |t|) ^ (1 / 2 : ℝ) * Real.exp 1) *
          (4 * Real.log (2 + |t|)) := by gcongr
      refine h1.trans ?_
      have hCbig : 2 * Real.exp 4 * max 1 (Cχ * 2) * (2 * Real.exp 1) * 4 ≤ C_big :=
        le_max_right _ _
      have hmax : max 1 Cχ ≤ max 1 (Cχ * 2) := max_le_max_left 1 (by linarith)
      have hcoef : 2 * Real.exp 4 * max 1 Cχ * Real.exp 1 * 4 ≤ C_big / 2 := by
        have hstep : 2 * Real.exp 4 * max 1 Cχ * (2 * Real.exp 1) * 4 ≤ C_big := by
          calc 2 * Real.exp 4 * max 1 Cχ * (2 * Real.exp 1) * 4
              ≤ 2 * Real.exp 4 * max 1 (Cχ * 2) * (2 * Real.exp 1) * 4 := by gcongr
            _ ≤ C_big := hCbig
        linarith
      calc 2 * Real.exp 4 * max 1 Cχ * ((1 + |t|) ^ (1 / 2 : ℝ) * Real.exp 1) *
            (4 * Real.log (2 + |t|))
          = (2 * Real.exp 4 * max 1 Cχ * Real.exp 1 * 4) *
              (1 + |t|) ^ (1 / 2 : ℝ) * Real.log (2 + |t|) := by ring
        _ ≤ (C_big / 2) * (1 + |t|) ^ (1 / 2 : ℝ) * Real.log (2 + |t|) := by gcongr
    linarith

/- ### Section 3: Rectangle contour integral helpers -/

/-- Counterclockwise contour integral of `f` around the boundary of `[a, b] × [c, d]`. -/
private noncomputable def rectInt (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * I)) -
    (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * I)) +
    I * (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * I)) -
    I * (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * I))

/-- Unfolding lemma for `rectInt`. -/
private lemma rectInt_def (f : ℂ → ℂ) (a b c d : ℝ) :
    rectInt f a b c d =
      (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * I)) -
        (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * I)) +
        I * (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * I)) := rfl

/-- Cauchy's theorem on a closed rectangle `[a, b] × [c, d]`. -/
private lemma rectInt_eq_zero_of_diff {f : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : DifferentiableOn ℂ f (Set.Icc a b ×ℂ Set.Icc c d)) :
    rectInt f a b c d = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((a : ℂ) + (c : ℂ) * I) ((b : ℂ) + (d : ℂ) * I)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add, Set.uIcc_of_le hab, Set.uIcc_of_le hcd, smul_eq_mul] at h
  exact h hf

/-- Congruence lemma for `rectInt` along the four boundary edges. -/
private lemma rectInt_congr {f g : ℂ → ℂ} {a b c d : ℝ}
    (hbot : ∀ x ∈ Set.uIcc a b, f ((x : ℂ) + (c : ℂ) * I) = g ((x : ℂ) + (c : ℂ) * I))
    (htop : ∀ x ∈ Set.uIcc a b, f ((x : ℂ) + (d : ℂ) * I) = g ((x : ℂ) + (d : ℂ) * I))
    (hright : ∀ y ∈ Set.uIcc c d, f ((b : ℂ) + (y : ℂ) * I) = g ((b : ℂ) + (y : ℂ) * I))
    (hleft : ∀ y ∈ Set.uIcc c d,
      f ((a : ℂ) + (y : ℂ) * I) = g ((a : ℂ) + (y : ℂ) * I)) :
    rectInt f a b c d = rectInt g a b c d := by
  dsimp only [rectInt]
  rw [intervalIntegral.integral_congr hbot, intervalIntegral.integral_congr htop,
    intervalIntegral.integral_congr hright, intervalIntegral.integral_congr hleft]

/-- Scalar linearity of `rectInt`. -/
private lemma rectInt_const_mul (c₀ : ℂ) (f : ℂ → ℂ) (a b c d : ℝ) :
    rectInt (fun z ↦ c₀ * f z) a b c d = c₀ * rectInt f a b c d := by
  dsimp only [rectInt]
  simp only [intervalIntegral.integral_const_mul]
  ring

/-- Additivity of `rectInt` for functions integrable on all four edges. -/
private lemma rectInt_add {f g : ℂ → ℂ} {a b c d : ℝ}
    (hf₁ : IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (c : ℂ) * I)) volume a b)
    (hf₂ : IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (d : ℂ) * I)) volume a b)
    (hf₃ : IntervalIntegrable (fun y : ℝ ↦ f ((b : ℂ) + (y : ℂ) * I)) volume c d)
    (hf₄ : IntervalIntegrable (fun y : ℝ ↦ f ((a : ℂ) + (y : ℂ) * I)) volume c d)
    (hg₁ : IntervalIntegrable (fun x : ℝ ↦ g ((x : ℂ) + (c : ℂ) * I)) volume a b)
    (hg₂ : IntervalIntegrable (fun x : ℝ ↦ g ((x : ℂ) + (d : ℂ) * I)) volume a b)
    (hg₃ : IntervalIntegrable (fun y : ℝ ↦ g ((b : ℂ) + (y : ℂ) * I)) volume c d)
    (hg₄ : IntervalIntegrable (fun y : ℝ ↦ g ((a : ℂ) + (y : ℂ) * I)) volume c d) :
    rectInt (fun z ↦ f z + g z) a b c d = rectInt f a b c d + rectInt g a b c d := by
  dsimp only [rectInt]
  rw [intervalIntegral.integral_add hf₁ hg₁, intervalIntegral.integral_add hf₂ hg₂,
    intervalIntegral.integral_add hf₃ hg₃, intervalIntegral.integral_add hf₄ hg₄]
  ring

/-- Contour integral of `(z - p)⁻¹` around a rectangle strictly enclosing `p` equals `2πi`. -/
private lemma rectInt_inv_sub {p : ℂ} {a b c d : ℝ}
    (ha : a < p.re) (hb : p.re < b) (hc : c < p.im) (hd : p.im < d) :
    rectInt (fun z ↦ (z - p)⁻¹) a b c d = 2 * (π : ℂ) * I := by
  set a' : ℝ := a - p.re
  set b' : ℝ := b - p.re
  set c' : ℝ := c - p.im
  set d' : ℝ := d - p.im
  have ha' : a' < 0 := sub_neg.mpr ha
  have hb' : 0 < b' := sub_pos.mpr hb
  have hc' : c' < 0 := sub_neg.mpr hc
  have hd' : 0 < d' := sub_pos.mpr hd
  have hshift_x : ∀ y : ℝ, ∫ x : ℝ in a..b, ((x : ℂ) + (y : ℂ) * I - p)⁻¹ =
      ∫ x : ℝ in a'..b', ((x : ℂ) + ((y - p.im : ℝ) : ℂ) * I)⁻¹ := by
    intro y
    rw [← intervalIntegral.integral_comp_sub_right
      (fun x : ℝ ↦ ((x : ℂ) + ((y - p.im : ℝ) : ℂ) * I)⁻¹) p.re]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    congr 1; apply Complex.ext <;> simp
  have hshift_y : ∀ x : ℝ, ∫ y : ℝ in c..d, ((x : ℂ) + (y : ℂ) * I - p)⁻¹ =
      ∫ y : ℝ in c'..d', (((x - p.re : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ := by
    intro x
    rw [← intervalIntegral.integral_comp_sub_right
      (fun y : ℝ ↦ (((x - p.re : ℝ) : ℂ) + (y : ℂ) * I)⁻¹) p.im]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    congr 1; apply Complex.ext <;> simp
  have hhoriz : ∀ {y : ℝ}, y ≠ 0 →
      ∫ x : ℝ in a'..b', ((x : ℂ) + (y : ℂ) * I)⁻¹ =
        ((1 / 2 * Real.log (b' ^ 2 + y ^ 2) - 1 / 2 * Real.log (a' ^ 2 + y ^ 2) : ℝ) : ℂ) +
        ((-Real.arctan (b' / y) + Real.arctan (a' / y) : ℝ) : ℂ) * I := by
    intro y hy
    have hpos : ∀ x : ℝ, 0 < x ^ 2 + y ^ 2 := fun x ↦ by positivity
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun x h ↦
      hy (by simpa using congrArg Complex.im h)
    set F : ℝ → ℂ := fun x ↦
      ((1 / 2 * Real.log (x ^ 2 + y ^ 2) : ℝ) : ℂ) + ((-Real.arctan (x / y) : ℝ) : ℂ) * I
    have hderiv : ∀ x : ℝ, HasDerivAt F (((x : ℂ) + (y : ℂ) * I)⁻¹) x := fun x ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 / 2 * Real.log (t ^ 2 + y ^ 2))
          (x / (x ^ 2 + y ^ 2)) x := by
        have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + y ^ 2) (2 * x) x := by
          simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
        have hlog := (hsq.log (hpos x).ne').const_mul (1 / 2 : ℝ)
        refine hlog.congr_deriv ?_; ring
      have hd2 : HasDerivAt (fun t : ℝ ↦ -Real.arctan (t / y)) (-y / (x ^ 2 + y ^ 2)) x := by
        have hdiv : HasDerivAt (fun t : ℝ ↦ t / y) (1 / y) x := by
          simpa using (hasDerivAt_id x).div_const y
        have harc1 : HasDerivAt (fun t : ℝ ↦ Real.arctan (t / y))
            (1 / (1 + (x / y) ^ 2) * (1 / y)) x :=
          HasDerivAt.comp (h₂ := Real.arctan) x (Real.hasDerivAt_arctan (x / y)) hdiv
        have harc : HasDerivAt (fun t : ℝ ↦ -Real.arctan (t / y))
            (-(1 / (1 + (x / y) ^ 2) * (1 / y))) x := harc1.neg
        refine harc.congr_deriv ?_
        have hden : x ^ 2 + y ^ 2 ≠ 0 := (hpos x).ne'
        field_simp [hy, hden]; ring
      have hdC : HasDerivAt F
          (((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) + ((-y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * I) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ ((1 / 2 * Real.log (t ^ 2 + y ^ 2) : ℝ) : ℂ))
            ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) x :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd1
        have h2 : HasDerivAt (fun t : ℝ ↦ ((-Real.arctan (t / y) : ℝ) : ℂ) * I)
            (((-y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * I) x :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd2).mul_const I
        exact h1.add h2
      refine hdC.congr_deriv ?_
      refine eq_inv_of_mul_eq_one_left ?_
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.one_re, Complex.one_im, mul_one, mul_zero, sub_zero, add_zero, zero_add]
      · field_simp [(hpos x).ne']; ring
      · field_simp [(hpos x).ne']; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a') (b := b')
      (fun x _ ↦ hderiv x)
      (Continuous.intervalIntegrable (Continuous.inv₀ (by fun_prop) hne) a' b')
    rw [hftc]; dsimp only [F]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    ring
  have hvert : ∀ {x : ℝ}, x ≠ 0 →
      I * (∫ y : ℝ in c'..d', ((x : ℂ) + (y : ℂ) * I)⁻¹) =
        ((1 / 2 * Real.log (x ^ 2 + d' ^ 2) - 1 / 2 * Real.log (x ^ 2 + c' ^ 2) : ℝ) : ℂ) +
        ((Real.arctan (d' / x) - Real.arctan (c' / x) : ℝ) : ℂ) * I := by
    intro x hx
    have hpos : ∀ y : ℝ, 0 < x ^ 2 + y ^ 2 := fun y ↦ by positivity
    have hne : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun y h ↦
      hx (by simpa using congrArg Complex.re h)
    set F : ℝ → ℂ := fun y ↦
      ((1 / 2 * Real.log (x ^ 2 + y ^ 2) : ℝ) : ℂ) + ((Real.arctan (y / x) : ℝ) : ℂ) * I
    have hderiv : ∀ y : ℝ, HasDerivAt F (I * ((x : ℂ) + (y : ℂ) * I)⁻¹) y := fun y ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 / 2 * Real.log (x ^ 2 + t ^ 2))
          (y / (x ^ 2 + y ^ 2)) y := by
        have hsq : HasDerivAt (fun t : ℝ ↦ x ^ 2 + t ^ 2) (2 * y) y := by
          simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
        have hlog := (hsq.log (hpos y).ne').const_mul (1 / 2 : ℝ)
        refine hlog.congr_deriv ?_; ring
      have hd2 : HasDerivAt (fun t : ℝ ↦ Real.arctan (t / x)) (x / (x ^ 2 + y ^ 2)) y := by
        have hdiv : HasDerivAt (fun t : ℝ ↦ t / x) (1 / x) y := by
          simpa using (hasDerivAt_id y).div_const x
        have harc : HasDerivAt (fun t : ℝ ↦ Real.arctan (t / x))
            (1 / (1 + (y / x) ^ 2) * (1 / x)) y :=
          HasDerivAt.comp (h₂ := Real.arctan) y (Real.hasDerivAt_arctan (y / x)) hdiv
        refine harc.congr_deriv ?_
        have hden : x ^ 2 + y ^ 2 ≠ 0 := (hpos y).ne'
        field_simp [hx, hden]
      have hdC : HasDerivAt F
          (((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) + ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * I) y := by
        have h1 : HasDerivAt (fun t : ℝ ↦ ((1 / 2 * Real.log (x ^ 2 + t ^ 2) : ℝ) : ℂ))
            ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) y :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd1
        have h2 : HasDerivAt (fun t : ℝ ↦ ((Real.arctan (t / x) : ℝ) : ℂ) * I)
            (((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * I) y :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd2).mul_const I
        exact h1.add h2
      refine hdC.congr_deriv ?_
      rw [← div_eq_mul_inv, eq_div_iff (hne y)]
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_one, mul_zero, sub_zero, add_zero, zero_add]
      · field_simp [(hpos y).ne']; ring
      · field_simp [(hpos y).ne']; ring
    rw [← intervalIntegral.integral_const_mul]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := c') (b := d')
      (fun y _ ↦ hderiv y)
      (Continuous.intervalIntegrable
        (continuous_const.mul (Continuous.inv₀ (by fun_prop) hne)) c' d')
    rw [hftc]; dsimp only [F]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  dsimp only [rectInt]
  rw [hshift_x c, hshift_x d, hshift_y b, hshift_y a]
  change (∫ x : ℝ in a'..b', ((x : ℂ) + (c' : ℂ) * I)⁻¹) -
      (∫ x : ℝ in a'..b', ((x : ℂ) + (d' : ℂ) * I)⁻¹) +
      I * (∫ y : ℝ in c'..d', ((b' : ℂ) + (y : ℂ) * I)⁻¹) -
      I * (∫ y : ℝ in c'..d', ((a' : ℂ) + (y : ℂ) * I)⁻¹) = 2 * (π : ℂ) * I
  rw [hhoriz hc'.ne, hhoriz hd'.ne', hvert hb'.ne', hvert ha'.ne]
  have h1 : Real.arctan (d' / b') = π / 2 - Real.arctan (b' / d') := by
    simpa [inv_div] using Real.arctan_inv_of_pos (div_pos hb' hd')
  have h2 : Real.arctan (c' / a') = π / 2 - Real.arctan (a' / c') := by
    simpa [inv_div] using Real.arctan_inv_of_pos (div_pos_of_neg_of_neg ha' hc')
  have h3 : Real.arctan (d' / a') = -(π / 2) - Real.arctan (a' / d') := by
    simpa [inv_div] using Real.arctan_inv_of_neg (div_neg_of_neg_of_pos ha' hd')
  have h4 : Real.arctan (c' / b') = -(π / 2) - Real.arctan (b' / c') := by
    simpa [inv_div] using Real.arctan_inv_of_neg (div_neg_of_pos_of_neg hb' hc')
  rw [show (2 : ℂ) * (π : ℂ) * I = ((2 * π : ℝ) : ℂ) * I by push_cast; ring]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero]
    ring
  · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, zero_add]
    linarith

/-- Additivity of `rectInt` for functions continuous on the boundary edges of `[a, b] × [c, d]`. -/
private lemma rectInt_add_continuous {f g : ℂ → ℂ} {a b c d : ℝ}
    (hf : ContinuousOn f (Set.uIcc a b ×ℂ {c, d} ∪ {a, b} ×ℂ Set.uIcc c d))
    (hg : ContinuousOn g (Set.uIcc a b ×ℂ {c, d} ∪ {a, b} ×ℂ Set.uIcc c d)) :
    rectInt (fun z ↦ f z + g z) a b c d = rectInt f a b c d + rectInt g a b c d := by
  have hi : ∀ {h : ℂ → ℂ},
      ContinuousOn h (Set.uIcc a b ×ℂ {c, d} ∪ {a, b} ×ℂ Set.uIcc c d) →
      (IntervalIntegrable (fun x : ℝ ↦ h ((x : ℂ) + (c : ℂ) * I)) volume a b) ∧
      (IntervalIntegrable (fun x : ℝ ↦ h ((x : ℂ) + (d : ℂ) * I)) volume a b) ∧
      (IntervalIntegrable (fun y : ℝ ↦ h ((b : ℂ) + (y : ℂ) * I)) volume c d) ∧
      (IntervalIntegrable (fun y : ℝ ↦ h ((a : ℂ) + (y : ℂ) * I)) volume c d) := fun hh ↦
    ⟨(hh.comp (by fun_prop) fun x hx ↦
        Or.inl ⟨by simpa using hx, by simp⟩).intervalIntegrable,
      (hh.comp (by fun_prop) fun x hx ↦
        Or.inl ⟨by simpa using hx, by simp⟩).intervalIntegrable,
      (hh.comp (by fun_prop) fun y hy ↦
        Or.inr ⟨by simp, by simpa using hy⟩).intervalIntegrable,
      (hh.comp (by fun_prop) fun y hy ↦
        Or.inr ⟨by simp, by simpa using hy⟩).intervalIntegrable⟩
  obtain ⟨f1, f2, f3, f4⟩ := hi hf
  obtain ⟨g1, g2, g3, g4⟩ := hi hg
  exact rectInt_add f1 f2 f3 f4 g1 g2 g3 g4

/-- Continuity of `(z - p)⁻¹` on the boundary edges of a rectangle avoiding `p`. -/
private lemma continuousOn_rectEdges_inv_sub {p : ℂ} {a b c d : ℝ}
    (ha : p.re ≠ a) (hb : p.re ≠ b) (hc : p.im ≠ c) (hd : p.im ≠ d) :
    ContinuousOn (fun z : ℂ ↦ (z - p)⁻¹)
      (Set.uIcc a b ×ℂ {c, d} ∪ {a, b} ×ℂ Set.uIcc c d) := by
  refine ContinuousOn.inv₀ (by fun_prop) fun z hz h0 ↦ ?_
  have hzp : z = p := sub_eq_zero.mp h0
  subst hzp
  simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with ⟨_, h | h⟩ | ⟨h | h, _⟩
  · exact hc h
  · exact hd h
  · exact ha h
  · exact hb h

private lemma sum_integral_unit_intervals_le (S : Finset ℝ) {A B : ℝ} (hAB : A ≤ B)
    (hsub : ∀ τ ∈ S, A ≤ τ - 1 / 2 ∧ τ + 1 / 2 ≤ B)
    (hsep : (S : Set ℝ).Pairwise (fun t₁ t₂ ↦ 1 ≤ |t₁ - t₂|))
    {w : ℝ → ℝ} (hw_cont : Continuous w) (hw_nn : ∀ t, 0 ≤ w t) :
    ∑ τ ∈ S, ∫ t in (τ - 1 / 2)..(τ + 1 / 2), w t ≤ ∫ t in A..B, w t := by
  set J : ℝ → Set ℝ := fun τ ↦ Set.Ioc (τ - 1 / 2) (τ + 1 / 2)
  have hJ_sub : ∀ τ ∈ S, J τ ⊆ Set.Ioc A B := fun τ hτ t ht ↦
    ⟨(hsub τ hτ).1.trans_lt ht.1, ht.2.trans (hsub τ hτ).2⟩
  have hJ_disj : Pairwise (Function.onFun Disjoint fun x : {τ // τ ∈ S} ↦ J x.1) :=
    fun x y hxy ↦ Set.disjoint_left.mpr fun t htx hty ↦ by
      have hsp : 1 ≤ |x.1 - y.1| := hsep x.2 y.2 (Subtype.coe_ne_coe.mpr hxy)
      rcases le_total x.1 y.1 with hle | hle
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hsp; linarith [htx.2, hty.1]
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hsp; linarith [hty.2, htx.1]
  have hw_AB : IntegrableOn w (Set.Ioc A B) :=
    hw_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have heq : ∑ τ ∈ S, ∫ t in (τ - 1 / 2)..(τ + 1 / 2), w t =
      ∑ x : {τ // τ ∈ S}, ∫ t in J x.1, w t :=
    (Finset.sum_congr rfl fun τ _ ↦ intervalIntegral.integral_of_le (by linarith)).trans
      (Finset.sum_attach S fun τ ↦ ∫ t in J τ, w t).symm
  rw [heq, ← MeasureTheory.integral_iUnion_fintype (fun _ ↦ measurableSet_Ioc) hJ_disj
    (fun x ↦ hw_AB.mono_set (hJ_sub x.1 x.2)), intervalIntegral.integral_of_le hAB]
  exact setIntegral_mono_set hw_AB (Eventually.of_forall hw_nn)
    (Eventually.of_forall fun t ht ↦ by
      rcases Set.mem_iUnion.mp ht with ⟨x, htx⟩; exact hJ_sub x.1 x.2 htx)

private lemma gaussian_mellin_inv (σ : ℝ) {x : ℝ} (hx : 0 < x) :
    (1 / (2 * (Real.sqrt π : ℂ))) *
      ∫ v : ℝ, Complex.exp (((σ : ℂ) + (v : ℂ) * I) ^ 2 / 4) *
        (x : ℂ) ^ (-((σ : ℂ) + (v : ℂ) * I)) =
      Complex.exp (-((Real.log x : ℂ) ^ 2)) := by
  set c : ℝ := 2 * Real.log x - σ
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hfun : (fun v : ℝ ↦ Complex.exp (((σ : ℂ) + (v : ℂ) * I) ^ 2 / 4) *
      (x : ℂ) ^ (-((σ : ℂ) + (v : ℂ) * I))) =
      fun v : ℝ ↦ Complex.exp (-((Real.log x : ℂ) ^ 2)) *
        Complex.exp (-(1 / 4 : ℂ) * ((v : ℂ) + (c : ℂ) * I) ^ 2) := by
    ext v
    rw [Complex.cpow_def_of_ne_zero hx_ne, ← Complex.ofReal_log hx.le, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1; simp only [c, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring_nf; simp only [Complex.I_sq]; ring
  rw [hfun, integral_const_mul,
    GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I (b := (1 / 4 : ℂ))
      (by simp) c]
  have hsqrt : ((π : ℂ) / (1 / 4 : ℂ)) ^ (1 / 2 : ℂ) = 2 * (Real.sqrt π : ℂ) := by
    rw [show (π : ℂ) / (1 / 4 : ℂ) = ((4 * π : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    push_cast; ring
  have h2pi : (2 * (Real.sqrt π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')
  rw [hsqrt]; field_simp [h2pi]

private noncomputable def gaussWeight (N n : ℕ) : ℝ :=
  if n = 0 then 0 else Real.exp (-((Real.log ((n : ℝ) / N)) ^ 2))

private noncomputable def gaussKernel (N : ℕ) (u : ℝ) : ℂ :=
  ∑' n : ℕ, (gaussWeight N n : ℂ) * (n : ℂ) ^ (-(u : ℂ) * I)

private lemma gaussWeight_nonneg (N n : ℕ) : 0 ≤ gaussWeight N n := by
  dsimp only [gaussWeight]; split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

private lemma summable_gaussWeight (N : ℕ) (hN : 1 ≤ N) : Summable (gaussWeight N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set M : ℕ := ⌈Real.exp 2 * (N : ℝ)⌉₊
  have hdom : Summable (fun n : ℕ ↦ (N : ℝ) ^ 2 / (n : ℝ) ^ 2) :=
    ((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left ((N : ℝ) ^ 2)).congr fun n ↦ by
      rw [div_eq_mul_inv]
  refine Summable.of_norm_bounded_eventually_nat
    (g := fun n : ℕ ↦ (N : ℝ) ^ 2 / (n : ℝ) ^ 2) hdom ?_
  filter_upwards [Filter.eventually_ge_atTop (max M 1)] with n hn
  have hn1 : 1 ≤ n := (le_max_right M 1).trans hn
  have hnM : Real.exp 2 * (N : ℝ) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left M 1).trans hn))
  have hlog : 2 ≤ Real.log ((n : ℝ) / N) := by
    rw [Real.le_log_iff_exp_le (div_pos (Nat.cast_pos.mpr hn1) hNpos), le_div_iff₀ hNpos]
    exact hnM
  have hsq : 2 * Real.log ((n : ℝ) / N) ≤ (Real.log ((n : ℝ) / N)) ^ 2 := by nlinarith
  have hn0 : n ≠ 0 := by omega
  rw [Real.norm_of_nonneg (gaussWeight_nonneg N n), gaussWeight]
  simp only [hn0, ↓reduceIte]
  calc Real.exp (-((Real.log ((n : ℝ) / N)) ^ 2))
      ≤ Real.exp (-(2 * Real.log ((n : ℝ) / N))) := Real.exp_le_exp.mpr (by linarith)
    _ = ((n : ℝ) / N) ^ (-2 : ℝ) := by
        rw [Real.rpow_def_of_pos (div_pos (Nat.cast_pos.mpr hn1) hNpos)]; congr 1; ring
    _ = (N : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
        rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
          mul_inv, inv_div]; ring

private lemma norm_nat_cpow_eq_rpow_re {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    ‖(n : ℂ) ^ z‖ = (n : ℝ) ^ z.re := by
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn)]

private lemma gaussKernel_eq_vertical_integral {N : ℕ} (hN : 1 ≤ N) (u : ℝ) :
    gaussKernel N u = (1 / (2 * (Real.sqrt π : ℂ))) *
      ∫ v : ℝ, Complex.exp (((2 : ℂ) + (v : ℂ) * I) ^ 2 / 4) *
        (N : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
        riemannZeta ((2 : ℂ) + ((u + v : ℝ) : ℂ) * I) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set F : ℕ → ℝ → ℂ := fun n v ↦
    if n = 0 then 0 else Complex.exp (((2 : ℂ) + (v : ℂ) * I) ^ 2 / 4) *
      (N : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
      (n : ℂ) ^ (-((2 : ℂ) + ((u + v : ℝ) : ℂ) * I))
  have hnormF : ∀ n : ℕ, ∀ v : ℝ, ‖F n v‖ =
      if n = 0 then 0 else (N : ℝ) ^ 2 / (n : ℝ) ^ 2 * Real.exp (1 - v ^ 2 / 4) :=
    fun n v ↦ by
      dsimp only [F]; split_ifs with hn
      · simp
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        have hre : (((2 : ℂ) + (v : ℂ) * I) ^ 2 / 4).re = 1 - v ^ 2 / 4 := by
          simp [sq, Complex.mul_re]; ring
        rw [norm_mul, norm_mul, Complex.norm_exp, hre,
          norm_nat_cpow_eq_rpow_re hN, norm_nat_cpow_eq_rpow_re hn1,
          show ((2 : ℂ) + (v : ℂ) * I).re = 2 by simp,
          show (-((2 : ℂ) + ((u + v : ℝ) : ℂ) * I)).re = -2 by simp,
          Real.rpow_two, Real.rpow_neg hn_pos.le, Real.rpow_two]
        ring
  have hexp_int : Integrable (fun v : ℝ ↦ Real.exp (1 - v ^ 2 / 4)) := by
    have h := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (Real.exp 1)
    refine h.congr (Eventually.of_forall fun v ↦ ?_)
    dsimp only; rw [← Real.exp_add]; congr 1; ring
  have hF_int : ∀ n : ℕ, Integrable (F n) := fun n ↦ by
    by_cases hn : n = 0
    · simp [F, hn]
    · refine (hexp_int.const_mul ((N : ℝ) ^ 2 / (n : ℝ) ^ 2)).mono' ?_
        (Eventually.of_forall fun v ↦ ?_)
      · have hFeq : F n = fun v : ℝ ↦ Complex.exp (((2 : ℂ) + (v : ℂ) * I) ^ 2 / 4) *
            (N : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
            (n : ℂ) ^ (-((2 : ℂ) + ((u + v : ℝ) : ℂ) * I)) :=
          funext fun v ↦ by simp only [F, hn, ↓reduceIte]
        rw [hFeq]
        refine Continuous.aestronglyMeasurable ?_
        have hnc : Continuous
            (fun v : ℝ ↦ (n : ℂ) ^ (-((2 : ℂ) + ((u + v : ℝ) : ℂ) * I))) :=
          Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr hn))
        have hNc : Continuous (fun v : ℝ ↦ (N : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I)) :=
          Continuous.const_cpow (by fun_prop) (Or.inl hNne)
        exact ((Complex.continuous_exp.comp (by fun_prop)).mul hNc).mul hnc
      · rw [hnormF n v]; simp only [hn, ↓reduceIte, le_rfl]
  have hF_sum : Summable (fun n : ℕ ↦ ∫ v : ℝ, ‖F n v‖) := by
    have h1 : (fun n : ℕ ↦ ∫ v : ℝ, ‖F n v‖) =
        fun n : ℕ ↦ ((N : ℝ) ^ 2 * ∫ v : ℝ, Real.exp (1 - v ^ 2 / 4)) *
          ((n : ℝ) ^ 2)⁻¹ := by
      ext n; simp_rw [hnormF n]; split_ifs with hn
      · simp [hn]
      · rw [integral_const_mul]; ring
    rw [h1]
    exact (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left _
  have htsum := (hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq
  have hpoint : ∀ v : ℝ, (∑' n : ℕ, F n v) =
      Complex.exp (((2 : ℂ) + (v : ℂ) * I) ^ 2 / 4) * (N : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
        riemannZeta ((2 : ℂ) + ((u + v : ℝ) : ℂ) * I) := fun v ↦ by
    set s : ℂ := (2 : ℂ) + ((u + v : ℝ) : ℂ) * I
    have hs1 : 1 < s.re := by simp [s]
    rw [zeta_eq_tsum_one_div_nat_cpow hs1, ← tsum_mul_left]
    congr 1; ext n; dsimp only [F]; split_ifs with hn
    · have hs0 : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs1; linarith
      simp [hn, Complex.zero_cpow hs0]
    · rw [one_div, Complex.cpow_neg]
  have hterm : ∀ n : ℕ, (1 / (2 * (Real.sqrt π : ℂ))) * ∫ v : ℝ, F n v =
      (gaussWeight N n : ℂ) * (n : ℂ) ^ (-(u : ℂ) * I) := fun n ↦ by
    by_cases hn : n = 0
    · simp [F, gaussWeight, hn]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hfactor : F n = fun v : ℝ ↦ (n : ℂ) ^ (-(u : ℂ) * I) *
          (Complex.exp (((2 : ℂ) + (v : ℂ) * I) ^ 2 / 4) *
            (((n : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * I))) := by
        ext v; dsimp only [F]; simp only [hn, ↓reduceIte]
        have hdiv : (((n : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * I)) =
            (n : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * I)) *
              (N : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) := by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hn_pos hNpos).ne'),
            Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hNne,
            ← Complex.ofReal_log (div_pos hn_pos hNpos).le, Real.log_div hn_pos.ne' hNpos.ne',
            Complex.ofReal_sub, ← Complex.ofReal_natCast n, ← Complex.ofReal_natCast N,
            ← Complex.ofReal_log hn_pos.le, ← Complex.ofReal_log hNpos.le, ← Complex.exp_add]
          congr 1; ring
        have hpow : (n : ℂ) ^ (-((2 : ℂ) + ((u + v : ℝ) : ℂ) * I)) =
            (n : ℂ) ^ (-(u : ℂ) * I) * (n : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * I)) := by
          rw [← Complex.cpow_add _ _ hn_ne]; congr 1; push_cast; ring
        rw [hdiv, hpow]; ring
      have hgm := gaussian_mellin_inv 2 (div_pos hn_pos hNpos)
      rw [Complex.ofReal_ofNat] at hgm
      rw [hfactor, integral_const_mul, mul_left_comm, hgm]
      dsimp only [gaussWeight]; simp only [hn, ↓reduceIte]; rw [mul_comm]; congr 1
      rw [Complex.ofReal_exp]; push_cast; rfl
  dsimp only [gaussKernel]
  simp_rw [← hterm, tsum_mul_left, htsum, hpoint]

private lemma integrable_rpow_mul_exp_neg_quarter_sq (B : ℝ) :
    Integrable (fun y : ℝ ↦ (1 + |y|) ^ B * Real.exp (-(y ^ 2 / 4))) := by
  set k : ℕ := ⌈B⌉₊
  have hdom : ∀ y : ℝ, (1 + |y|) ^ B * Real.exp (-(y ^ 2 / 4)) ≤
      (k.factorial : ℝ) * Real.exp 3 * Real.exp (-(1 / 8) * y ^ 2) := fun y ↦ by
    have h1 : (1 + |y|) ^ B ≤ (1 + |y|) ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y]) (Nat.le_ceil B)
    have h2 : (1 + |y|) ^ k ≤ (k.factorial : ℝ) * Real.exp (1 + |y|) :=
      ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
        (Real.pow_div_factorial_le_exp (1 + |y|) (by positivity) k)).trans_eq (mul_comm _ _)
    have hq : 1 + |y| + -(y ^ 2 / 4) ≤ 3 + -(1 / 8) * y ^ 2 := by
      have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
      nlinarith [sq_nonneg (|y| - 4)]
    calc (1 + |y|) ^ B * Real.exp (-(y ^ 2 / 4))
        ≤ (k.factorial : ℝ) * Real.exp (1 + |y|) * Real.exp (-(y ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
      _ = (k.factorial : ℝ) * Real.exp (1 + |y| + -(y ^ 2 / 4)) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ (k.factorial : ℝ) * Real.exp (3 + -(1 / 8) * y ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) (by positivity)
      _ = (k.factorial : ℝ) * Real.exp 3 * Real.exp (-(1 / 8) * y ^ 2) := by
          rw [Real.exp_add, mul_assoc]
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul
    ((k.factorial : ℝ) * Real.exp 3)).mono' ?_ (Eventually.of_forall fun y ↦ ?_)
  · refine Continuous.aestronglyMeasurable (Continuous.mul ?_ (by fun_prop))
    exact Continuous.rpow_const (by fun_prop) fun y ↦ Or.inl (by linarith [abs_nonneg y])
  · rw [Real.norm_of_nonneg (by positivity)]; exact hdom y

private lemma norm_gaussKernel_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ u : ℝ,
      ‖gaussKernel N u‖ ≤
        3 * (N : ℝ) * Real.exp (-(u ^ 2 / 4)) +
        C * (1 + |u|) ^ (1 / 2 : ℝ) * Real.log (2 + |u|) := by
  obtain ⟨C₀, hC₀, hζ_im⟩ := exists_norm_riemannZeta_im_le
  obtain ⟨Cs, Bs, hCs, hBs, hζ_strip⟩ := exists_norm_riemannZeta_le_on_strip 0 2
  have hI_int := integrable_rpow_mul_exp_neg_quarter_sq (3 / 2 : ℝ)
  set I₀ : ℝ := ∫ v : ℝ, (1 + |v|) ^ (3 / 2 : ℝ) * Real.exp (-(v ^ 2 / 4))
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun v ↦ by positivity
  set C : ℝ := (1 / (2 * Real.sqrt π)) * (2 * C₀) * (I₀ + 1)
  refine ⟨C, by positivity, fun N hN u ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set F : ℂ → ℂ := fun z ↦
    Complex.exp (z ^ 2 / 4) * (N : ℂ) ^ z * riemannZeta (z + (u : ℂ) * I)
  set p : ℂ := 1 - (u : ℂ) * I
  set L : ℂ := Complex.exp (p ^ 2 / 4) * (N : ℂ) ^ p
  set E₁ : ℂ → ℂ := fun z ↦ (z - 1) * completedRiemannZeta₀ z - (z - 1) / z + 1
  set h_loc : ℂ → ℂ := fun w ↦
    Complex.exp (w ^ 2 / 4) * (N : ℂ) ^ w *
      (E₁ (w + (u : ℂ) * I) / Complex.Gammaℝ (w + (u : ℂ) * I))
  have hhp : h_loc p = L := by
    have hpu : p + (u : ℂ) * I = 1 := by simp [p]
    dsimp only [h_loc, L]; rw [hpu, Complex.Gammaℝ_one, div_one]; simp [E₁]
  have hE₁_eq : ∀ {z : ℂ}, z ≠ 0 → z ≠ 1 →
      E₁ z = (z - 1) * completedRiemannZeta z := fun {z} hz0 hz1 ↦ by
    dsimp only [E₁]; rw [completedRiemannZeta_eq]
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    field_simp [hz0, h1z]; ring
  have hF_loc : ∀ {w : ℂ}, 0 < w.re → w ≠ p → F w = h_loc w / (w - p) :=
    fun {w} hw hwp ↦ by
    have hwu_pos : 0 < (w + (u : ℂ) * I).re := by simp [hw]
    have hwu0 : w + (u : ℂ) * I ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hwu_pos; linarith
    have hwu1 : w + (u : ℂ) * I ≠ 1 := fun h ↦ hwp (by linear_combination h)
    dsimp only [F, h_loc]
    rw [riemannZeta_def_of_ne_zero hwu0, hE₁_eq hwu0 hwu1,
      show w + (u : ℂ) * I - 1 = w - p by simp [p]; ring]
    field_simp [sub_ne_zero.mpr hwp, Complex.Gammaℝ_ne_zero_of_re_pos hwu_pos]
  have hh_diff : DifferentiableOn ℂ h_loc {w : ℂ | 0 < w.re} := fun w hw ↦ by
    have hw' : 0 < w.re := hw
    have hwu_pos : 0 < (w + (u : ℂ) * I).re := by simp [hw']
    have hwu0 : w + (u : ℂ) * I ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hwu_pos; linarith
    have hE₁_d : DifferentiableAt ℂ E₁ (w + (u : ℂ) * I) :=
      (((differentiableAt_id.sub_const 1).mul differentiable_completedZeta₀.differentiableAt).sub
        ((differentiableAt_id.sub_const 1).div differentiableAt_id hwu0)).add
        (differentiableAt_const 1)
    have hGR_d : DifferentiableAt ℂ Complex.Gammaℝ (w + (u : ℂ) * I) := by
      have hG : DifferentiableAt ℂ Complex.Gamma ((w + (u : ℂ) * I) / 2) :=
        Complex.differentiableAt_Gamma _ fun m hm ↦ by
          have hre := congrArg Complex.re hm
          simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.natCast_re] at hre
          linarith [Nat.cast_nonneg (α := ℝ) m]
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hcp : DifferentiableAt ℂ (fun z : ℂ ↦ (π : ℂ) ^ (-z / 2)) (w + (u : ℂ) * I) :=
        (differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hpi)
      have hGc : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (z / 2)) (w + (u : ℂ) * I) :=
        hG.comp (w + (u : ℂ) * I) (differentiableAt_id.div_const 2)
      exact (hcp.mul hGc).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ Complex.Gammaℝ_def z)
    have hcomp_add : DifferentiableAt ℂ (fun z : ℂ ↦ z + (u : ℂ) * I) w :=
      differentiableAt_id.add_const _
    have h1 := Complex.differentiable_exp.differentiableAt.comp w
      ((differentiableAt_id.pow 2).div_const 4)
    have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ (N : ℂ) ^ z) w :=
      differentiableAt_id.const_cpow (Or.inl hNne)
    have hE₁c : DifferentiableAt ℂ (fun z : ℂ ↦ E₁ (z + (u : ℂ) * I)) w :=
      hE₁_d.comp w hcomp_add
    have hGRc : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gammaℝ (z + (u : ℂ) * I)) w :=
      DifferentiableAt.comp (f := fun z : ℂ ↦ z + (u : ℂ) * I) (g := Complex.Gammaℝ)
        w hGR_d hcomp_add
    exact ((h1.mul h2).mul (hE₁c.div hGRc
      (Complex.Gammaℝ_ne_zero_of_re_pos hwu_pos))).differentiableWithinAt
  set R : ℂ → ℂ := fun w ↦ if w = p then dslope h_loc p p else F w - L * (w - p)⁻¹
  have hR_diff : Differentiable ℂ R := fun w ↦ by
    by_cases hwp : w = p
    · subst hwp
      have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hmem : p ∈ {z : ℂ | 0 < z.re} := by simp [p]
      have hd := ((Complex.differentiableOn_dslope (hopen.mem_nhds hmem)).mpr
        hh_diff).differentiableAt (hopen.mem_nhds hmem)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hmem] with z hz
      by_cases hzp : z = p
      · subst hzp; simp [R]
      · dsimp only [R]; simp only [hzp, ↓reduceIte]
        rw [hF_loc hz hzp, dslope_of_ne _ hzp, slope_def_field, hhp]
        field_simp [sub_ne_zero.mpr hzp]
    · have hopen : IsOpen ({p}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
      have hwu1 : w + (u : ℂ) * I ≠ 1 := fun h ↦ hwp (by linear_combination h)
      have hFd : DifferentiableAt ℂ F w := by
        have h1 := Complex.differentiable_exp.differentiableAt.comp w
          ((differentiableAt_id.pow 2).div_const 4)
        have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ (N : ℂ) ^ z) w :=
          differentiableAt_id.const_cpow (Or.inl hNne)
        have h3 := (differentiableAt_riemannZeta hwu1).comp w (differentiableAt_id.add_const _)
        exact (h1.mul h2).mul h3
      have hPd : DifferentiableAt ℂ (fun z : ℂ ↦ L * (z - p)⁻¹) w :=
        (differentiableAt_const L).mul ((differentiableAt_id.sub_const p).inv (sub_ne_zero.mpr hwp))
      refine (hFd.sub hPd).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hwp] with z hz
      have hzp : z ≠ p := hz
      dsimp only [R]; simp only [hzp, ↓reduceIte]; rfl
  have hrect_U : ∀ U : ℝ, |u| + 1 ≤ U →
      rectInt F 0 2 (-U) U = 2 * (π : ℂ) * I * L := fun U hU ↦ by
    have hpu1 : -U < p.im := by simp [p]; linarith [le_abs_self u]
    have hpu2 : p.im < U := by simp [p]; linarith [neg_abs_le u]
    have hp_re1 : (0 : ℝ) < p.re := by simp [p]
    have hp_re2 : p.re < 2 := by simp [p]
    set E := Set.uIcc (0 : ℝ) 2 ×ℂ {-U, U} ∪ {0, 2} ×ℂ Set.uIcc (-U) U
    have hoff : ∀ z ∈ E, z ≠ p := fun z hz hzp ↦ by
      subst hzp
      simp only [E, Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with ⟨_, h | h⟩ | ⟨h | h, _⟩ <;> linarith
    have hcongr : rectInt F 0 2 (-U) U = rectInt (fun z ↦ R z + L * (z - p)⁻¹) 0 2 (-U) U := by
      refine rectInt_congr (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
      · have hne : (x : ℂ) + ((-U : ℝ) : ℂ) * I ≠ p :=
          hoff _ (Or.inl (Complex.mem_reProdIm.mpr ⟨by simpa using hx, by simp⟩))
        dsimp only [R]; simp only [hne, ↓reduceIte]; ring
      · have hne : (x : ℂ) + (U : ℂ) * I ≠ p :=
          hoff _ (Or.inl (Complex.mem_reProdIm.mpr ⟨by simpa using hx, by simp⟩))
        dsimp only [R]; simp only [hne, ↓reduceIte]; ring
      · have hne : ((2 : ℝ) : ℂ) + (y : ℂ) * I ≠ p :=
          hoff _ (Or.inr (Complex.mem_reProdIm.mpr ⟨by simp, by simpa using hy⟩))
        dsimp only [R]; simp only [hne, ↓reduceIte]; ring
      · have hne : ((0 : ℝ) : ℂ) + (y : ℂ) * I ≠ p :=
          hoff _ (Or.inr (Complex.mem_reProdIm.mpr ⟨by simp, by simpa using hy⟩))
        dsimp only [R]; simp only [hne, ↓reduceIte]; ring
    have hc_inv := continuousOn_rectEdges_inv_sub (p := p) (a := 0) (b := 2) (c := -U) (d := U)
      hp_re1.ne' hp_re2.ne hpu1.ne' hpu2.ne
    have hadd : rectInt (fun z ↦ R z + L * (z - p)⁻¹) 0 2 (-U) U =
        rectInt R 0 2 (-U) U + rectInt (fun z ↦ L * (z - p)⁻¹) 0 2 (-U) U :=
      rectInt_add_continuous hR_diff.continuous.continuousOn (continuousOn_const.mul hc_inv)
    rw [hcongr, hadd, rectInt_eq_zero_of_diff (by norm_num) (by linarith [abs_nonneg u])
      hR_diff.differentiableOn, zero_add, rectInt_const_mul,
      rectInt_inv_sub hp_re1 hp_re2 hpu1 hpu2]
    ring
  have hF_strip : ∀ x y : ℝ, 0 ≤ x → x ≤ 2 → |u| + 1 ≤ |y| →
      ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤
        Real.exp 1 * (N : ℝ) ^ 2 * Cs * (1 + |u|) ^ Bs *
          ((1 + |y|) ^ Bs * Real.exp (-(y ^ 2 / 4))) := fun x y hx_lo hx_hi hy ↦ by
    set w : ℂ := (x : ℂ) + (y : ℂ) * I
    have him : (w + (u : ℂ) * I).im = y + u := by simp [w]
    have him1 : 1 ≤ |(w + (u : ℂ) * I).im| := by
      rw [him]
      have := abs_add_le (y + u) (-u); rw [show y + u + -u = y by ring, abs_neg] at this; linarith
    have hζ_bd := hζ_strip (w + (u : ℂ) * I) (by simp [w, hx_lo]) (by simp [w, hx_hi]) him1
    have h1y : 1 + |(w + (u : ℂ) * I).im| ≤ (1 + |u|) * (1 + |y|) := by
      rw [him]; have := abs_add_le y u; nlinarith [abs_nonneg u, abs_nonneg y]
    have hexp : ‖Complex.exp (w ^ 2 / 4)‖ ≤ Real.exp 1 * Real.exp (-(y ^ 2 / 4)) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hre : (w ^ 2 / 4).re = (x ^ 2 - y ^ 2) / 4 := by
        simp [w, sq, Complex.mul_re]
      rw [hre]; nlinarith [sq_le_sq' (by linarith : -2 ≤ x) hx_hi]
    have hNw : ‖(N : ℂ) ^ w‖ ≤ (N : ℝ) ^ 2 := by
      rw [norm_nat_cpow_eq_rpow_re hN, show w.re = x by simp [w], ← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN) hx_hi
    dsimp only [F]; rw [norm_mul, norm_mul]
    calc ‖Complex.exp (w ^ 2 / 4)‖ * ‖(N : ℂ) ^ w‖ * ‖riemannZeta (w + (u : ℂ) * I)‖
        ≤ (Real.exp 1 * Real.exp (-(y ^ 2 / 4))) * (N : ℝ) ^ 2 *
            (Cs * ((1 + |u|) * (1 + |y|)) ^ Bs) :=
          mul_le_mul (mul_le_mul hexp hNw (norm_nonneg _) (by positivity))
            (hζ_bd.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) h1y hBs) hCs.le))
            (norm_nonneg _) (by positivity)
      _ = Real.exp 1 * (N : ℝ) ^ 2 * Cs * (1 + |u|) ^ Bs *
            ((1 + |y|) ^ Bs * Real.exp (-(y ^ 2 / 4))) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]; ring
  have hF_vert : ∀ x : ℝ, 0 ≤ x → x ≤ 2 → x ≠ 1 →
      Integrable (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) := fun x hx_lo hx_hi hx1 ↦ by
    have hcont : Continuous (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y ↦ by
        have hne1 : (x : ℂ) + (y : ℂ) * I + (u : ℂ) * I ≠ 1 := fun h ↦
          hx1 (by simpa using congrArg Complex.re h)
        have hc : ContinuousAt (fun v : ℝ ↦ (x : ℂ) + (v : ℂ) * I) y := by fun_prop
        have h1 : ContinuousAt
            (fun v : ℝ ↦ Complex.exp (((x : ℂ) + (v : ℂ) * I) ^ 2 / 4)) y := by
          fun_prop
        have h2 : ContinuousAt (fun v : ℝ ↦ (N : ℂ) ^ ((x : ℂ) + (v : ℂ) * I)) y :=
          (Continuous.const_cpow (by fun_prop) (Or.inl hNne)).continuousAt
        have h3 : ContinuousAt
            (fun v : ℝ ↦ riemannZeta (((x : ℂ) + (v : ℂ) * I) + (u : ℂ) * I)) y :=
          ContinuousAt.comp (g := riemannZeta)
            (f := fun v : ℝ ↦ ((x : ℂ) + (v : ℂ) * I) + (u : ℂ) * I)
            (differentiableAt_riemannZeta hne1).continuousAt (hc.add continuousAt_const)
        exact (h1.mul h2).mul h3
    set R₀ : ℝ := |u| + 1
    obtain ⟨Mc, hMc⟩ :=
      (isCompact_Icc (a := -R₀) (b := R₀)).exists_bound_of_continuousOn hcont.continuousOn
    set Cdom : ℝ :=
      max (Real.exp 1 * (N : ℝ) ^ 2 * Cs * (1 + |u|) ^ Bs) (Mc * Real.exp (R₀ ^ 2 / 4))
    refine ((integrable_rpow_mul_exp_neg_quarter_sq Bs).const_mul Cdom).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : R₀ ≤ |y|
    · exact (hF_strip x y hx_lo hx_hi hy).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · push Not at hy
      have hym : y ∈ Set.Icc (-R₀) R₀ := abs_le.mp hy.le
      have hbd := hMc y hym
      have h1p : (1 : ℝ) ≤ (1 + |y|) ^ Bs := Real.one_le_rpow (by linarith [abs_nonneg y]) hBs
      have hexpR : Real.exp (-(R₀ ^ 2 / 4)) ≤ Real.exp (-(y ^ 2 / 4)) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_le_sq' (by linarith [hym.1]) hym.2])
      have hMc_nn : 0 ≤ Mc := (norm_nonneg _).trans hbd
      calc ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ Mc := hbd
        _ = Mc * Real.exp (R₀ ^ 2 / 4) * (1 * Real.exp (-(R₀ ^ 2 / 4))) := by
            rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ Cdom * ((1 + |y|) ^ Bs * Real.exp (-(y ^ 2 / 4))) :=
            mul_le_mul (le_max_right _ _)
              (mul_le_mul h1p hexpR (Real.exp_pos _).le (by positivity))
              (by positivity) (by positivity)
  have hint_pos := hF_vert 2 (by norm_num) le_rfl (by norm_num)
  have hint_zero := hF_vert 0 le_rfl (by norm_num) (by norm_num)
  have hhoriz_zero : ∀ σ : ℝ, |σ| = 1 →
      Tendsto (fun U : ℝ ↦
          ∫ x : ℝ in (0 : ℝ)..2, F ((x : ℂ) + ((σ * U : ℝ) : ℂ) * I))
        atTop (𝓝 0) := fun σ hσ ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set Ch : ℝ := 2 * (Real.exp 1 * (N : ℝ) ^ 2 * Cs * (1 + |u|) ^ Bs)
    set k : ℕ := ⌈Bs⌉₊
    have htail : Tendsto
        (fun U : ℝ ↦ Ch * ((k.factorial : ℝ) * Real.exp 3 * Real.exp (-(U ^ 2 / 8))))
        atTop (𝓝 0) := by
      have hlim : Tendsto (fun U : ℝ ↦ Real.exp (-(U ^ 2 / 8))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          ((tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)))
      simpa using (hlim.const_mul ((k.factorial : ℝ) * Real.exp 3)).const_mul Ch
    refine squeeze_zero_norm' ?_ htail
    filter_upwards [eventually_ge_atTop (|u| + 1)] with U hU
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hσU : |σ * U| = U := by
      rw [abs_mul, hσ, one_mul, abs_of_nonneg (by linarith [abs_nonneg u])]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2)
      (C := Real.exp 1 * (N : ℝ) ^ 2 * Cs * (1 + |u|) ^ Bs *
        ((1 + U) ^ Bs * Real.exp (-(U ^ 2 / 4)))) fun x hx ↦ by
        rw [Set.uIoc_of_le (by norm_num)] at hx
        have h := hF_strip x (σ * U) hx.1.le hx.2 (by rw [hσU]; exact hU)
        have hsq : (σ * U) ^ 2 = U ^ 2 := by rw [← sq_abs (σ * U), hσU]
        simpa only [hσU, hsq] using h
    have hpow : (1 + U) ^ Bs * Real.exp (-(U ^ 2 / 4)) ≤
        (k.factorial : ℝ) * Real.exp 3 * Real.exp (-(U ^ 2 / 8)) := by
      have h1 : (1 + U) ^ Bs ≤ (1 + U) ^ k := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg u]) (Nat.le_ceil _)
      have h2 : (1 + U) ^ k ≤ (k.factorial : ℝ) * Real.exp (1 + U) :=
        ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
          (Real.pow_div_factorial_le_exp (1 + U) (by linarith [abs_nonneg u]) k)).trans_eq
          (mul_comm _ _)
      calc (1 + U) ^ Bs * Real.exp (-(U ^ 2 / 4))
          ≤ (k.factorial : ℝ) * Real.exp (1 + U) * Real.exp (-(U ^ 2 / 4)) :=
            mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
        _ = (k.factorial : ℝ) * Real.exp (1 + U + -(U ^ 2 / 4)) := by
            rw [mul_assoc, ← Real.exp_add]
        _ ≤ (k.factorial : ℝ) * Real.exp (3 + -(U ^ 2 / 8)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (by nlinarith [sq_nonneg (U - 4)])) (by positivity)
        _ = (k.factorial : ℝ) * Real.exp 3 * Real.exp (-(U ^ 2 / 8)) := by
            rw [Real.exp_add, mul_assoc]
    refine hbd.trans ?_
    rw [show |(2 : ℝ) - 0| = 2 by norm_num,
      show Real.exp 1 * (N : ℝ) ^ 2 * Cs * (1 + |u|) ^ Bs *
        ((1 + U) ^ Bs * Real.exp (-(U ^ 2 / 4))) * 2 =
        Ch * ((1 + U) ^ Bs * Real.exp (-(U ^ 2 / 4))) by dsimp only [Ch]; ring]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hlim_rect : Tendsto (fun U : ℝ ↦ rectInt F 0 2 (-U) U) atTop
      (𝓝 (I * (∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ, F (((0 : ℝ) : ℂ) + (y : ℂ) * I)))) := by
    have hbot : Tendsto
        (fun U : ℝ ↦ ∫ x : ℝ in (0 : ℝ)..2, F ((x : ℂ) + ((-U : ℝ) : ℂ) * I))
        atTop (𝓝 0) := by
      simpa [neg_one_mul] using hhoriz_zero (-1) (by norm_num)
    have htop : Tendsto (fun U : ℝ ↦ ∫ x : ℝ in (0 : ℝ)..2, F ((x : ℂ) + (U : ℂ) * I))
        atTop (𝓝 0) := by
      simpa [one_mul] using hhoriz_zero 1 (by norm_num)
    have hright :=
      (intervalIntegral_tendsto_integral hint_pos tendsto_neg_atTop_atBot tendsto_id).const_mul I
    have hleft :=
      (intervalIntegral_tendsto_integral hint_zero tendsto_neg_atTop_atBot tendsto_id).const_mul I
    simpa only [rectInt_def, Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_zero,
      sub_zero, zero_add, id_eq] using ((hbot.sub htop).add hright).sub hleft
  have hEq := tendsto_nhds_unique (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop (|u| + 1)] with _ hU
    exact (hrect_U _ hU).symm)) hlim_rect
  have hI_eq : ∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * I) =
      2 * (π : ℂ) * L + ∫ y : ℝ, F (((0 : ℝ) : ℂ) + (y : ℂ) * I) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination -hEq
  have hGK_eq : gaussKernel N u = (Real.sqrt π : ℂ) * L +
      (1 / (2 * (Real.sqrt π : ℂ))) * ∫ y : ℝ, F (((0 : ℝ) : ℂ) + (y : ℂ) * I) := by
    have hpos_eq : (∫ v : ℝ, Complex.exp (((2 : ℂ) + (v : ℂ) * I) ^ 2 / 4) *
        (N : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
        riemannZeta ((2 : ℂ) + ((u + v : ℝ) : ℂ) * I)) =
        ∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * I) := by
      congr 1; ext v; dsimp only [F]; congr 2; push_cast; ring
    rw [gaussKernel_eq_vertical_integral hN u, hpos_eq, hI_eq, mul_add]
    congr 1
    have hsp : (Real.sqrt π : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsp2 : (Real.sqrt π : ℂ) ^ 2 = (π : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
    rw [← hsp2]; field_simp [hsp]
  have hL_bd : ‖(Real.sqrt π : ℂ) * L‖ ≤ 3 * (N : ℝ) * Real.exp (-(u ^ 2 / 4)) := by
    have hp_re : (p ^ 2 / 4).re = 1 / 4 - u ^ 2 / 4 := by
      simp [p, sq, Complex.mul_re]; ring
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_mul,
      Complex.norm_exp, hp_re, norm_nat_cpow_eq_rpow_re hN,
      show p.re = 1 by simp [p], Real.rpow_one, Real.exp_sub]
    have hsqrt_le : Real.sqrt π ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
    have hexp_le : Real.exp (1 / 4) ≤ 3 / 2 := by
      have h := Real.exp_bound (x := (1 / 4 : ℝ)) (by norm_num) (n := 2) (by norm_num)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
      have h1 := (abs_sub_le_iff.mp h).1; norm_num at h1; linarith
    have hrew : Real.exp (1 / 4) / Real.exp (u ^ 2 / 4) =
        Real.exp (1 / 4) * Real.exp (-(u ^ 2 / 4)) := by
      rw [Real.exp_neg, div_eq_mul_inv]
    rw [hrew]
    have h3 : Real.sqrt π * Real.exp (1 / 4) ≤ 3 := by
      nlinarith [Real.sqrt_nonneg π, Real.exp_pos (1 / 4)]
    have hne : 0 ≤ Real.exp (-(u ^ 2 / 4)) * (N : ℝ) := by positivity
    calc Real.sqrt π * (Real.exp (1 / 4) * Real.exp (-(u ^ 2 / 4)) * (N : ℝ))
        = (Real.sqrt π * Real.exp (1 / 4)) * (Real.exp (-(u ^ 2 / 4)) * (N : ℝ)) := by ring
      _ ≤ 3 * (Real.exp (-(u ^ 2 / 4)) * (N : ℝ)) := mul_le_mul_of_nonneg_right h3 hne
      _ = 3 * (N : ℝ) * Real.exp (-(u ^ 2 / 4)) := by ring
  have hlog_u_pos : 1 / 2 ≤ Real.log (2 + |u|) := by
    have h1 : Real.log 2 ≤ Real.log (2 + |u|) :=
      Real.log_le_log (by norm_num) (by linarith [abs_nonneg u])
    linarith [Real.log_two_gt_d9]
  have hzero_bd : ‖(1 / (2 * (Real.sqrt π : ℂ))) *
      ∫ y : ℝ, F (((0 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      C * (1 + |u|) ^ (1 / 2 : ℝ) * Real.log (2 + |u|) := by
    rw [norm_mul, one_div, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), ← one_div]
    have hnorm_int : ‖∫ y : ℝ, F (((0 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
        2 * C₀ * (1 + |u|) ^ (1 / 2 : ℝ) * Real.log (2 + |u|) * I₀ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hpt : ∀ y : ℝ, ‖F (((0 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
          2 * C₀ * (1 + |u|) ^ (1 / 2 : ℝ) * Real.log (2 + |u|) *
            ((1 + |y|) ^ (3 / 2 : ℝ) * Real.exp (-(y ^ 2 / 4))) := fun y ↦ by
        have hre0 : ((((0 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2 / 4).re = -(y ^ 2 / 4) := by
          simp [sq, Complex.mul_re]; ring
        dsimp only [F]
        rw [norm_mul, norm_mul, Complex.norm_exp, hre0, norm_nat_cpow_eq_rpow_re hN,
          show (((0 : ℝ) : ℂ) + (y : ℂ) * I).re = 0 by simp, Real.rpow_zero, mul_one]
        have hζy : ‖riemannZeta ((((0 : ℝ) : ℂ) + (y : ℂ) * I) + (u : ℂ) * I)‖ ≤
            C₀ * (1 + |y + u|) ^ (1 / 2 : ℝ) * Real.log (2 + |y + u|) := by
          have heq : (((0 : ℝ) : ℂ) + (y : ℂ) * I) + (u : ℂ) * I =
              ((y + u : ℝ) : ℂ) * I := by
            push_cast; ring
          rw [heq]; exact hζ_im (y + u)
        have h1yu : (1 + |y + u|) ^ (1 / 2 : ℝ) ≤
            (1 + |u|) ^ (1 / 2 : ℝ) * (1 + |y|) ^ (1 / 2 : ℝ) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          exact Real.rpow_le_rpow (by positivity)
            (by have := abs_add_le y u; nlinarith [abs_nonneg u, abs_nonneg y]) (by norm_num)
        have hlogyu : Real.log (2 + |y + u|) ≤ 2 * Real.log (2 + |u|) * (1 + |y|) := by
          have hmul : 2 + |y + u| ≤ (2 + |u|) * (1 + |y|) := by
            have := abs_add_le y u; nlinarith [abs_nonneg u, abs_nonneg y]
          have h1 : Real.log (2 + |y + u|) ≤ Real.log ((2 + |u|) * (1 + |y|)) :=
            Real.log_le_log (by positivity) hmul
          rw [Real.log_mul (by positivity) (by positivity)] at h1
          have h2 : Real.log (1 + |y|) ≤ |y| := by
            have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + |y|); linarith
          nlinarith [abs_nonneg y]
        have hpow32 : (1 + |y|) ^ (1 / 2 : ℝ) * (1 + |y|) = (1 + |y|) ^ (3 / 2 : ℝ) := by
          rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add (by positivity),
            Real.rpow_one]
        have hζy2 : ‖riemannZeta ((((0 : ℝ) : ℂ) + (y : ℂ) * I) + (u : ℂ) * I)‖ ≤
            2 * C₀ * (1 + |u|) ^ (1 / 2 : ℝ) * Real.log (2 + |u|) *
              (1 + |y|) ^ (3 / 2 : ℝ) := by
          have hlog_nn : 0 ≤ Real.log (2 + |y + u|) :=
            Real.log_nonneg (by linarith [abs_nonneg (y + u)])
          calc ‖riemannZeta ((((0 : ℝ) : ℂ) + (y : ℂ) * I) + (u : ℂ) * I)‖
              ≤ C₀ * ((1 + |u|) ^ (1 / 2 : ℝ) * (1 + |y|) ^ (1 / 2 : ℝ)) *
                  (2 * Real.log (2 + |u|) * (1 + |y|)) :=
                hζy.trans (mul_le_mul (mul_le_mul_of_nonneg_left h1yu hC₀.le) hlogyu hlog_nn
                  (by positivity))
            _ = 2 * C₀ * (1 + |u|) ^ (1 / 2 : ℝ) * Real.log (2 + |u|) *
                  ((1 + |y|) ^ (1 / 2 : ℝ) * (1 + |y|)) := by ring
            _ = _ := by rw [hpow32]
        calc Real.exp (-(y ^ 2 / 4)) *
              ‖riemannZeta ((((0 : ℝ) : ℂ) + (y : ℂ) * I) + (u : ℂ) * I)‖
            ≤ Real.exp (-(y ^ 2 / 4)) *
                (2 * C₀ * (1 + |u|) ^ (1 / 2 : ℝ) * Real.log (2 + |u|) *
                  (1 + |y|) ^ (3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hζy2 (Real.exp_pos _).le
          _ = _ := by ring
      calc ∫ y : ℝ, ‖F (((0 : ℝ) : ℂ) + (y : ℂ) * I)‖
          ≤ ∫ y : ℝ, 2 * C₀ * (1 + |u|) ^ (1 / 2 : ℝ) * Real.log (2 + |u|) *
              ((1 + |y|) ^ (3 / 2 : ℝ) * Real.exp (-(y ^ 2 / 4))) :=
            integral_mono hint_zero.norm (hI_int.const_mul _) hpt
        _ = 2 * C₀ * (1 + |u|) ^ (1 / 2 : ℝ) * Real.log (2 + |u|) * I₀ :=
            integral_const_mul _ _
    calc (1 / (2 * Real.sqrt π)) * ‖∫ y : ℝ, F (((0 : ℝ) : ℂ) + (y : ℂ) * I)‖
        ≤ (1 / (2 * Real.sqrt π)) *
            (2 * C₀ * (1 + |u|) ^ (1 / 2 : ℝ) * Real.log (2 + |u|) * I₀) :=
          mul_le_mul_of_nonneg_left hnorm_int (by positivity)
      _ ≤ C * (1 + |u|) ^ (1 / 2 : ℝ) * Real.log (2 + |u|) := by
          dsimp only [C]
          have hpos : 0 ≤ (1 / (2 * Real.sqrt π)) * (2 * C₀) *
              (1 + |u|) ^ (1 / 2 : ℝ) * Real.log (2 + |u|) := by
            have : 0 ≤ Real.log (2 + |u|) := by linarith
            positivity
          nlinarith
  rw [hGK_eq]
  exact (norm_add_le _ _).trans (add_le_add hL_bd hzero_bd)

private lemma sum_sep_exp_neg_quarter_sq_le {S : Finset ℝ}
    (hsep : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) (t₁ : ℝ) :
    ∑ t₂ ∈ S, Real.exp (-((t₁ - t₂) ^ 2 / 4)) ≤ 10 := by
  by_cases hS : S = ∅
  · subst hS; norm_num
  have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
  set A : ℝ := S.min' hne - 1
  set B : ℝ := S.max' hne + 1
  have hAB : A ≤ B := by
    have := Finset.min'_le S (S.max' hne) (Finset.max'_mem S hne); linarith
  have hsub : ∀ τ ∈ S, A ≤ τ - 1 / 2 ∧ τ + 1 / 2 ≤ B := fun τ hτ ↦
    ⟨by linarith [Finset.min'_le S τ hτ], by linarith [Finset.le_max' S τ hτ]⟩
  set w : ℝ → ℝ := fun x ↦ Real.exp (-((x - t₁) ^ 2 / 8))
  have hw_cont : Continuous w := by fun_prop
  have hw_int : Integrable w := by
    have h := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).comp_sub_right t₁
    exact h.congr (Eventually.of_forall fun x ↦ by dsimp only [w]; congr 1; ring)
  have hpt : ∀ t₂ ∈ S, Real.exp (-((t₁ - t₂) ^ 2 / 4)) ≤
      Real.exp (1 / 16) * ∫ x in (t₂ - 1 / 2)..(t₂ + 1 / 2), w x := fun t₂ _ ↦ by
    have hmono : ∀ x ∈ Set.Icc (t₂ - 1 / 2) (t₂ + 1 / 2),
        Real.exp (-((t₁ - t₂) ^ 2 / 4)) ≤ Real.exp (1 / 16) * w x := fun x hx ↦ by
      dsimp only [w]; rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hx2 : (x - t₂) ^ 2 ≤ 1 / 4 := by
        nlinarith [hx.1, hx.2]
      have hsq : (x - t₁) ^ 2 ≤ 2 * (t₁ - t₂) ^ 2 + 2 * (x - t₂) ^ 2 := by
        nlinarith [sq_nonneg ((x - t₂) + (t₁ - t₂))]
      linarith
    have hint := intervalIntegral.integral_mono_on (μ := volume) (a := t₂ - 1 / 2)
      (b := t₂ + 1 / 2) (by linarith)
      intervalIntegrable_const ((hw_cont.intervalIntegrable _ _).const_mul _) hmono
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show (t₂ + 1 / 2) - (t₂ - 1 / 2) = 1 by ring, one_mul,
      intervalIntegral.integral_const_mul] at hint
    exact hint
  have hsum_int :
      ∑ t₂ ∈ S, ∫ x in (t₂ - 1 / 2)..(t₂ + 1 / 2), w x ≤ ∫ x : ℝ, w x := by
    have h1 := sum_integral_unit_intervals_le S hAB hsub (fun x hx y hy hne ↦ hsep x hx y hy hne)
      hw_cont (fun x ↦ (Real.exp_pos _).le)
    rw [intervalIntegral.integral_of_le hAB] at h1
    exact h1.trans
      (setIntegral_le_integral hw_int (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le))
  have hgauss : ∫ x : ℝ, w x = Real.sqrt (8 * π) := by
    have h1 : ∫ x : ℝ, w x = ∫ x : ℝ, Real.exp (-(1 / 8) * x ^ 2) := by
      have htr := MeasureTheory.integral_sub_right_eq_self (μ := volume)
        (fun x : ℝ ↦ Real.exp (-(1 / 8) * x ^ 2)) t₁
      exact (integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only [w]; congr 1; ring)).trans htr
    rw [h1, integral_gaussian (1 / 8 : ℝ)]; congr 1; ring
  have hconst : Real.exp (1 / 16) * Real.sqrt (8 * π) ≤ 10 := by
    have hexp : Real.exp (1 / 16) ≤ 2 := by
      have h := Real.exp_bound (x := (1 / 16 : ℝ)) (by norm_num) (n := 2) (by norm_num)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
      have h1 := (abs_sub_le_iff.mp h).1; norm_num at h1; linarith
    have hsq : Real.sqrt (8 * π) ≤ 6 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
    have hexp' : Real.exp (1 / 16) ≤ 5 / 4 := by
      have h := Real.exp_bound (x := (1 / 16 : ℝ)) (by norm_num) (n := 2) (by norm_num)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
      have h1 := (abs_sub_le_iff.mp h).1; norm_num at h1; linarith
    nlinarith [Real.sqrt_nonneg (8 * π), Real.exp_pos (1 / 16)]
  calc ∑ t₂ ∈ S, Real.exp (-((t₁ - t₂) ^ 2 / 4))
      ≤ ∑ t₂ ∈ S, Real.exp (1 / 16) * ∫ x in (t₂ - 1 / 2)..(t₂ + 1 / 2), w x :=
        Finset.sum_le_sum hpt
    _ = Real.exp (1 / 16) * ∑ t₂ ∈ S, ∫ x in (t₂ - 1 / 2)..(t₂ + 1 / 2), w x :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (1 / 16) * ∫ x : ℝ, w x :=
        mul_le_mul_of_nonneg_left hsum_int (Real.exp_pos _).le
    _ = Real.exp (1 / 16) * Real.sqrt (8 * π) := by rw [hgauss]
    _ ≤ 10 := hconst

/-- **Huxley's large values theorem** for dyadic Dirichlet polynomials (general `L²`-energy form
with sharp logarithmic factor `(Real.log T) ^ 2`).
There exists an absolute constant `C > 0` such that for any `T ≥ 2`, `N ≥ 1`, `V > 0`,
coefficients `a : ℕ → ℂ`, and `1`-separated points `S ⊆ [-T, T]` where
`V ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), a n * n ^ (-t * I)‖`, we have
`|S| ≤ C * (Real.log T) ^ 2 * (G * N / V ^ 2 + G ^ 3 * N * T / V ^ 6)`
where `G = ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2`. -/
lemma exists_huxley_large_values_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ) (S : Finset ℝ) (V : ℝ),
        2 ≤ T → 1 ≤ N → 0 < V →
        (∀ t ∈ S, |t| ≤ T) →
        (∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
        (∀ t ∈ S,
          V ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-(t : ℂ) * I)‖) →
        (S.card : ℝ) ≤
          C * (Real.log T) ^ 2 *
            ((∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2) * (N : ℝ) / V ^ 2 +
             (∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2) ^ 3 * (N : ℝ) * T / V ^ 6) := by
  obtain ⟨Ck, hCk, hGK⟩ := norm_gaussKernel_le
  set C₁ : ℝ := 60 * Real.exp 1
  set C₂ : ℝ := Real.exp 1 * Ck
  set C : ℝ := max (4 * C₁) (512 * C₁ * C₂ ^ 2)
  refine ⟨C, by positivity, fun T N a S V hT hN hV hST hsep hlarge ↦ ?_⟩
  set G : ℝ := ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlogT_ge : 1 / 2 ≤ Real.log T := by
    have h1 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    linarith [Real.log_two_gt_d9]
  have hlogT_pos : 0 < Real.log T := by linarith
  by_cases hS0 : S = ∅
  · subst hS0; simp only [Finset.card_empty, Nat.cast_zero]; positivity
  obtain ⟨t_w, ht_w⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
  have hGN_ge : V ^ 2 ≤ G * (N : ℝ) := by
    have hD := hlarge t_w ht_w
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioc N (2 * N))
      (fun n ↦ ‖a n‖) (fun _ ↦ (1 : ℝ))
    have hle : V ≤ ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ := by
      refine hD.trans ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n hn ↦ ?_))
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      rw [norm_mul, norm_nat_cpow_eq_rpow_re hn1,
        show (-(t_w : ℂ) * I).re = 0 by simp, Real.rpow_zero, mul_one]
    have hsq := pow_le_pow_left₀ hV.le hle 2
    have hcard : (Finset.Ioc N (2 * N)).card = N := by rw [Nat.card_Ioc]; omega
    calc V ^ 2 ≤ (∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ * 1) ^ 2 := by simpa using hsq
      _ ≤ (∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2) *
            (∑ _n ∈ Finset.Ioc N (2 * N), (1 : ℝ) ^ 2) := hcs
      _ = G * (N : ℝ) := by simp [G, hcard]
  have hG_pos : 0 < G := by
    by_contra h; push Not at h
    have : G = 0 := le_antisymm h hG_nn
    rw [this, zero_mul] at hGN_ge; nlinarith
  have h1_le_GN : 1 ≤ G * (N : ℝ) / V ^ 2 := (one_le_div (sq_pos_of_pos hV)).mpr hGN_ge
  have hhalasz : ∀ (S₀ : Finset ℝ) (T₀ : ℝ), S₀ ⊆ S → 0 ≤ T₀ →
      (∀ t₁ ∈ S₀, ∀ t₂ ∈ S₀, |t₁ - t₂| ≤ T₀) →
      (S₀.card : ℝ) ^ 2 * V ^ 2 ≤
        (30 * Real.exp 1) * G * (S₀.card : ℝ) * (N : ℝ) +
        C₂ * G * (S₀.card : ℝ) ^ 2 * (1 + T₀) ^ (1 / 2 : ℝ) * Real.log (2 + T₀) := by
    intro S₀ T₀ hsub hT₀ hdiam
    set D : ℝ → ℂ := fun t ↦
      ∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-(t : ℂ) * I)
    set c : ℝ → ℂ := fun t ↦
      if D t = 0 then 0 else starRingEnd ℂ (D t) / (‖D t‖ : ℂ)
    have hc_norm : ∀ t, ‖c t‖ ≤ 1 := fun t ↦ by
      dsimp only [c]; split_ifs with h0
      · simp
      · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr h0)]
    have hcD : ∀ t, c t * D t = (‖D t‖ : ℂ) := fun t ↦ by
      dsimp only [c]; split_ifs with h0
      · simp [h0]
      · rw [div_mul_eq_mul_div, Complex.conj_mul', sq,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))]
    have hVsum : (S₀.card : ℝ) * V ≤ ∑ n ∈ Finset.Ioc N (2 * N),
        ‖a n‖ * ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ := by
      have h1 : (S₀.card : ℝ) * V ≤ ∑ t ∈ S₀, ‖D t‖ := by
        calc (S₀.card : ℝ) * V = ∑ _t ∈ S₀, V := by simp
          _ ≤ ∑ t ∈ S₀, ‖D t‖ := Finset.sum_le_sum fun t ht ↦ hlarge t (hsub ht)
      have h2 : ((∑ t ∈ S₀, ‖D t‖ : ℝ) : ℂ) =
          ∑ n ∈ Finset.Ioc N (2 * N),
            a n * ∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I) := by
        calc ((∑ t ∈ S₀, ‖D t‖ : ℝ) : ℂ)
            = ∑ t ∈ S₀, c t * D t := by
              push_cast; exact Finset.sum_congr rfl fun t _ ↦ (hcD t).symm
          _ = ∑ t ∈ S₀, ∑ n ∈ Finset.Ioc N (2 * N),
                a n * (c t * (n : ℂ) ^ (-(t : ℂ) * I)) :=
              Finset.sum_congr rfl fun t _ ↦ by
                dsimp only [D]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = ∑ n ∈ Finset.Ioc N (2 * N), ∑ t ∈ S₀,
                a n * (c t * (n : ℂ) ^ (-(t : ℂ) * I)) :=
              Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      have h3 : ∑ t ∈ S₀, ‖D t‖ ≤ ‖((∑ t ∈ S₀, ‖D t‖ : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      refine h1.trans (h3.trans ?_)
      rw [h2]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ (norm_mul _ _).le)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioc N (2 * N))
      (fun n ↦ ‖a n‖) (fun n ↦ ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖)
    have hstep1 : (S₀.card : ℝ) ^ 2 * V ^ 2 ≤
        G * ∑ n ∈ Finset.Ioc N (2 * N),
          ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hVsum 2
      rw [mul_pow] at hsq; exact hsq.trans hcs
    have hw_lo : ∀ n ∈ Finset.Ioc N (2 * N),
        Real.exp (-1) ≤ gaussWeight N n := fun n hn ↦ by
      have hn1 : N < n := (Finset.mem_Ioc.mp hn).1
      have hn2 : n ≤ 2 * N := (Finset.mem_Ioc.mp hn).2
      have hn0 : n ≠ 0 := by omega
      dsimp only [gaussWeight]; simp only [hn0, ↓reduceIte]
      refine Real.exp_le_exp.mpr ?_
      have hdiv_ge : 1 ≤ (n : ℝ) / N := (one_le_div hNpos).mpr (Nat.cast_le.mpr hn1.le)
      have hdiv_le : (n : ℝ) / N ≤ 2 := (div_le_iff₀ hNpos).mpr (by exact_mod_cast hn2)
      have hlog_nn : 0 ≤ Real.log ((n : ℝ) / N) := Real.log_nonneg hdiv_ge
      have hlog_le : Real.log ((n : ℝ) / N) ≤ 1 := by
        have := Real.log_le_log (by linarith) hdiv_le
        have h2e : Real.log 2 ≤ 1 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
        linarith
      nlinarith
    have hsum_w : Summable (fun n : ℕ ↦
        gaussWeight N n * ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2) := by
      refine ((summable_gaussWeight N hN).mul_right ((S₀.card : ℝ) ^ 2)).of_nonneg_of_le
        (fun n ↦ mul_nonneg (gaussWeight_nonneg N n) (sq_nonneg _)) (fun n ↦ ?_)
      refine mul_le_mul_of_nonneg_left ?_ (gaussWeight_nonneg N n)
      by_cases hn : n = 0
      · subst hn
        have htriv :
            ‖∑ t ∈ S₀, c t * ((0 : ℕ) : ℂ) ^ (-(t : ℂ) * I)‖ ≤ S₀.card := by
          refine (norm_sum_le _ _).trans ?_
          calc ∑ t ∈ S₀, ‖c t * ((0 : ℕ) : ℂ) ^ (-(t : ℂ) * I)‖
              ≤ ∑ _t ∈ S₀, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by
                rw [norm_mul]; by_cases ht0 : -(t : ℂ) * I = 0
                · rw [ht0, Complex.cpow_zero, norm_one, mul_one]; exact hc_norm t
                · rw [Nat.cast_zero, Complex.zero_cpow ht0, norm_zero, mul_zero]; norm_num
            _ = S₀.card := by simp
        exact pow_le_pow_left₀ (norm_nonneg _) htriv 2
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
        have hbd : ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ≤ S₀.card := by
          refine (norm_sum_le _ _).trans ?_
          calc ∑ t ∈ S₀, ‖c t * (n : ℂ) ^ (-(t : ℂ) * I)‖
              ≤ ∑ _t ∈ S₀, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by
                rw [norm_mul, norm_nat_cpow_eq_rpow_re hn1,
                  show (-(t : ℂ) * I).re = 0 by simp, Real.rpow_zero, mul_one]; exact hc_norm t
            _ = S₀.card := by simp
        exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
    have hstep2 :
        ∑ n ∈ Finset.Ioc N (2 * N),
          ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
        Real.exp 1 * ∑' n : ℕ,
          gaussWeight N n * ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 := by
      have h1 :
          ∑ n ∈ Finset.Ioc N (2 * N),
            ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
          Real.exp 1 * ∑ n ∈ Finset.Ioc N (2 * N),
            gaussWeight N n * ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hlo := hw_lo n hn
        have hmul : 1 ≤ Real.exp 1 * gaussWeight N n := by
          calc (1 : ℝ) = Real.exp 1 * Real.exp (-1) := by
                rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            _ ≤ Real.exp 1 * gaussWeight N n := mul_le_mul_of_nonneg_left hlo (Real.exp_pos _).le
        rw [← mul_assoc]
        exact le_mul_of_one_le_left (sq_nonneg _) hmul
      exact h1.trans (mul_le_mul_of_nonneg_left
        (hsum_w.sum_le_tsum _ fun n _ ↦ mul_nonneg (gaussWeight_nonneg N n) (sq_nonneg _))
        (Real.exp_pos _).le)
    have hexpand : ((∑' n : ℕ, gaussWeight N n *
        ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) =
        ∑ t₁ ∈ S₀, ∑ t₂ ∈ S₀,
          c t₁ * starRingEnd ℂ (c t₂) * gaussKernel N (t₁ - t₂) := by
      rw [Complex.ofReal_tsum]
      have hsum_pair : ∀ t₁ ∈ S₀, ∀ t₂ ∈ S₀,
          Summable (fun n : ℕ ↦ c t₁ * starRingEnd ℂ (c t₂) *
            ((gaussWeight N n : ℂ) * (n : ℂ) ^ (-((t₁ - t₂ : ℝ) : ℂ) * I))) :=
        fun t₁ _ t₂ _ ↦ by
          refine ((summable_gaussWeight N hN).mul_left
            (‖c t₁ * starRingEnd ℂ (c t₂)‖)).of_norm_bounded fun n ↦ ?_
          rw [norm_mul (c t₁ * starRingEnd ℂ (c t₂)), norm_mul (gaussWeight N n : ℂ),
            Complex.norm_real, Real.norm_of_nonneg (gaussWeight_nonneg N n)]
          by_cases hn : n = 0
          · simp [gaussWeight, hn]
          · rw [norm_nat_cpow_eq_rpow_re (Nat.pos_of_ne_zero hn),
              show (-((t₁ - t₂ : ℝ) : ℂ) * I).re = 0 by simp, Real.rpow_zero, mul_one]
      have hterm_eq : ∀ n : ℕ,
          ((gaussWeight N n *
            ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) =
          ∑ t₁ ∈ S₀, ∑ t₂ ∈ S₀, c t₁ * starRingEnd ℂ (c t₂) *
            ((gaussWeight N n : ℂ) *
              (n : ℂ) ^ (-((t₁ - t₂ : ℝ) : ℂ) * I)) := fun n ↦ by
        by_cases hn : n = 0
        · simp [gaussWeight, hn]
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
          rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
            map_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
          have hconj_cpow : starRingEnd ℂ ((n : ℂ) ^ (-(t₂ : ℂ) * I)) =
              (n : ℂ) ^ ((t₂ : ℂ) * I) := by
            rw [Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hn_ne,
              ← Complex.exp_conj, map_mul, ← Complex.ofReal_natCast n,
              ← Complex.ofReal_log hn_pos.le, Complex.conj_ofReal, map_mul, map_neg,
              Complex.conj_ofReal, Complex.conj_I]
            congr 1; ring
          rw [map_mul, hconj_cpow]
          have hpow : (n : ℂ) ^ (-(t₁ : ℂ) * I) * (n : ℂ) ^ ((t₂ : ℂ) * I) =
              (n : ℂ) ^ (-((t₁ - t₂ : ℝ) : ℂ) * I) := by
            rw [← Complex.cpow_add _ _ hn_ne]; congr 1; push_cast; ring
          calc (gaussWeight N n : ℂ) * (c t₁ * (n : ℂ) ^ (-(t₁ : ℂ) * I) *
                (starRingEnd ℂ (c t₂) * (n : ℂ) ^ ((t₂ : ℂ) * I)))
              = c t₁ * starRingEnd ℂ (c t₂) * ((gaussWeight N n : ℂ) *
                  ((n : ℂ) ^ (-(t₁ : ℂ) * I) * (n : ℂ) ^ ((t₂ : ℂ) * I))) := by ring
            _ = _ := by rw [hpow]
      simp_rw [hterm_eq]
      rw [Summable.tsum_finsetSum fun t₁ ht₁ ↦
        summable_sum fun t₂ ht₂ ↦ hsum_pair t₁ ht₁ t₂ ht₂]
      refine Finset.sum_congr rfl fun t₁ ht₁ ↦ ?_
      rw [Summable.tsum_finsetSum fun t₂ ht₂ ↦ hsum_pair t₁ ht₁ t₂ ht₂]
      refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
      dsimp only [gaussKernel]; rw [tsum_mul_left]
    have hstep3 :
        ∑' n : ℕ,
          gaussWeight N n * ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
        30 * (S₀.card : ℝ) * (N : ℝ) +
        Ck * (S₀.card : ℝ) ^ 2 * (1 + T₀) ^ (1 / 2 : ℝ) * Real.log (2 + T₀) := by
      have hnn : 0 ≤ ∑' n : ℕ,
          gaussWeight N n * ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 :=
        tsum_nonneg fun n ↦ mul_nonneg (gaussWeight_nonneg N n) (sq_nonneg _)
      calc ∑' n : ℕ,
            gaussWeight N n * ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2
          = ‖((∑' n : ℕ, gaussWeight N n *
              ‖∑ t ∈ S₀, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg hnn]
        _ = ‖∑ t₁ ∈ S₀, ∑ t₂ ∈ S₀,
              c t₁ * starRingEnd ℂ (c t₂) * gaussKernel N (t₁ - t₂)‖ := by
            rw [hexpand]
        _ ≤ ∑ t₁ ∈ S₀, ∑ t₂ ∈ S₀, ‖gaussKernel N (t₁ - t₂)‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t₁ _ ↦
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun t₂ _ ↦ ?_))
            rw [norm_mul, norm_mul, Complex.norm_conj]
            have hcc : ‖c t₁‖ * ‖c t₂‖ ≤ 1 := by
              calc ‖c t₁‖ * ‖c t₂‖ ≤ 1 * 1 :=
                    mul_le_mul (hc_norm t₁) (hc_norm t₂) (norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            exact mul_le_of_le_one_left (norm_nonneg _) hcc
        _ ≤ ∑ t₁ ∈ S₀, ∑ t₂ ∈ S₀,
              (3 * (N : ℝ) * Real.exp (-((t₁ - t₂) ^ 2 / 4)) +
                Ck * (1 + T₀) ^ (1 / 2 : ℝ) * Real.log (2 + T₀)) := by
            refine Finset.sum_le_sum fun t₁ ht₁ ↦ Finset.sum_le_sum fun t₂ ht₂ ↦ ?_
            refine (hGK N hN (t₁ - t₂)).trans (add_le_add le_rfl ?_)
            have hd := hdiam t₁ ht₁ t₂ ht₂
            have hrp : (1 + |t₁ - t₂|) ^ (1 / 2 : ℝ) ≤ (1 + T₀) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
            have hlg : Real.log (2 + |t₁ - t₂|) ≤ Real.log (2 + T₀) :=
              Real.log_le_log (by positivity) (by linarith)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hrp hCk.le) hlg
              (Real.log_nonneg (by linarith [abs_nonneg (t₁ - t₂)])) (by positivity)
        _ = 3 * (N : ℝ) *
              (∑ t₁ ∈ S₀, ∑ t₂ ∈ S₀, Real.exp (-((t₁ - t₂) ^ 2 / 4))) +
              Ck * (S₀.card : ℝ) ^ 2 * (1 + T₀) ^ (1 / 2 : ℝ) * Real.log (2 + T₀) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
            ring
        _ ≤ 3 * (N : ℝ) * ((S₀.card : ℝ) * 10) +
              Ck * (S₀.card : ℝ) ^ 2 * (1 + T₀) ^ (1 / 2 : ℝ) * Real.log (2 + T₀) := by
            refine add_le_add
              (mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ 3 * (N : ℝ))) le_rfl
            calc ∑ t₁ ∈ S₀, ∑ t₂ ∈ S₀, Real.exp (-((t₁ - t₂) ^ 2 / 4))
                ≤ ∑ _t₁ ∈ S₀, (10 : ℝ) := Finset.sum_le_sum fun t₁ _ ↦
                  sum_sep_exp_neg_quarter_sq_le
                    (fun x hx y hy hne ↦ hsep x (hsub hx) y (hsub hy) hne) t₁
              _ = (S₀.card : ℝ) * 10 := by simp
        _ = _ := by ring
    calc (S₀.card : ℝ) ^ 2 * V ^ 2
        ≤ G * (Real.exp 1 * (30 * (S₀.card : ℝ) * (N : ℝ) +
            Ck * (S₀.card : ℝ) ^ 2 * (1 + T₀) ^ (1 / 2 : ℝ) * Real.log (2 + T₀))) :=
          hstep1.trans (mul_le_mul_of_nonneg_left (hstep2.trans
            (mul_le_mul_of_nonneg_left hstep3 (Real.exp_pos _).le)) hG_nn)
      _ = _ := by dsimp only [C₂]; ring
  set T₀ : ℝ := V ^ 4 / (128 * C₂ ^ 2 * G ^ 2 * (Real.log T) ^ 2)
  have hT₀_pos : 0 < T₀ := by positivity
  have hC₂_ne : C₂ ≠ 0 := by positivity
  have hlog3T : Real.log (2 + 2 * T) ≤ 4 * Real.log T := by
    have hT2 : 4 ≤ T ^ 2 := by nlinarith
    have h1 : 2 + 2 * T ≤ T ^ 4 := by nlinarith [show T ^ 4 = (T ^ 2) ^ 2 by ring]
    have h2 : Real.log (2 + 2 * T) ≤ Real.log (T ^ 4) := Real.log_le_log (by linarith) h1
    rw [Real.log_pow] at h2; norm_num at h2; exact h2
  have hsub_card : ∀ (S₀ : Finset ℝ), S₀ ⊆ S →
      (∀ t₁ ∈ S₀, ∀ t₂ ∈ S₀, |t₁ - t₂| ≤ min T₀ (2 * T)) →
      (S₀.card : ℝ) ≤ C₁ * (G * (N : ℝ) / V ^ 2) := fun S₀ hsub hdiam ↦ by
    by_cases hT₀1 : T₀ < 1
    · have hle1 : S₀.card ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := Finset.one_lt_card.mp hgt
        have := hsep t₁ (hsub ht₁) t₂ (hsub ht₂) hne
        have := (hdiam t₁ ht₁ t₂ ht₂).trans (min_le_left _ _); linarith
      have hC1 : (1 : ℝ) ≤ C₁ := by
        dsimp only [C₁]; nlinarith [Real.add_one_le_exp (1 : ℝ)]
      calc (S₀.card : ℝ) ≤ 1 := by exact_mod_cast hle1
        _ ≤ C₁ * (G * (N : ℝ) / V ^ 2) := by nlinarith
    · push Not at hT₀1
      have hbd := hhalasz S₀ (min T₀ (2 * T)) hsub (le_min hT₀_pos.le (by linarith)) hdiam
      have hpow_le : C₂ * G * (1 + min T₀ (2 * T)) ^ (1 / 2 : ℝ) *
          Real.log (2 + min T₀ (2 * T)) ≤ V ^ 2 / 2 := by
        have h1T0 : 1 + min T₀ (2 * T) ≤ 2 * T₀ := by linarith [min_le_left T₀ (2 * T)]
        have hlg : Real.log (2 + min T₀ (2 * T)) ≤ 4 * Real.log T :=
          (Real.log_le_log (by linarith [le_min hT₀_pos.le (by linarith : (0 : ℝ) ≤ 2 * T)])
            (by linarith [min_le_right T₀ (2 * T)])).trans hlog3T
        have hr1 : (1 + min T₀ (2 * T)) ^ (1 / 2 : ℝ) ≤ Real.sqrt (2 * T₀) := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow (by positivity) h1T0 (by norm_num)
        have hsqrt_eq : Real.sqrt (2 * T₀) = V ^ 2 / (8 * C₂ * G * Real.log T) := by
          rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
          dsimp only [T₀]; field_simp [hC₂_ne, hG_pos.ne', hlogT_pos.ne']; ring
        have hval : C₂ * G * Real.sqrt (2 * T₀) * (4 * Real.log T) = V ^ 2 / 2 := by
          rw [hsqrt_eq]; field_simp [hC₂_ne, hG_pos.ne', hlogT_pos.ne']; ring
        have hmin_nn : 0 ≤ min T₀ (2 * T) := le_min hT₀_pos.le (by linarith)
        calc C₂ * G * (1 + min T₀ (2 * T)) ^ (1 / 2 : ℝ) * Real.log (2 + min T₀ (2 * T))
            ≤ C₂ * G * Real.sqrt (2 * T₀) * (4 * Real.log T) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hr1 (by positivity)) hlg
                (Real.log_nonneg (by linarith)) (by positivity)
          _ = V ^ 2 / 2 := hval
      have hhalf : (S₀.card : ℝ) ^ 2 * (V ^ 2 / 2) ≤
          (30 * Real.exp 1) * G * (S₀.card : ℝ) * (N : ℝ) := by
        nlinarith [sq_nonneg (S₀.card : ℝ)]
      rcases eq_or_ne S₀.card 0 with h0 | hne
      · simp only [h0, Nat.cast_zero]; positivity
      · have hpos : (0 : ℝ) < S₀.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
        rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hV)]
        have hmul : (S₀.card : ℝ) * ((S₀.card : ℝ) * V ^ 2) ≤
            (S₀.card : ℝ) * (C₁ * (G * (N : ℝ))) := by
          dsimp only [C₁]; linarith
        exact le_of_mul_le_mul_left hmul hpos
  by_cases hbig : 2 * T ≤ T₀
  · have h1 := hsub_card S Finset.Subset.rfl fun t₁ ht₁ t₂ ht₂ ↦ by
      rw [min_eq_right hbig]
      have := abs_sub t₁ t₂; linarith [hST t₁ ht₁, hST t₂ ht₂]
    have hlog2 : 1 ≤ 4 * (Real.log T) ^ 2 := by nlinarith
    calc (S.card : ℝ) ≤ C₁ * (G * (N : ℝ) / V ^ 2) := h1
      _ ≤ (4 * C₁) * (Real.log T) ^ 2 * (G * (N : ℝ) / V ^ 2) := by
          have hnn : 0 ≤ C₁ * (G * (N : ℝ) / V ^ 2) := by positivity
          nlinarith
      _ ≤ C * (Real.log T) ^ 2 * (G * (N : ℝ) / V ^ 2 + G ^ 3 * (N : ℝ) * T / V ^ 6) := by
          have hC1 : 4 * C₁ ≤ C := le_max_left _ _
          have h1' : (4 * C₁) * (Real.log T) ^ 2 ≤ C * (Real.log T) ^ 2 :=
            mul_le_mul_of_nonneg_right hC1 (sq_nonneg _)
          have h2' : G * (N : ℝ) / V ^ 2 ≤
              G * (N : ℝ) / V ^ 2 + G ^ 3 * (N : ℝ) * T / V ^ 6 :=
            le_add_of_nonneg_right (by positivity)
          exact mul_le_mul h1' h2' (by positivity) (by positivity)
  · push Not at hbig
    set M : ℕ := ⌈2 * T / T₀⌉₊
    have hM_pos : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
    have hM_le : (M : ℝ) ≤ 4 * T / T₀ := by
      have h1 : 1 ≤ 2 * T / T₀ := (one_le_div hT₀_pos).mpr hbig.le
      have h2 := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * T / T₀)).le
      have h4 : 2 * T / T₀ + 2 * T / T₀ = 4 * T / T₀ := by ring
      linarith
    set Sj : ℕ → Finset ℝ := fun j ↦
      S.filter fun t ↦ -T + (j : ℝ) * T₀ ≤ t ∧ t ≤ -T + ((j : ℝ) + 1) * T₀
    have hcover : S ⊆ (Finset.range M).biUnion Sj := fun t ht ↦ by
      rw [Finset.mem_biUnion]
      have ht_lo : -T ≤ t := (abs_le.mp (hST t ht)).1
      have ht_hi : t ≤ T := (abs_le.mp (hST t ht)).2
      set j : ℕ := min (M - 1) ⌊(t + T) / T₀⌋₊
      refine ⟨j, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨ht, ?_, ?_⟩⟩
      · have hj_le : (j : ℝ) ≤ (t + T) / T₀ :=
          (Nat.cast_le.mpr (Nat.min_le_right _ _)).trans
            (Nat.floor_le (div_nonneg (by linarith) hT₀_pos.le))
        have := (le_div_iff₀ hT₀_pos).mp hj_le; linarith
      · by_cases hlt : ⌊(t + T) / T₀⌋₊ ≤ M - 1
        · have hj_eq : j = ⌊(t + T) / T₀⌋₊ := min_eq_right hlt
          rw [hj_eq]
          have := (div_lt_iff₀ hT₀_pos).mp (Nat.lt_floor_add_one ((t + T) / T₀)); linarith
        · push Not at hlt
          have hj_eq : j = M - 1 := min_eq_left hlt.le
          rw [hj_eq, Nat.cast_sub hM_pos, Nat.cast_one, sub_add_cancel]
          have := (div_le_iff₀ hT₀_pos).mp (Nat.le_ceil (2 * T / T₀)); linarith
    have hcard_le : (S.card : ℝ) ≤ ∑ j ∈ Finset.range M, ((Sj j).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have hsum_le : ∑ j ∈ Finset.range M, ((Sj j).card : ℝ) ≤
        (M : ℝ) * (C₁ * (G * (N : ℝ) / V ^ 2)) := by
      calc ∑ j ∈ Finset.range M, ((Sj j).card : ℝ)
          ≤ ∑ _j ∈ Finset.range M, (C₁ * (G * (N : ℝ) / V ^ 2)) :=
            Finset.sum_le_sum fun j _ ↦ hsub_card (Sj j) (Finset.filter_subset _ _)
              fun t₁ ht₁ t₂ ht₂ ↦ by
                rw [min_eq_left hbig.le]
                have h1 := (Finset.mem_filter.mp ht₁).2
                have h2 := (Finset.mem_filter.mp ht₂).2
                exact abs_le.mpr ⟨by linarith, by linarith⟩
        _ = _ := by simp
    calc (S.card : ℝ) ≤ (M : ℝ) * (C₁ * (G * (N : ℝ) / V ^ 2)) := hcard_le.trans hsum_le
      _ ≤ (4 * T / T₀) * (C₁ * (G * (N : ℝ) / V ^ 2)) :=
          mul_le_mul_of_nonneg_right hM_le (by positivity)
      _ = (512 * C₁ * C₂ ^ 2) * (Real.log T) ^ 2 * (G ^ 3 * (N : ℝ) * T / V ^ 6) := by
          dsimp only [T₀]; field_simp [hV.ne', hC₂_ne, hG_pos.ne', hlogT_pos.ne']; ring
      _ ≤ C * (Real.log T) ^ 2 * (G * (N : ℝ) / V ^ 2 + G ^ 3 * (N : ℝ) * T / V ^ 6) := by
          have hC2 : 512 * C₁ * C₂ ^ 2 ≤ C := le_max_right _ _
          have h1' : (512 * C₁ * C₂ ^ 2) * (Real.log T) ^ 2 ≤ C * (Real.log T) ^ 2 :=
            mul_le_mul_of_nonneg_right hC2 (sq_nonneg _)
          have h2' : G ^ 3 * (N : ℝ) * T / V ^ 6 ≤
              G * (N : ℝ) / V ^ 2 + G ^ 3 * (N : ℝ) * T / V ^ 6 :=
            le_add_of_nonneg_left (by positivity)
          exact mul_le_mul h1' h2' (by positivity) (by positivity)


end HuxleyLargeValuesH5

theorem huxley_large_values_target :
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
             (∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2) ^ 3 * (N : ℝ) * T / V ^ 6) :=
  HuxleyLargeValuesH5.exists_huxley_large_values_le


theorem OMA.solution :
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3_H1_R1.H1 :=
  huxley_large_values_target
