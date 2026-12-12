import OMAStatements.S_mo_76697
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace OMA.P_mo_76697

private lemma weighted_am_gm (h k : ℕ) (hh : 1 ≤ h) {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hprod : x ^ k * y * z ^ (h - 1) = 1) :
    (h + k : ℝ) ≤ (k : ℝ) * x + y + ((h - 1 : ℕ) : ℝ) * z := by
  have hlog : Real.log (x ^ k * y * z ^ (h - 1)) = 0 := by
    rw [hprod, Real.log_one]
  rw [Real.log_mul (mul_pos (pow_pos hx k) hy).ne' (pow_pos hz (h - 1)).ne',
    Real.log_mul (pow_pos hx k).ne' hy.ne', Real.log_pow, Real.log_pow] at hlog
  have h1 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx
  have h2 : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy
  have h3 : Real.log z ≤ z - 1 := Real.log_le_sub_one_of_pos hz
  have hh1 : ((h - 1 : ℕ) : ℝ) + 1 = (h : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hh
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hh0 : (0 : ℝ) ≤ (h - 1 : ℕ) := Nat.cast_nonneg (h - 1)
  nlinarith

private lemma cauchy_schwarz_cap {R y p : ℝ} (hR : 0 < R) (hy : y ^ 2 ≤ R ^ 2) :
    (Real.sqrt (R ^ 2 - y ^ 2) - y * p) / R ≤ Real.sqrt (1 + p ^ 2) := by
  rw [div_le_iff₀ hR]
  by_cases hsign : Real.sqrt (R ^ 2 - y ^ 2) - y * p ≤ 0
  · exact hsign.trans (mul_nonneg (Real.sqrt_nonneg _) hR.le)
  · push Not at hsign
    have hsq : (Real.sqrt (R ^ 2 - y ^ 2) - y * p) ^ 2 ≤ (Real.sqrt (1 + p ^ 2) * R) ^ 2 := by
      have h1 : Real.sqrt (R ^ 2 - y ^ 2) ^ 2 = R ^ 2 - y ^ 2 :=
        Real.sq_sqrt (sub_nonneg.mpr hy)
      have h2 : Real.sqrt (1 + p ^ 2) ^ 2 = 1 + p ^ 2 :=
        Real.sq_sqrt (by positivity)
      have h3 : (p * Real.sqrt (R ^ 2 - y ^ 2) + y) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith [mul_pow (Real.sqrt (1 + p ^ 2)) R 2]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (1 + p ^ 2)) hR.le]

private lemma hasDerivAt_of_comp_eq {f g φ : ℝ → ℝ} {t c d : ℝ}
    (hf : HasDerivAt f c (φ t)) (hg : HasDerivAt g d t)
    (hc : c ≠ 0) (hφc : ContinuousAt φ t)
    (heq : ∀ᶠ s in nhds t, f (φ s) = g s)
    (hne : ∀ᶠ s in nhdsWithin t {t}ᶜ, φ s ≠ φ t) :
    HasDerivAt φ (d / c) t := by
  rw [hasDerivAt_iff_tendsto_slope] at hf hg ⊢
  have h1 : Filter.Tendsto (fun s => slope f (φ t) (φ s)) (nhdsWithin t {t}ᶜ) (nhds c) := by
    refine hf.comp ?_
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hφc.tendsto.mono_left nhdsWithin_le_nhds, hne⟩
  have hdiv : Filter.Tendsto (fun s => slope g t s / slope f (φ t) (φ s))
      (nhdsWithin t {t}ᶜ) (nhds (d / c)) := hg.div h1 hc
  refine hdiv.congr' ?_
  have heq' : ∀ᶠ s in nhdsWithin t {t}ᶜ, f (φ s) = g s :=
    heq.filter_mono nhdsWithin_le_nhds
  have hmem : ∀ᶠ s in nhdsWithin t {t}ᶜ, s ≠ t := self_mem_nhdsWithin
  have h0 : f (φ t) = g t := heq.self_of_nhds
  have hfnz : ∀ᶠ s in nhdsWithin t {t}ᶜ, slope f (φ t) (φ s) ≠ 0 :=
    h1.eventually_ne hc
  filter_upwards [heq', hne, hmem, hfnz] with s hs hφne hsne hsnz
  simp only [slope_def_field] at hsnz ⊢
  rw [hs, h0] at hsnz ⊢
  have hsub : φ s - φ t ≠ 0 := sub_ne_zero.mpr hφne
  have hgne : g s - g t ≠ 0 := fun h => hsnz (by rw [h, zero_div])
  have hsne' : s - t ≠ 0 := sub_ne_zero.mpr hsne
  field_simp

end OMA.P_mo_76697

theorem OMA.solution : type_of% @OMA.S_mo_76697.main := by
  intro B a h k hB ha ha1 hh hk w u u' hu hu' hdu hu_pos huB hvol
  have h1a2 : 0 < 1 - a ^ 2 := by nlinarith
  have hsqrt1a2 : 0 < Real.sqrt (1 - a ^ 2) := Real.sqrt_pos.mpr h1a2
  let R : ℝ := B / Real.sqrt (1 - a ^ 2)
  have hR : 0 < R := div_pos hB hsqrt1a2
  have hR2 : R ^ 2 = B ^ 2 / (1 - a ^ 2) := by
    simp only [R, div_pow, Real.sq_sqrt h1a2.le]
  have haR : a * R = a * B / Real.sqrt (1 - a ^ 2) := by
    simp only [R]; ring
  have hw_eq : ∀ t : ℝ, w t = Real.sqrt (R ^ 2 - t ^ 2) - a * R := by
    intro t
    show Real.sqrt (B ^ 2 / (1 - a ^ 2) - t ^ 2) - a * B / Real.sqrt (1 - a ^ 2) = _
    rw [hR2, haR]
  have hR2_sub_pos : ∀ t ∈ Set.Icc (0 : ℝ) B, 0 < R ^ 2 - t ^ 2 := by
    intro t ⟨ht0, htB⟩
    have hB2lt : B ^ 2 < R ^ 2 := by
      rw [hR2, lt_div_iff₀ h1a2]
      nlinarith [sq_pos_of_pos hB, sq_pos_of_pos ha]
    nlinarith
  have hw_pos : ∀ t ∈ Set.Ico (0 : ℝ) B, 0 < w t := by
    intro t ⟨ht0, htB⟩
    rw [hw_eq t, sub_pos]
    have hlt : (a * R) ^ 2 < R ^ 2 - t ^ 2 := by
      have : R ^ 2 - (a * R) ^ 2 = B ^ 2 := by
        rw [mul_pow, hR2]
        field_simp
      nlinarith
    exact Real.lt_sqrt_of_sq_lt hlt
  have hwB : w B = 0 := by
    rw [hw_eq B, sub_eq_zero]
    have hsq : R ^ 2 - B ^ 2 = (a * R) ^ 2 := by
      rw [mul_pow, hR2]
      field_simp
      ring
    rw [hsq, Real.sqrt_sq (mul_nonneg ha.le hR.le)]
  have hw_deriv : ∀ t ∈ Set.Icc (0 : ℝ) B,
      HasDerivAt w (-t / Real.sqrt (R ^ 2 - t ^ 2)) t := by
    intro t ht
    have h1 : HasDerivAt (fun x : ℝ => R ^ 2 - x ^ 2) (-(2 * t)) t := by
      have hsub := (hasDerivAt_pow 2 t).const_sub (R ^ 2)
      exact hsub.congr_deriv (by ring)
    have hsqrt_deriv : HasDerivAt Real.sqrt
        (1 / (2 * Real.sqrt (R ^ 2 - t ^ 2))) (R ^ 2 - t ^ 2) := by
      have hpos : 0 < R ^ 2 - t ^ 2 := hR2_sub_pos t ht
      have hpow : HasDerivAt (fun z : ℝ => z ^ 2) (2 * Real.sqrt (R ^ 2 - t ^ 2))
          (Real.sqrt (R ^ 2 - t ^ 2)) :=
        (hasDerivAt_pow 2 (Real.sqrt (R ^ 2 - t ^ 2))).congr_deriv (by ring)
      have hc : 2 * Real.sqrt (R ^ 2 - t ^ 2) ≠ 0 := by positivity
      refine OMA.P_mo_76697.hasDerivAt_of_comp_eq hpow (hasDerivAt_id (R ^ 2 - t ^ 2)) hc
        Real.continuous_sqrt.continuousAt ?_ ?_
      · filter_upwards [Ioi_mem_nhds hpos] with s hs
        exact Real.sq_sqrt hs.le
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hpos), self_mem_nhdsWithin]
          with s hs hst hcontra
        exact hst ((Real.sqrt_inj hs.le hpos.le).mp hcontra)
    have h2 : HasDerivAt (fun x : ℝ => Real.sqrt (R ^ 2 - x ^ 2) - a * R)
        ((1 / (2 * Real.sqrt (R ^ 2 - t ^ 2))) * (-(2 * t))) t :=
      (hsqrt_deriv.comp t h1).sub_const (a * R)
    have h3 : (1 / (2 * Real.sqrt (R ^ 2 - t ^ 2))) * (-(2 * t)) =
        -t / Real.sqrt (R ^ 2 - t ^ 2) := by
      have hne : Real.sqrt (R ^ 2 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hR2_sub_pos t ht)).ne'
      field_simp
    exact (h2.congr_deriv h3).congr_of_eventuallyEq (Filter.Eventually.of_forall hw_eq)
  have hw_cont : ContinuousOn w (Set.Icc 0 B) := fun t ht =>
    (hw_deriv t ht).continuousAt.continuousWithinAt
  have hdw_eq : ∀ t ∈ Set.Icc (0 : ℝ) B, deriv w t = -t / Real.sqrt (R ^ 2 - t ^ 2) :=
    fun t ht => (hw_deriv t ht).deriv
  -- Step 1: Exact energy of w: E(w) = ((h + k) / (k * R)) * V(w)
  have hEw : (∫ t in (0 : ℝ)..B,
      (Real.sqrt (1 + (deriv w t) ^ 2) - a) * w t ^ (k - 1) * t ^ (h - 1)) =
      ((h + k : ℝ) / ((k : ℝ) * R)) * (∫ t in (0 : ℝ)..B, w t ^ k * t ^ (h - 1)) := by
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) B,
        (Real.sqrt (1 + (deriv w t) ^ 2) - a) * w t ^ (k - 1) * t ^ (h - 1) =
        (1 / R) * (w t ^ k * t ^ (h - 1)) -
          (1 / R) * (t ^ h * (w t ^ (k - 1) * deriv w t)) := by
      intro t ht
      rw [hdw_eq t ht]
      have hpos : 0 < R ^ 2 - t ^ 2 := hR2_sub_pos t ht
      have hspos : 0 < Real.sqrt (R ^ 2 - t ^ 2) := Real.sqrt_pos.mpr hpos
      have hsq : 1 + (-t / Real.sqrt (R ^ 2 - t ^ 2)) ^ 2 = R ^ 2 / (R ^ 2 - t ^ 2) := by
        rw [div_pow, neg_sq, Real.sq_sqrt hpos.le]
        have hne : R ^ 2 - t ^ 2 ≠ 0 := hpos.ne'
        field_simp
        ring
      have hsqrt_eq : Real.sqrt (1 + (-t / Real.sqrt (R ^ 2 - t ^ 2)) ^ 2) =
          R / Real.sqrt (R ^ 2 - t ^ 2) := by
        rw [hsq, Real.sqrt_div (sq_nonneg R), Real.sqrt_sq hR.le]
      rw [hsqrt_eq]
      have hident : R / Real.sqrt (R ^ 2 - t ^ 2) - a =
          (w t - t * (-t / Real.sqrt (R ^ 2 - t ^ 2))) / R := by
        rw [hw_eq t]
        have hne1 : Real.sqrt (R ^ 2 - t ^ 2) ≠ 0 := hspos.ne'
        have hne2 : R ≠ 0 := hR.ne'
        have hsq2 : Real.sqrt (R ^ 2 - t ^ 2) * Real.sqrt (R ^ 2 - t ^ 2) = R ^ 2 - t ^ 2 :=
          Real.mul_self_sqrt hpos.le
        field_simp
        nlinarith
      rw [hident]
      have hk1 : w t * w t ^ (k - 1) = w t ^ k := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hh1 : t * t ^ (h - 1) = t ^ h := by
        rw [← pow_succ', Nat.sub_add_cancel hh]
      calc ((w t - t * (-t / Real.sqrt (R ^ 2 - t ^ 2))) / R) * w t ^ (k - 1) * t ^ (h - 1)
          = (1 / R) * ((w t * w t ^ (k - 1)) * t ^ (h - 1)) -
              (1 / R) * ((t * t ^ (h - 1)) * (w t ^ (k - 1) * (-t / Real.sqrt (R ^ 2 - t ^ 2)))) := by
            ring
        _ = (1 / R) * (w t ^ k * t ^ (h - 1)) -
              (1 / R) * (t ^ h * (w t ^ (k - 1) * (-t / Real.sqrt (R ^ 2 - t ^ 2)))) := by
            rw [hk1, hh1]
    have hftc : (∫ t in (0 : ℝ)..B,
        ((h : ℝ) * t ^ (h - 1) * w t ^ k +
          (k : ℝ) * t ^ h * (w t ^ (k - 1) * (-t / Real.sqrt (R ^ 2 - t ^ 2))))) = 0 := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) B,
          HasDerivAt (fun x : ℝ => x ^ h * w x ^ k)
            ((h : ℝ) * t ^ (h - 1) * w t ^ k +
              (k : ℝ) * t ^ h * (w t ^ (k - 1) * (-t / Real.sqrt (R ^ 2 - t ^ 2)))) t := by
        intro t ht
        rw [Set.uIcc_of_le hB.le] at ht
        have h1 : HasDerivAt (fun x : ℝ => x ^ h) ((h : ℝ) * t ^ (h - 1)) t := hasDerivAt_pow h t
        have h2 : HasDerivAt (fun x : ℝ => w x ^ k)
            ((k : ℝ) * w t ^ (k - 1) * (-t / Real.sqrt (R ^ 2 - t ^ 2))) t :=
          (hw_deriv t ht).pow k
        exact (h1.mul h2).congr_deriv (by ring)
      have hint : IntervalIntegrable (fun t : ℝ =>
          (h : ℝ) * t ^ (h - 1) * w t ^ k +
            (k : ℝ) * t ^ h * (w t ^ (k - 1) * (-t / Real.sqrt (R ^ 2 - t ^ 2))))
          MeasureTheory.volume 0 B := by
        refine ContinuousOn.intervalIntegrable_of_Icc hB.le ?_
        have hsq_cont : ContinuousOn (fun t : ℝ => Real.sqrt (R ^ 2 - t ^ 2)) (Set.Icc 0 B) :=
          ((continuousOn_const.sub (continuousOn_id.pow 2)).sqrt)
        have hdiv_cont : ContinuousOn (fun t : ℝ => -t / Real.sqrt (R ^ 2 - t ^ 2)) (Set.Icc 0 B) :=
          continuousOn_id.neg.div hsq_cont fun t ht => (Real.sqrt_pos.mpr (hR2_sub_pos t ht)).ne'
        exact ((continuousOn_const.mul (continuousOn_id.pow (h - 1))).mul (hw_cont.pow k)).add
          ((continuousOn_const.mul (continuousOn_id.pow h)).mul
            ((hw_cont.pow (k - 1)).mul hdiv_cont))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      simp [hwB, zero_pow (by omega : h ≠ 0), zero_pow (by omega : k ≠ 0)]
    have hV_int : IntervalIntegrable (fun t : ℝ => w t ^ k * t ^ (h - 1))
        MeasureTheory.volume 0 B :=
      ((hw_cont.pow k).mul (continuousOn_id.pow (h - 1))).intervalIntegrable_of_Icc hB.le
    have hD_int : IntervalIntegrable
        (fun t : ℝ => t ^ h * (w t ^ (k - 1) * (-t / Real.sqrt (R ^ 2 - t ^ 2))))
        MeasureTheory.volume 0 B := by
      refine ContinuousOn.intervalIntegrable_of_Icc hB.le ?_
      have hsq_cont : ContinuousOn (fun t : ℝ => Real.sqrt (R ^ 2 - t ^ 2)) (Set.Icc 0 B) :=
        ((continuousOn_const.sub (continuousOn_id.pow 2)).sqrt)
      have hdiv_cont : ContinuousOn (fun t : ℝ => -t / Real.sqrt (R ^ 2 - t ^ 2)) (Set.Icc 0 B) :=
        continuousOn_id.neg.div hsq_cont fun t ht => (Real.sqrt_pos.mpr (hR2_sub_pos t ht)).ne'
      exact (continuousOn_id.pow h).mul ((hw_cont.pow (k - 1)).mul hdiv_cont)
    have hibp : (∫ t in (0 : ℝ)..B, t ^ h * (w t ^ (k - 1) * (-t / Real.sqrt (R ^ 2 - t ^ 2)))) =
        -((h : ℝ) / (k : ℝ)) * (∫ t in (0 : ℝ)..B, w t ^ k * t ^ (h - 1)) := by
      have hsplit : (∫ t in (0 : ℝ)..B,
          ((h : ℝ) * t ^ (h - 1) * w t ^ k +
            (k : ℝ) * t ^ h * (w t ^ (k - 1) * (-t / Real.sqrt (R ^ 2 - t ^ 2))))) =
          (h : ℝ) * (∫ t in (0 : ℝ)..B, w t ^ k * t ^ (h - 1)) +
          (k : ℝ) * (∫ t in (0 : ℝ)..B, t ^ h * (w t ^ (k - 1) * (-t / Real.sqrt (R ^ 2 - t ^ 2)))) := by
        have h1 : (fun t : ℝ => (h : ℝ) * t ^ (h - 1) * w t ^ k) =
            (fun t : ℝ => (h : ℝ) * (w t ^ k * t ^ (h - 1))) := by ext t; ring
        have h2 : (fun t : ℝ => (k : ℝ) * t ^ h * (w t ^ (k - 1) * (-t / Real.sqrt (R ^ 2 - t ^ 2)))) =
            (fun t : ℝ => (k : ℝ) * (t ^ h * (w t ^ (k - 1) * (-t / Real.sqrt (R ^ 2 - t ^ 2))))) := by
          ext t; ring
        rw [intervalIntegral.integral_add (by rw [h1]; exact hV_int.const_mul _)
          (by rw [h2]; exact hD_int.const_mul _),
          h1, h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [hsplit] at hftc
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmul : (k : ℝ) *
          (∫ t in (0 : ℝ)..B, t ^ h * (w t ^ (k - 1) * (-t / Real.sqrt (R ^ 2 - t ^ 2)))) =
          -(h : ℝ) * (∫ t in (0 : ℝ)..B, w t ^ k * t ^ (h - 1)) := by linarith
      calc (∫ t in (0 : ℝ)..B, t ^ h * (w t ^ (k - 1) * (-t / Real.sqrt (R ^ 2 - t ^ 2))))
          = ((k : ℝ) * (∫ t in (0 : ℝ)..B, t ^ h * (w t ^ (k - 1) * (-t / Real.sqrt (R ^ 2 - t ^ 2))))) / (k : ℝ) := by
            rw [mul_div_cancel_left₀ _ hk_ne]
        _ = (-(h : ℝ) * (∫ t in (0 : ℝ)..B, w t ^ k * t ^ (h - 1))) / (k : ℝ) := by rw [hmul]
        _ = -((h : ℝ) / (k : ℝ)) * (∫ t in (0 : ℝ)..B, w t ^ k * t ^ (h - 1)) := by ring
    have hcongr : (∫ t in (0 : ℝ)..B,
        (Real.sqrt (1 + (deriv w t) ^ 2) - a) * w t ^ (k - 1) * t ^ (h - 1)) =
        (∫ t in (0 : ℝ)..B,
          ((1 / R) * (w t ^ k * t ^ (h - 1)) -
            (1 / R) * (t ^ h * (w t ^ (k - 1) * (-t / Real.sqrt (R ^ 2 - t ^ 2)))))) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hB.le] at ht
      rw [hpt t ht, hdw_eq t ht]
    rw [hcongr, intervalIntegral.integral_sub (hV_int.const_mul _) (hD_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hibp]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hR_ne : R ≠ 0 := hR.ne'
    field_simp
    ring
  -- Step 2: Construct monotone transport φ : [0, B] → [0, B] with Fw (φ t) = Fu t
  let Fw : ℝ → ℝ := fun τ => ∫ s in (0 : ℝ)..τ, w s ^ k * s ^ (h - 1)
  let Fu : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, u s ^ k * s ^ (h - 1)
  have hVw_cont : ContinuousOn (fun s : ℝ => w s ^ k * s ^ (h - 1)) (Set.Icc 0 B) :=
    (hw_cont.pow k).mul (continuousOn_id.pow (h - 1))
  have hVu_cont : ContinuousOn (fun s : ℝ => u s ^ k * s ^ (h - 1)) (Set.Icc 0 B) :=
    (hu.pow k).mul (continuousOn_id.pow (h - 1))
  have hFw_int : ∀ τ ∈ Set.Icc (0 : ℝ) B,
      IntervalIntegrable (fun s : ℝ => w s ^ k * s ^ (h - 1)) MeasureTheory.volume 0 τ :=
    fun τ hτ => (hVw_cont.mono (Set.Icc_subset_Icc_right hτ.2)).intervalIntegrable_of_Icc hτ.1
  have hFu_int : ∀ t ∈ Set.Icc (0 : ℝ) B,
      IntervalIntegrable (fun s : ℝ => u s ^ k * s ^ (h - 1)) MeasureTheory.volume 0 t :=
    fun t ht => (hVu_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hFw_deriv : ∀ τ ∈ Set.Ioo (0 : ℝ) B, HasDerivAt Fw (w τ ^ k * τ ^ (h - 1)) τ := by
    intro τ hτ
    have hint : IntervalIntegrable (fun s : ℝ => w s ^ k * s ^ (h - 1))
        MeasureTheory.volume 0 B := hFw_int B ⟨hB.le, le_rfl⟩
    refine intervalIntegral.integral_hasDerivAt_right
      (hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hτ.1.le hτ.2.le))) ?_ ?_
    · exact (hVw_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter
        isOpen_Ioo τ hτ
    · exact hVw_cont.continuousAt (Icc_mem_nhds hτ.1 hτ.2)
  have hFu_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) B, HasDerivAt Fu (u t ^ k * t ^ (h - 1)) t := by
    intro t ht
    have hint : IntervalIntegrable (fun s : ℝ => u s ^ k * s ^ (h - 1))
        MeasureTheory.volume 0 B := hFu_int B ⟨hB.le, le_rfl⟩
    refine intervalIntegral.integral_hasDerivAt_right
      (hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht.1.le ht.2.le))) ?_ ?_
    · exact (hVu_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter
        isOpen_Ioo t ht
    · exact hVu_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hFw_cont : ContinuousOn Fw (Set.Icc 0 B) := by
    have h := intervalIntegral.continuousOn_primitive_interval
      (by rw [Set.uIcc_of_le hB.le]; exact hVw_cont.integrableOn_Icc :
        MeasureTheory.IntegrableOn (fun s : ℝ => w s ^ k * s ^ (h - 1)) (Set.uIcc 0 B)
          MeasureTheory.volume)
    rwa [Set.uIcc_of_le hB.le] at h
  have hFu_cont : ContinuousOn Fu (Set.Icc 0 B) := by
    have h := intervalIntegral.continuousOn_primitive_interval
      (by rw [Set.uIcc_of_le hB.le]; exact hVu_cont.integrableOn_Icc :
        MeasureTheory.IntegrableOn (fun s : ℝ => u s ^ k * s ^ (h - 1)) (Set.uIcc 0 B)
          MeasureTheory.volume)
    rwa [Set.uIcc_of_le hB.le] at h
  have hFw_smono : StrictMonoOn Fw (Set.Icc 0 B) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 B) hFw_cont fun τ hτ => ?_
    rw [interior_Icc] at hτ
    rw [(hFw_deriv τ hτ).deriv]
    exact mul_pos (pow_pos (hw_pos τ ⟨hτ.1.le, hτ.2⟩) k) (pow_pos hτ.1 (h - 1))
  have hFu_smono : StrictMonoOn Fu (Set.Icc 0 B) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 B) hFu_cont fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hFu_deriv t ht).deriv]
    exact mul_pos (pow_pos (hu_pos t ⟨ht.1.le, ht.2⟩) k) (pow_pos ht.1 (h - 1))
  have hFw0 : Fw 0 = 0 := intervalIntegral.integral_same
  have hFu0 : Fu 0 = 0 := intervalIntegral.integral_same
  have hFB : Fu B = Fw B := hvol
  have hex_φ : ∀ t ∈ Set.Icc (0 : ℝ) B, ∃ τ ∈ Set.Icc (0 : ℝ) B, Fw τ = Fu t := by
    intro t ht
    have hmem : Fu t ∈ Set.Icc (Fw 0) (Fw B) := by
      rw [hFw0, ← hFB, ← hFu0]
      exact ⟨hFu_smono.monotoneOn ⟨le_rfl, hB.le⟩ ht ht.1,
        hFu_smono.monotoneOn ht ⟨hB.le, le_rfl⟩ ht.2⟩
    exact intermediate_value_Icc hB.le hFw_cont hmem
  classical
  let φ : ℝ → ℝ := fun t =>
    if ht : t ∈ Set.Icc (0 : ℝ) B then Classical.choose (hex_φ t ht) else 0
  have hφ_mem : ∀ t ∈ Set.Icc (0 : ℝ) B, φ t ∈ Set.Icc (0 : ℝ) B := fun t ht => by
    simp only [φ, dif_pos ht]
    exact (Classical.choose_spec (hex_φ t ht)).1
  have hφ_eq : ∀ t ∈ Set.Icc (0 : ℝ) B, Fw (φ t) = Fu t := fun t ht => by
    simp only [φ, dif_pos ht]
    exact (Classical.choose_spec (hex_φ t ht)).2
  have hφ0 : φ 0 = 0 :=
    hFw_smono.injOn (hφ_mem 0 ⟨le_rfl, hB.le⟩) ⟨le_rfl, hB.le⟩ (by rw [hφ_eq 0 ⟨le_rfl, hB.le⟩, hFu0, hFw0])
  have hφB : φ B = B :=
    hFw_smono.injOn (hφ_mem B ⟨hB.le, le_rfl⟩) ⟨hB.le, le_rfl⟩ (by rw [hφ_eq B ⟨hB.le, le_rfl⟩, hFB])
  have hφ_smono : StrictMonoOn φ (Set.Icc 0 B) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    have hltF : Fw (φ t₁) < Fw (φ t₂) := by
      rw [hφ_eq t₁ ht₁, hφ_eq t₂ ht₂]
      exact hFu_smono ht₁ ht₂ hlt
    by_contra hge
    exact hltF.not_ge (hFw_smono.monotoneOn (hφ_mem t₂ ht₂) (hφ_mem t₁ ht₁) (le_of_not_gt hge))
  have hφ_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) B, φ t ∈ Set.Ioo (0 : ℝ) B := fun t ht =>
    ⟨hφ0 ▸ hφ_smono ⟨le_rfl, hB.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1,
     hφB ▸ hφ_smono ⟨ht.1.le, ht.2.le⟩ ⟨hB.le, le_rfl⟩ ht.2⟩
  have hφ_cont : ContinuousOn φ (Set.Icc 0 B) := by
    have hex_inv : ∀ y ∈ Set.Icc (0 : ℝ) (Fw B), ∃ τ ∈ Set.Icc (0 : ℝ) B, Fw τ = y := by
      intro y hy
      exact intermediate_value_Icc hB.le hFw_cont (by rw [hFw0]; exact hy)
    have hFw_mem : ∀ x : Set.Icc (0 : ℝ) B, Fw x.1 ∈ Set.Icc (0 : ℝ) (Fw B) := fun x =>
      ⟨le_trans (le_of_eq hFw0.symm) (hFw_smono.monotoneOn ⟨le_rfl, hB.le⟩ x.2 x.2.1),
       hFw_smono.monotoneOn x.2 ⟨hB.le, le_rfl⟩ x.2.2⟩
    let e : Set.Icc (0 : ℝ) B ≃ Set.Icc (0 : ℝ) (Fw B) :=
      { toFun := fun x => ⟨Fw x.1, hFw_mem x⟩
        invFun := fun y => ⟨Classical.choose (hex_inv y.1 y.2),
          (Classical.choose_spec (hex_inv y.1 y.2)).1⟩
        left_inv := fun x => by
          apply Subtype.ext
          dsimp only
          exact hFw_smono.injOn
            (Classical.choose_spec (hex_inv (Fw x.1) (hFw_mem x))).1 x.2
            (Classical.choose_spec (hex_inv (Fw x.1) (hFw_mem x))).2
        right_inv := fun y => by
          apply Subtype.ext
          dsimp only
          exact (Classical.choose_spec (hex_inv y.1 y.2)).2 }
    have he_cont : Continuous e := by
      refine Continuous.subtype_mk ?_ _
      exact hFw_cont.comp_continuous continuous_subtype_val fun x => x.2
    have hinv_cont : Continuous e.symm := he_cont.continuous_symm_of_equiv_compact_to_t2
    have hFu_mem : ∀ x : Set.Icc (0 : ℝ) B, Fu x.1 ∈ Set.Icc (0 : ℝ) (Fw B) := fun x =>
      ⟨le_trans (le_of_eq hFu0.symm) (hFu_smono.monotoneOn ⟨le_rfl, hB.le⟩ x.2 x.2.1),
       le_trans (hFu_smono.monotoneOn x.2 ⟨hB.le, le_rfl⟩ x.2.2) (le_of_eq hFB)⟩
    have hcomp : Continuous (fun x : Set.Icc (0 : ℝ) B => (e.symm ⟨Fu x.1, hFu_mem x⟩).1) :=
      continuous_subtype_val.comp (hinv_cont.comp
        (Continuous.subtype_mk (hFu_cont.comp_continuous continuous_subtype_val fun x => x.2) hFu_mem))
    rw [continuousOn_iff_continuous_domRestrict]
    refine hcomp.congr fun x => ?_
    dsimp only [e, Equiv.coe_fn_symm_mk, Set.domRestrict_apply]
    exact hFw_smono.injOn
      (Classical.choose_spec (hex_inv (Fu x.1) (hFu_mem x))).1
      (hφ_mem x.1 x.2)
      (by rw [(Classical.choose_spec (hex_inv (Fu x.1) (hFu_mem x))).2, hφ_eq x.1 x.2])
  let φ' : ℝ → ℝ := fun t => u t ^ k * t ^ (h - 1) / (w (φ t) ^ k * φ t ^ (h - 1))
  have hφ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) B, HasDerivAt φ (φ' t) t := by
    intro t ht
    have hφt := hφ_Ioo t ht
    have hc : w (φ t) ^ k * φ t ^ (h - 1) ≠ 0 :=
      (mul_pos (pow_pos (hw_pos (φ t) ⟨hφt.1.le, hφt.2⟩) k) (pow_pos hφt.1 (h - 1))).ne'
    refine OMA.P_mo_76697.hasDerivAt_of_comp_eq (hFw_deriv (φ t) hφt) (hFu_deriv t ht) hc
      (hφ_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)) ?_ ?_
    · filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      exact hφ_eq s hs
    · have hmem : Set.Icc (0 : ℝ) B ∈ nhdsWithin t {t}ᶜ :=
        nhdsWithin_le_nhds (Icc_mem_nhds ht.1 ht.2)
      filter_upwards [hmem, self_mem_nhdsWithin] with s hs hst hcontra
      exact hst (hφ_smono.injOn hs ⟨ht.1.le, ht.2.le⟩ hcontra)
  -- Step 3: Integrate on [ε, B - ε] and pass to the limit ε → 0⁺
  let G : ℝ → ℝ := fun t => φ t * t ^ (h - 1) * u t ^ k / ((k : ℝ) * R)
  have hG_cont : ContinuousOn G (Set.Icc 0 B) :=
    (((hφ_cont.mul (continuousOn_id.pow (h - 1))).mul (hu.pow k)).div_const _)
  have hG0 : G 0 = 0 := by simp [G, hφ0]
  have hGB : G B = 0 := by simp [G, huB, zero_pow (by omega : k ≠ 0)]
  have hEu_cont : ContinuousOn (fun t : ℝ =>
      (Real.sqrt (1 + (u' t) ^ 2) - a) * u t ^ (k - 1) * t ^ (h - 1)) (Set.Icc 0 B) :=
    ((((continuousOn_const.add (hu'.pow 2)).sqrt).sub continuousOn_const).mul
      (hu.pow (k - 1))).mul (continuousOn_id.pow (h - 1))
  have hI_eps : ∀ ε : ℝ, 0 < ε → ε < B / 2 →
      ((h + k : ℝ) / ((k : ℝ) * R)) * (∫ t in ε..(B - ε), u t ^ k * t ^ (h - 1)) ≤
        (∫ t in ε..(B - ε),
          (Real.sqrt (1 + (u' t) ^ 2) - a) * u t ^ (k - 1) * t ^ (h - 1)) +
        (G (B - ε) - G ε) := by
    intro ε hε hεB
    have hle : ε ≤ B - ε := by linarith
    have hsub : Set.Icc ε (B - ε) ⊆ Set.Ioo 0 B := fun t ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩
    let G' : ℝ → ℝ := fun t =>
      ((φ' t * t ^ (h - 1) + φ t * ((h - 1 : ℕ) : ℝ) * t ^ (h - 2)) * u t ^ k +
        φ t * t ^ (h - 1) * ((k : ℝ) * u t ^ (k - 1) * u' t)) / ((k : ℝ) * R)
    have hG_deriv : ∀ t ∈ Set.uIcc ε (B - ε), HasDerivAt G (G' t) t := by
      intro t ht
      rw [Set.uIcc_of_le hle] at ht
      have ht' := hsub ht
      have h1 : HasDerivAt (fun x : ℝ => φ x * x ^ (h - 1))
          (φ' t * t ^ (h - 1) + φ t * (((h - 1 : ℕ) : ℝ) * t ^ (h - 1 - 1))) t :=
        (hφ_deriv t ht').mul (hasDerivAt_pow (h - 1) t)
      have h2 : HasDerivAt (fun x : ℝ => u x ^ k) ((k : ℝ) * u t ^ (k - 1) * u' t) t :=
        (hdu t ht').pow k
      exact ((h1.mul h2).div_const ((k : ℝ) * R)).congr_deriv (by simp only [G', Nat.sub_sub]; ring)
    have hφ'_cont : ContinuousOn φ' (Set.Icc ε (B - ε)) := by
      refine ((hu.mono (fun t ht => ⟨(hsub ht).1.le, (hsub ht).2.le⟩) |>.pow k).mul
        (continuousOn_id.pow (h - 1))).div ?_ ?_
      · exact ((hw_cont.comp hφ_cont (fun t ht => hφ_mem t ht) |>.mono
          (fun t ht => ⟨(hsub ht).1.le, (hsub ht).2.le⟩) |>.pow k).mul
          ((hφ_cont.mono (fun t ht => ⟨(hsub ht).1.le, (hsub ht).2.le⟩)).pow (h - 1)))
      · intro t ht
        have hφt := hφ_Ioo t (hsub ht)
        exact (mul_pos (pow_pos (hw_pos (φ t) ⟨hφt.1.le, hφt.2⟩) k) (pow_pos hφt.1 (h - 1))).ne'
    have hG'_cont : ContinuousOn G' (Set.Icc ε (B - ε)) := by
      have hIcc : Set.Icc ε (B - ε) ⊆ Set.Icc 0 B := fun t ht => ⟨(hsub ht).1.le, (hsub ht).2.le⟩
      exact (((hφ'_cont.mul (continuousOn_id.pow (h - 1))).add
        (((hφ_cont.mono hIcc).mul continuousOn_const).mul (continuousOn_id.pow (h - 2)))).mul
        ((hu.mono hIcc).pow k) |>.add
        (((hφ_cont.mono hIcc).mul (continuousOn_id.pow (h - 1))).mul
          ((continuousOn_const.mul ((hu.mono hIcc).pow (k - 1))).mul (hu'.mono hIcc)))).div_const _
    have hFTC : (∫ t in ε..(B - ε), G' t) = G (B - ε) - G ε :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hG'_cont.intervalIntegrable_of_Icc hle)
    have hpt : ∀ t ∈ Set.Icc ε (B - ε),
        ((h + k : ℝ) / ((k : ℝ) * R)) * (u t ^ k * t ^ (h - 1)) ≤
          (Real.sqrt (1 + (u' t) ^ 2) - a) * u t ^ (k - 1) * t ^ (h - 1) + G' t := by
      intro t ht
      have ht' := hsub ht
      have hφt := hφ_Ioo t ht'
      have hu_p : 0 < u t := hu_pos t ⟨ht'.1.le, ht'.2⟩
      have hw_p : 0 < w (φ t) := hw_pos (φ t) ⟨hφt.1.le, hφt.2⟩
      have hφ_p : 0 < φ t := hφt.1
      have ht_p : 0 < t := ht'.1
      have hcs : (w (φ t) - φ t * u' t) / R ≤ Real.sqrt (1 + (u' t) ^ 2) - a := by
        have hsq : φ t ^ 2 ≤ R ^ 2 := by
          have := hR2_sub_pos (φ t) ⟨hφt.1.le, hφt.2.le⟩
          linarith
        have h1 := OMA.P_mo_76697.cauchy_schwarz_cap hR hsq (p := u' t)
        rw [hw_eq (φ t)]
        have hR_ne : R ≠ 0 := hR.ne'
        have : (Real.sqrt (R ^ 2 - φ t ^ 2) - a * R - φ t * u' t) / R =
            (Real.sqrt (R ^ 2 - φ t ^ 2) - φ t * u' t) / R - a := by
          field_simp
          ring
        linarith
      have hfac : 0 ≤ u t ^ (k - 1) * t ^ (h - 1) := by positivity
      have h1 := mul_le_mul_of_nonneg_right hcs hfac
      have hφ'_p : 0 < φ' t := div_pos (mul_pos (pow_pos hu_p k) (pow_pos ht_p (h - 1)))
        (mul_pos (pow_pos hw_p k) (pow_pos hφ_p (h - 1)))
      have hprod : (w (φ t) / u t) ^ k * φ' t * (φ t / t) ^ (h - 1) = 1 := by
        simp only [φ', div_pow]
        have hu_ne : u t ^ k ≠ 0 := (pow_pos hu_p k).ne'
        have hw_ne : w (φ t) ^ k ≠ 0 := (pow_pos hw_p k).ne'
        have ht_ne : t ^ (h - 1) ≠ 0 := (pow_pos ht_p (h - 1)).ne'
        have hφ_ne : φ t ^ (h - 1) ≠ 0 := (pow_pos hφ_p (h - 1)).ne'
        field_simp
      have hamgm := OMA.P_mo_76697.weighted_am_gm h k hh
        (div_pos hw_p hu_p) hφ'_p (div_pos hφ_p ht_p) hprod
      have hscale : 0 < u t ^ k * t ^ (h - 1) / ((k : ℝ) * R) := by
        have hk_p : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
        positivity
      have h2 := mul_le_mul_of_nonneg_right hamgm hscale.le
      have hrhs : ((k : ℝ) * (w (φ t) / u t) + φ' t + ((h - 1 : ℕ) : ℝ) * (φ t / t)) *
          (u t ^ k * t ^ (h - 1) / ((k : ℝ) * R)) =
          (w (φ t) - φ t * u' t) / R * (u t ^ (k - 1) * t ^ (h - 1)) + G' t := by
        simp only [G']
        have hk1 : u t ^ k = u t * u t ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hR_ne : R ≠ 0 := hR.ne'
        have hu_ne : u t ≠ 0 := hu_p.ne'
        have ht_ne : t ≠ 0 := ht_p.ne'
        by_cases hh1 : h = 1
        · subst hh1
          simp only [Nat.sub_self, pow_zero, Nat.cast_zero, zero_mul, add_zero, mul_one]
          rw [hk1]
          field_simp
          ring
        · have hh2 : t ^ (h - 1) = t * t ^ (h - 2) := by
            rw [← pow_succ', show h - 2 + 1 = h - 1 by omega]
          rw [hk1, hh2]
          field_simp
          ring
      have hlhs : (h + k : ℝ) * (u t ^ k * t ^ (h - 1) / ((k : ℝ) * R)) =
          ((h + k : ℝ) / ((k : ℝ) * R)) * (u t ^ k * t ^ (h - 1)) := by ring
      linarith
    have hIcc : Set.Icc ε (B - ε) ⊆ Set.Icc 0 B := fun t ht => ⟨(hsub ht).1.le, (hsub ht).2.le⟩
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hle
      (((hVu_cont.mono hIcc).const_mul ((h + k : ℝ) / ((k : ℝ) * R))).intervalIntegrable_of_Icc hle)
      (((hEu_cont.mono hIcc).add hG'_cont).intervalIntegrable_of_Icc hle)
      hpt
    simp only [Pi.add_apply] at hmono
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hEu_cont.mono hIcc).intervalIntegrable_of_Icc hle)
        (hG'_cont.intervalIntegrable_of_Icc hle), hFTC] at hmono
    exact hmono
  -- Step 4: Take limit ε → 0⁺
  have hlim_sub : Filter.Tendsto (fun ε : ℝ => B - ε) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin B (Set.Icc 0 B)) := by
    rw [tendsto_nhdsWithin_iff]
    have hsub0 : Filter.Tendsto (fun ε : ℝ => B - ε) (nhds (0 : ℝ)) (nhds (B - 0)) :=
      tendsto_const_nhds.sub Filter.tendsto_id
    rw [sub_zero] at hsub0
    refine ⟨hsub0.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hB] with ε hε
    exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
  have hlim_id : Filter.Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Icc 0 B)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨Filter.tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hB] with ε hε
    exact ⟨hε.1.le, hε.2.le⟩
  have hlim_G : Filter.Tendsto (fun ε : ℝ => G (B - ε) - G ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [hGB, hG0] using
      ((hG_cont B ⟨hB.le, le_rfl⟩).tendsto.comp hlim_sub).sub
        ((hG_cont 0 ⟨le_rfl, hB.le⟩).tendsto.comp hlim_id)
  have hlim_int : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Icc 0 B) →
      Filter.Tendsto (fun ε : ℝ => ∫ t in ε..(B - ε), f t) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∫ t in (0 : ℝ)..B, f t)) := by
    intro f hfc
    let F : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, f t
    have hf : IntervalIntegrable f MeasureTheory.volume 0 B := hfc.intervalIntegrable_of_Icc hB.le
    have hFc : ContinuousOn F (Set.Icc 0 B) := by
      have h := intervalIntegral.continuousOn_primitive_interval
        (by rw [Set.uIcc_of_le hB.le]; exact hfc.integrableOn_Icc :
          MeasureTheory.IntegrableOn f (Set.uIcc 0 B) MeasureTheory.volume)
      rwa [Set.uIcc_of_le hB.le] at h
    have hF0 : F 0 = 0 := intervalIntegral.integral_same
    have h1 : Filter.Tendsto (fun ε : ℝ => F (B - ε) - F ε) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (F B - F 0)) :=
      ((hFc B ⟨hB.le, le_rfl⟩).tendsto.comp hlim_sub).sub
        ((hFc 0 ⟨le_rfl, hB.le⟩).tendsto.comp hlim_id)
    rw [hF0, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hB)] with ε hε
    have hεB : ε ≤ B := by linarith [hε.2]
    have hBε : B - ε ∈ Set.Icc 0 B := ⟨by linarith [hε.2], by linarith [hε.1]⟩
    have h1i : IntervalIntegrable f MeasureTheory.volume 0 ε :=
      hf.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hε.1.le hεB))
    have h2i : IntervalIntegrable f MeasureTheory.volume ε (B - ε) :=
      hf.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hε.1.le hεB)
        (Set.mem_uIcc_of_le hBε.1 hBε.2))
    linarith [intervalIntegral.integral_add_adjacent_intervals h1i h2i]
  have hlim_L : Filter.Tendsto
      (fun ε : ℝ => ((h + k : ℝ) / ((k : ℝ) * R)) * (∫ t in ε..(B - ε), u t ^ k * t ^ (h - 1)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (((h + k : ℝ) / ((k : ℝ) * R)) * (∫ t in (0 : ℝ)..B, u t ^ k * t ^ (h - 1)))) :=
    (hlim_int hVu_cont).const_mul _
  have hlim_R : Filter.Tendsto
      (fun ε : ℝ =>
        (∫ t in ε..(B - ε), (Real.sqrt (1 + (u' t) ^ 2) - a) * u t ^ (k - 1) * t ^ (h - 1)) +
        (G (B - ε) - G ε))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((∫ t in (0 : ℝ)..B,
        (Real.sqrt (1 + (u' t) ^ 2) - a) * u t ^ (k - 1) * t ^ (h - 1)) + 0)) :=
    (hlim_int hEu_cont).add hlim_G
  have hfinal : ((h + k : ℝ) / ((k : ℝ) * R)) * (∫ t in (0 : ℝ)..B, u t ^ k * t ^ (h - 1)) ≤
      (∫ t in (0 : ℝ)..B,
        (Real.sqrt (1 + (u' t) ^ 2) - a) * u t ^ (k - 1) * t ^ (h - 1)) := by
    have hle_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ((h + k : ℝ) / ((k : ℝ) * R)) * (∫ t in ε..(B - ε), u t ^ k * t ^ (h - 1)) ≤
        (∫ t in ε..(B - ε), (Real.sqrt (1 + (u' t) ^ 2) - a) * u t ^ (k - 1) * t ^ (h - 1)) +
        (G (B - ε) - G ε) := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hB)] with ε hε
      exact hI_eps ε hε.1 hε.2
    simpa using le_of_tendsto_of_tendsto hlim_L hlim_R hle_ev
  rw [hEw, ← hvol]
  exact hfinal
