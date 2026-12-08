import OMAStatements.S_mo_222534

open MeasureTheory
open OMA.S_mo_222534 (IsACWithDeriv energyW traceNormSq)

namespace MO222534Proof

private lemma integral_Ioc_rpow {p T : ℝ} (hp : -1 < p) (hT : 0 < T) :
    ∫ t in Set.Ioc (0 : ℝ) T, t ^ p = T ^ (p + 1) / (p + 1) := by
  rw [← intervalIntegral.integral_of_le hT.le, integral_rpow (Or.inl hp)]
  have hp1 : p + 1 ≠ 0 := by linarith
  rw [Real.zero_rpow hp1, sub_zero]

private lemma integrableOn_Ioc_rpow {p T : ℝ} (hp : -1 < p) :
    IntegrableOn (fun t : ℝ => t ^ p) (Set.Ioc 0 T) volume :=
  (intervalIntegral.intervalIntegrable_rpow' hp).1

private lemma integral_norm_sq_le {s t Jv : ℝ} (hs2 : s < 1 / 2) (ht : 0 < t)
    {v : ℝ → ℂ} (hv_int : IntervalIntegrable v volume 0 t)
    (hv_w : IntegrableOn (fun r : ℝ => r ^ (2 * s) * ‖v r‖ ^ 2) (Set.Ioi 0) volume)
    (hJv : ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * s) * ‖v r‖ ^ 2 = Jv) :
    (∫ r in Set.Ioc (0 : ℝ) t, ‖v r‖) ^ 2 ≤ (t ^ (1 - 2 * s) / (1 - 2 * s)) * Jv := by
  set A : ℝ := ∫ r in Set.Ioc (0 : ℝ) t, ‖v r‖
  set P : ℝ := t ^ (1 - 2 * s) / (1 - 2 * s)
  have h1ms : 0 < 1 - 2 * s := by linarith
  have hP : 0 < P := div_pos (Real.rpow_pos_of_pos ht _) h1ms
  have hA_nonneg : 0 ≤ A :=
    setIntegral_nonneg measurableSet_Ioc (fun _ _ => norm_nonneg _)
  have hJv_nonneg : 0 ≤ Jv :=
    hJv ▸ setIntegral_nonneg measurableSet_Ioi
      (fun r hr => mul_nonneg (Real.rpow_nonneg hr.le _) (sq_nonneg _))
  have hbound : ∀ c : ℝ, 0 < c → 2 * c * A ≤ c ^ 2 * P + Jv := by
    intro c hc
    have hpt : ∀ r ∈ Set.Ioc (0 : ℝ) t,
        2 * c * ‖v r‖ ≤ c ^ 2 * r ^ (-2 * s) + r ^ (2 * s) * ‖v r‖ ^ 2 := by
      intro r hr
      have hr0 : 0 < r := hr.1
      have hsq : 0 ≤ (c * r ^ (-s) - r ^ s * ‖v r‖) ^ 2 := sq_nonneg _
      have h1 : (r ^ (-s)) ^ 2 = r ^ (-2 * s) := by
        rw [sq, ← Real.rpow_add hr0]
        congr 1
        ring
      have h2 : (r ^ s) ^ 2 = r ^ (2 * s) := by
        rw [sq, ← Real.rpow_add hr0]
        congr 1
        ring
      have h3 : r ^ (-s) * r ^ s = 1 := by
        rw [← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero]
      have hexp : (c * r ^ (-s) - r ^ s * ‖v r‖) ^ 2 =
          c ^ 2 * r ^ (-2 * s) - 2 * c * ‖v r‖ + r ^ (2 * s) * ‖v r‖ ^ 2 := by
        calc (c * r ^ (-s) - r ^ s * ‖v r‖) ^ 2
            = c ^ 2 * (r ^ (-s)) ^ 2 - 2 * c * (r ^ (-s) * r ^ s) * ‖v r‖ +
                (r ^ s) ^ 2 * ‖v r‖ ^ 2 := by ring
          _ = c ^ 2 * r ^ (-2 * s) - 2 * c * ‖v r‖ + r ^ (2 * s) * ‖v r‖ ^ 2 := by
                rw [h1, h2, h3]; ring
      linarith
    have hInt1 : IntegrableOn (fun r : ℝ => 2 * c * ‖v r‖) (Set.Ioc 0 t) volume :=
      (hv_int.norm.1).const_mul (2 * c)
    have hInt2 : IntegrableOn (fun r : ℝ => c ^ 2 * r ^ (-2 * s)) (Set.Ioc 0 t) volume :=
      (integrableOn_Ioc_rpow (by linarith)).const_mul (c ^ 2)
    have hInt3 : IntegrableOn (fun r : ℝ => r ^ (2 * s) * ‖v r‖ ^ 2) (Set.Ioc 0 t) volume :=
      hv_w.mono_set Set.Ioc_subset_Ioi_self
    have hmono := setIntegral_mono_on hInt1 (hInt2.add hInt3) measurableSet_Ioc hpt
    dsimp only [Pi.add_apply] at hmono
    rw [integral_const_mul, integral_add hInt2 hInt3, integral_const_mul] at hmono
    have hPeq : ∫ r in Set.Ioc (0 : ℝ) t, r ^ (-2 * s) = P := by
      rw [integral_Ioc_rpow (by linarith) ht]
      have : -2 * s + 1 = 1 - 2 * s := by ring
      rw [this]
    have hJle : ∫ r in Set.Ioc (0 : ℝ) t, r ^ (2 * s) * ‖v r‖ ^ 2 ≤ Jv := by
      rw [← hJv]
      refine setIntegral_mono_set hv_w ?_ (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact mul_nonneg (Real.rpow_nonneg hr.le _) (sq_nonneg _)
    rw [hPeq] at hmono
    linarith
  by_cases hA0 : A = 0
  · rw [hA0, zero_pow (by norm_num)]
    exact mul_nonneg hP.le hJv_nonneg
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
    have hstep := hbound (A / P) (div_pos hA_pos hP)
    have hmul := mul_le_mul_of_nonneg_right hstep hP.le
    have h1 : 2 * (A / P) * A * P = 2 * A ^ 2 := by
      field_simp [hP.ne']
    have h2 : ((A / P) ^ 2 * P + Jv) * P = A ^ 2 + P * Jv := by
      field_simp [hP.ne']
    linarith

private lemma trace_bound_T {s T Ju Jv : ℝ} (hs1 : -(1 / 2 : ℝ) < s) (hs2 : s < 1 / 2)
    (hT : 0 < T) {u v : ℝ → ℂ}
    (hac : ∀ b : ℝ, 0 ≤ b →
      IntervalIntegrable v volume 0 b ∧ u b = u 0 + ∫ r in (0 : ℝ)..b, v r)
    (hu_w : IntegrableOn (fun t : ℝ => t ^ (2 * s) * ‖u t‖ ^ 2) (Set.Ioi 0) volume)
    (hv_w : IntegrableOn (fun t : ℝ => t ^ (2 * s) * ‖v t‖ ^ 2) (Set.Ioi 0) volume)
    (hJu : ∫ t in Set.Ioi (0 : ℝ), t ^ (2 * s) * ‖u t‖ ^ 2 = Ju)
    (hJv : ∫ t in Set.Ioi (0 : ℝ), t ^ (2 * s) * ‖v t‖ ^ 2 = Jv) :
    ‖u 0‖ ^ 2 ≤
      (2 * (1 + 2 * s) / T ^ (1 + 2 * s)) * Ju +
      ((1 + 2 * s) / (1 - 2 * s)) * T ^ (1 - 2 * s) * Jv := by
  have h1ps : 0 < 1 + 2 * s := by linarith
  have h1ms : 0 < 1 - 2 * s := by linarith
  have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) T,
      t ^ (2 * s) * ‖u 0‖ ^ 2 ≤
        2 * (t ^ (2 * s) * ‖u t‖ ^ 2) + (2 / (1 - 2 * s) * Jv) * t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    obtain ⟨hv_int, hu_eq⟩ := hac t ht0.le
    have hu0_eq : u 0 = u t - ∫ r in (0 : ℝ)..t, v r := by
      rw [hu_eq]
      abel
    have hnorm1 : ‖u 0‖ ≤ ‖u t‖ + ‖∫ r in (0 : ℝ)..t, v r‖ := by
      rw [hu0_eq]
      exact norm_sub_le _ _
    have hnorm2 : ‖∫ r in (0 : ℝ)..t, v r‖ ≤ ∫ r in Set.Ioc (0 : ℝ) t, ‖v r‖ := by
      rw [intervalIntegral.integral_of_le ht0.le]
      exact norm_integral_le_integral_norm _
    set A : ℝ := ∫ r in Set.Ioc (0 : ℝ) t, ‖v r‖
    have hA_sq : A ^ 2 ≤ (t ^ (1 - 2 * s) / (1 - 2 * s)) * Jv :=
      integral_norm_sq_le hs2 ht0 hv_int hv_w hJv
    have hsq_u0 : ‖u 0‖ ^ 2 ≤ 2 * ‖u t‖ ^ 2 + 2 * A ^ 2 := by
      have h0 : 0 ≤ ‖u 0‖ := norm_nonneg _
      have h1 : ‖u 0‖ ≤ ‖u t‖ + A := by linarith
      nlinarith [sq_nonneg (‖u t‖ - A)]
    have hpow : t ^ (2 * s) * t ^ (1 - 2 * s) = t := by
      rw [← Real.rpow_add ht0]
      have : 2 * s + (1 - 2 * s) = 1 := by ring
      rw [this, Real.rpow_one]
    have htp : 0 ≤ t ^ (2 * s) := Real.rpow_nonneg ht0.le _
    calc t ^ (2 * s) * ‖u 0‖ ^ 2
        ≤ t ^ (2 * s) * (2 * ‖u t‖ ^ 2 + 2 * A ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_u0 htp
      _ ≤ t ^ (2 * s) * (2 * ‖u t‖ ^ 2 + 2 * ((t ^ (1 - 2 * s) / (1 - 2 * s)) * Jv)) :=
          mul_le_mul_of_nonneg_left (by linarith) htp
      _ = 2 * (t ^ (2 * s) * ‖u t‖ ^ 2) +
            (2 / (1 - 2 * s) * Jv) * (t ^ (2 * s) * t ^ (1 - 2 * s)) := by ring
      _ = 2 * (t ^ (2 * s) * ‖u t‖ ^ 2) + (2 / (1 - 2 * s) * Jv) * t := by rw [hpow]
  have hIntL : IntegrableOn (fun t : ℝ => t ^ (2 * s) * ‖u 0‖ ^ 2) (Set.Ioc 0 T) volume :=
    (integrableOn_Ioc_rpow (by linarith)).mul_const _
  have hIntR1 : IntegrableOn (fun t : ℝ => 2 * (t ^ (2 * s) * ‖u t‖ ^ 2)) (Set.Ioc 0 T) volume :=
    (hu_w.mono_set Set.Ioc_subset_Ioi_self).const_mul 2
  have hIntId : IntegrableOn (fun t : ℝ => t) (Set.Ioc 0 T) volume :=
    continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hIntR2 : IntegrableOn (fun t : ℝ => (2 / (1 - 2 * s) * Jv) * t) (Set.Ioc 0 T) volume :=
    hIntId.const_mul _
  have hmono := setIntegral_mono_on hIntL (hIntR1.add hIntR2) measurableSet_Ioc hpt
  dsimp only [Pi.add_apply] at hmono
  rw [integral_mul_const, integral_add hIntR1 hIntR2, integral_const_mul, integral_const_mul] at hmono
  have hL : ∫ t in Set.Ioc (0 : ℝ) T, t ^ (2 * s) = T ^ (1 + 2 * s) / (1 + 2 * s) := by
    rw [integral_Ioc_rpow (by linarith) hT]
    have : 2 * s + 1 = 1 + 2 * s := by ring
    rw [this]
  have hR2 : ∫ t in Set.Ioc (0 : ℝ) T, t = T ^ 2 / 2 := by
    rw [← intervalIntegral.integral_of_le hT.le, integral_id]
    ring
  have hR1 : ∫ t in Set.Ioc (0 : ℝ) T, t ^ (2 * s) * ‖u t‖ ^ 2 ≤ Ju := by
    rw [← hJu]
    refine setIntegral_mono_set hu_w ?_ (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (sq_nonneg _)
  rw [hL, hR2] at hmono
  have hcomb : (T ^ (1 + 2 * s) / (1 + 2 * s)) * ‖u 0‖ ^ 2 ≤
      2 * Ju + (T ^ 2 / (1 - 2 * s)) * Jv := by
    have : (2 / (1 - 2 * s) * Jv) * (T ^ 2 / 2) = (T ^ 2 / (1 - 2 * s)) * Jv := by ring
    linarith
  have hTa : 0 < T ^ (1 + 2 * s) := Real.rpow_pos_of_pos hT _
  have hfac : 0 < (1 + 2 * s) / T ^ (1 + 2 * s) := div_pos h1ps hTa
  have hmul := mul_le_mul_of_nonneg_left hcomb hfac.le
  have hLHS : (1 + 2 * s) / T ^ (1 + 2 * s) * ((T ^ (1 + 2 * s) / (1 + 2 * s)) * ‖u 0‖ ^ 2) =
      ‖u 0‖ ^ 2 := by
    field_simp [hTa.ne', h1ps.ne']
  have hTpow : T ^ 2 / T ^ (1 + 2 * s) = T ^ (1 - 2 * s) := by
    have h2 : T ^ (2 : ℕ) = T ^ (2 : ℝ) := (Real.rpow_natCast T 2).symm
    rw [h2, ← Real.rpow_sub hT]
    congr 1
    ring
  have hRHS : (1 + 2 * s) / T ^ (1 + 2 * s) * (2 * Ju + T ^ 2 / (1 - 2 * s) * Jv) =
      (2 * (1 + 2 * s) / T ^ (1 + 2 * s)) * Ju +
        ((1 + 2 * s) / (1 - 2 * s)) * T ^ (1 - 2 * s) * Jv := by
    rw [← hTpow]
    ring
  linarith

private lemma pointwise_trace_ineq {s lam : ℝ} (hs1 : -(1 / 2 : ℝ) < s) (hs2 : s < 1 / 2)
    (hlam : 0 ≤ lam) {u v : ℝ → ℂ} (hu : Measurable u) (hv : Measurable v)
    (hac : ∀ b : ℝ, 0 ≤ b →
      IntervalIntegrable v volume 0 b ∧ u b = u 0 + ∫ r in (0 : ℝ)..b, v r) :
    ENNReal.ofReal ((1 + lam ^ (1 - 2 * s)) * ‖u 0‖ ^ 2) ≤
      ENNReal.ofReal (2 * (1 + 2 * s) + 2 * (1 + 2 * s) / (1 - 2 * s)) *
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (2 * s) * ((1 + lam ^ 2) * ‖u t‖ ^ 2 + ‖v t‖ ^ 2)) := by
  set C1 : ℝ := 2 * (1 + 2 * s) + 2 * (1 + 2 * s) / (1 - 2 * s)
  set E : ENNReal := ∫⁻ t in Set.Ioi (0 : ℝ),
    ENNReal.ofReal (t ^ (2 * s) * ((1 + lam ^ 2) * ‖u t‖ ^ 2 + ‖v t‖ ^ 2))
  have h1ps : 0 < 1 + 2 * s := by linarith
  have h1ms : 0 < 1 - 2 * s := by linarith
  have hC1_pos : 0 < C1 := by positivity
  by_cases hE : E = ⊤
  · rw [hE, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC1_pos).ne']
    exact le_top
  · have hE_lt : E < ⊤ := lt_top_iff_ne_top.mpr hE
    have hfu_meas : Measurable (fun t : ℝ => t ^ (2 * s) * ‖u t‖ ^ 2) :=
      (measurable_id.pow_const _).mul ((hu.norm).pow_const 2)
    have hfv_meas : Measurable (fun t : ℝ => t ^ (2 * s) * ‖v t‖ ^ 2) :=
      (measurable_id.pow_const _).mul ((hv.norm).pow_const 2)
    have hu_w : IntegrableOn (fun t : ℝ => t ^ (2 * s) * ‖u t‖ ^ 2) (Set.Ioi 0) volume := by
      refine ⟨hfu_meas.aestronglyMeasurable, ?_⟩
      change ∫⁻ t in Set.Ioi (0 : ℝ), ‖t ^ (2 * s) * ‖u t‖ ^ 2‖ₑ < ⊤
      refine lt_of_le_of_lt ?_ hE_lt
      refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
      have hnn : 0 ≤ t ^ (2 * s) * ‖u t‖ ^ 2 :=
        mul_nonneg (Real.rpow_nonneg ht.le _) (sq_nonneg _)
      rw [Real.enorm_eq_ofReal hnn]
      apply ENNReal.ofReal_le_ofReal
      have htp : 0 ≤ t ^ (2 * s) := Real.rpow_nonneg ht.le _
      have hterm : 0 ≤ lam ^ 2 * ‖u t‖ ^ 2 + ‖v t‖ ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) htp
    have hv_w : IntegrableOn (fun t : ℝ => t ^ (2 * s) * ‖v t‖ ^ 2) (Set.Ioi 0) volume := by
      refine ⟨hfv_meas.aestronglyMeasurable, ?_⟩
      change ∫⁻ t in Set.Ioi (0 : ℝ), ‖t ^ (2 * s) * ‖v t‖ ^ 2‖ₑ < ⊤
      refine lt_of_le_of_lt ?_ hE_lt
      refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
      have hnn : 0 ≤ t ^ (2 * s) * ‖v t‖ ^ 2 :=
        mul_nonneg (Real.rpow_nonneg ht.le _) (sq_nonneg _)
      rw [Real.enorm_eq_ofReal hnn]
      apply ENNReal.ofReal_le_ofReal
      have htp : 0 ≤ t ^ (2 * s) := Real.rpow_nonneg ht.le _
      have hterm : 0 ≤ (1 + lam ^ 2) * ‖u t‖ ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) htp
    set Ju : ℝ := ∫ t in Set.Ioi (0 : ℝ), t ^ (2 * s) * ‖u t‖ ^ 2
    set Jv : ℝ := ∫ t in Set.Ioi (0 : ℝ), t ^ (2 * s) * ‖v t‖ ^ 2
    have hJu_nn : 0 ≤ Ju := setIntegral_nonneg measurableSet_Ioi
      (fun t ht => mul_nonneg (Real.rpow_nonneg ht.le _) (sq_nonneg _))
    have hJv_nn : 0 ≤ Jv := setIntegral_nonneg measurableSet_Ioi
      (fun t ht => mul_nonneg (Real.rpow_nonneg ht.le _) (sq_nonneg _))
    have hE_eq : E = ENNReal.ofReal ((1 + lam ^ 2) * Ju + Jv) := by
      have hint_comb : IntegrableOn
          (fun t : ℝ => t ^ (2 * s) * ((1 + lam ^ 2) * ‖u t‖ ^ 2 + ‖v t‖ ^ 2))
          (Set.Ioi 0) volume := by
        have heq : (fun t : ℝ => t ^ (2 * s) * ((1 + lam ^ 2) * ‖u t‖ ^ 2 + ‖v t‖ ^ 2)) =
            (fun t : ℝ => (1 + lam ^ 2) * (t ^ (2 * s) * ‖u t‖ ^ 2) +
              t ^ (2 * s) * ‖v t‖ ^ 2) := by
          ext t; ring
        rw [heq]
        exact (hu_w.const_mul (1 + lam ^ 2)).add hv_w
      have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
          (fun t : ℝ => t ^ (2 * s) * ((1 + lam ^ 2) * ‖u t‖ ^ 2 + ‖v t‖ ^ 2)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (Real.rpow_nonneg ht.le _) (by positivity)
      dsimp only [E]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_comb hnn_ae]
      congr 1
      have heq : (fun t : ℝ => t ^ (2 * s) * ((1 + lam ^ 2) * ‖u t‖ ^ 2 + ‖v t‖ ^ 2)) =
          (fun t : ℝ => (1 + lam ^ 2) * (t ^ (2 * s) * ‖u t‖ ^ 2) +
            t ^ (2 * s) * ‖v t‖ ^ 2) := by
        ext t; ring
      rw [heq, integral_add (hu_w.const_mul _) hv_w, integral_const_mul]
    have hT1 := trace_bound_T (Ju := Ju) (Jv := Jv) hs1 hs2 one_pos hac hu_w hv_w rfl rfl
    rw [Real.one_rpow, div_one, Real.one_rpow, mul_one] at hT1
    have hTlam : lam ^ (1 - 2 * s) * ‖u 0‖ ^ 2 ≤
        2 * (1 + 2 * s) * (lam ^ 2 * Ju) + ((1 + 2 * s) / (1 - 2 * s)) * Jv := by
      rcases eq_or_lt_of_le hlam with rfl | hlam_pos
      · rw [Real.zero_rpow h1ms.ne', zero_mul]
        positivity
      · have hTinv :=
          trace_bound_T (Ju := Ju) (Jv := Jv) hs1 hs2 (inv_pos.mpr hlam_pos) hac hu_w hv_w rfl rfl
        have hlp : 0 < lam ^ (1 - 2 * s) := Real.rpow_pos_of_pos hlam_pos _
        have hmul := mul_le_mul_of_nonneg_left hTinv hlp.le
        have h1 : lam ^ (1 - 2 * s) * (2 * (1 + 2 * s) / (lam⁻¹) ^ (1 + 2 * s) * Ju) =
            2 * (1 + 2 * s) * (lam ^ 2 * Ju) := by
          rw [Real.inv_rpow hlam_pos.le, div_inv_eq_mul]
          have hpow : lam ^ (1 - 2 * s) * lam ^ (1 + 2 * s) = lam ^ 2 := by
            rw [← Real.rpow_add hlam_pos]
            have : (1 - 2 * s) + (1 + 2 * s) = (2 : ℝ) := by ring
            rw [this, Real.rpow_two]
          calc lam ^ (1 - 2 * s) * (2 * (1 + 2 * s) * lam ^ (1 + 2 * s) * Ju)
              = 2 * (1 + 2 * s) * ((lam ^ (1 - 2 * s) * lam ^ (1 + 2 * s)) * Ju) := by ring
            _ = 2 * (1 + 2 * s) * (lam ^ 2 * Ju) := by rw [hpow]
        have h2 : lam ^ (1 - 2 * s) * ((1 + 2 * s) / (1 - 2 * s) * (lam⁻¹) ^ (1 - 2 * s) * Jv) =
            ((1 + 2 * s) / (1 - 2 * s)) * Jv := by
          have hpow : lam ^ (1 - 2 * s) * (lam⁻¹) ^ (1 - 2 * s) = 1 := by
            rw [← Real.mul_rpow hlam_pos.le (inv_nonneg.mpr hlam_pos.le),
              mul_inv_cancel₀ hlam_pos.ne', Real.one_rpow]
          calc lam ^ (1 - 2 * s) * ((1 + 2 * s) / (1 - 2 * s) * (lam⁻¹) ^ (1 - 2 * s) * Jv)
              = (1 + 2 * s) / (1 - 2 * s) * (lam ^ (1 - 2 * s) * (lam⁻¹) ^ (1 - 2 * s)) * Jv := by
                  ring
            _ = ((1 + 2 * s) / (1 - 2 * s)) * Jv := by rw [hpow, mul_one]
        linarith
    have hreal : (1 + lam ^ (1 - 2 * s)) * ‖u 0‖ ^ 2 ≤ C1 * ((1 + lam ^ 2) * Ju + Jv) := by
      have hsum : (1 + lam ^ (1 - 2 * s)) * ‖u 0‖ ^ 2 ≤
          2 * (1 + 2 * s) * ((1 + lam ^ 2) * Ju) + 2 * (1 + 2 * s) / (1 - 2 * s) * Jv := by
        have hadd := add_le_add hT1 hTlam
        calc (1 + lam ^ (1 - 2 * s)) * ‖u 0‖ ^ 2
            = ‖u 0‖ ^ 2 + lam ^ (1 - 2 * s) * ‖u 0‖ ^ 2 := by ring
          _ ≤ (2 * (1 + 2 * s) * Ju + (1 + 2 * s) / (1 - 2 * s) * Jv) +
                (2 * (1 + 2 * s) * (lam ^ 2 * Ju) + (1 + 2 * s) / (1 - 2 * s) * Jv) := hadd
          _ = 2 * (1 + 2 * s) * ((1 + lam ^ 2) * Ju) +
                2 * (1 + 2 * s) / (1 - 2 * s) * Jv := by ring
      have hterm1 : 2 * (1 + 2 * s) * ((1 + lam ^ 2) * Ju) ≤ C1 * ((1 + lam ^ 2) * Ju) := by
        apply mul_le_mul_of_nonneg_right
        · dsimp [C1]; linarith [div_pos (mul_pos (two_pos) h1ps) h1ms]
        · positivity
      have hterm2 : 2 * (1 + 2 * s) / (1 - 2 * s) * Jv ≤ C1 * Jv := by
        apply mul_le_mul_of_nonneg_right
        · dsimp [C1]; linarith
        · exact hJv_nn
      linarith
    rw [hE_eq, ← ENNReal.ofReal_mul hC1_pos.le]
    exact ENNReal.ofReal_le_ofReal hreal

private lemma lintegral_exp_neg_mul_Ioi {α : ℝ} (hα : 0 < α) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-α * t)) = ENNReal.ofReal α⁻¹ := by
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-α * t)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0
  have hval : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) = α⁻¹ := by
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hα) 0]
    simp [div_neg]
    rw [neg_div, neg_neg, one_div]
  rw [← hval]
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le)).symm

private lemma one_add_rpow_le {lam p : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 < p) (hp2 : p ≤ 2) :
    (1 + lam) ^ p ≤ 4 * (1 + lam ^ p) := by
  have h2p : (2 : ℝ) ^ p ≤ 4 := by
    calc (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2
      _ = 4 := by norm_num
  by_cases h : lam ≤ 1
  · have h1 : (1 + lam) ^ p ≤ (2 : ℝ) ^ p :=
      Real.rpow_le_rpow (by linarith) (by linarith) hp0.le
    have hlp : 0 ≤ lam ^ p := Real.rpow_nonneg hlam _
    nlinarith
  · have h' : 1 < lam := lt_of_not_ge h
    have h1 : (1 + lam) ^ p ≤ (2 * lam) ^ p :=
      Real.rpow_le_rpow (by linarith) (by linarith) hp0.le
    rw [Real.mul_rpow (by norm_num) hlam] at h1
    have hlp : 0 ≤ lam ^ p := Real.rpow_nonneg hlam _
    nlinarith

private lemma pointwise_extension_bound {s lam : ℝ} (hs1 : -(1 / 2 : ℝ) < s) (hs2 : s < 1 / 2)
    (hlam : 0 ≤ lam) (z : ℂ) :
    ∫⁻ t in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (2 * s) *
        ((1 + lam ^ 2) * ‖((Real.exp (-(1 + lam) * t) : ℝ) : ℂ) * z‖ ^ 2 +
          ‖((-(1 + lam) * Real.exp (-(1 + lam) * t) : ℝ) : ℂ) * z‖ ^ 2)) ≤
      ENNReal.ofReal (8 * (1 / (1 + 2 * s) + 1)) *
        ENNReal.ofReal ((1 + lam ^ (1 - 2 * s)) * ‖z‖ ^ 2) := by
  set α : ℝ := 1 + lam
  set R : ℝ := α⁻¹
  have hα_ge1 : 1 ≤ α := by dsimp [α]; linarith
  have hα_pos : 0 < α := by linarith
  have hR_pos : 0 < R := inv_pos.mpr hα_pos
  have h1ps : 0 < 1 + 2 * s := by linarith
  have h1ms : 0 < 1 - 2 * s := by linarith
  have hpt_le : ∀ t ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (2 * s) *
        ((1 + lam ^ 2) * ‖((Real.exp (-α * t) : ℝ) : ℂ) * z‖ ^ 2 +
          ‖((-α * Real.exp (-α * t) : ℝ) : ℂ) * z‖ ^ 2)) ≤
      ENNReal.ofReal (2 * α ^ 2 * ‖z‖ ^ 2) *
        ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * α * t)) := by
    intro t ht
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hnormU : ‖((Real.exp (-α * t) : ℝ) : ℂ) * z‖ ^ 2 =
        Real.exp (-2 * α * t) * ‖z‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        mul_pow, sq, ← Real.exp_add]
      congr 2
      ring
    have hnormV : ‖((-α * Real.exp (-α * t) : ℝ) : ℂ) * z‖ ^ 2 =
        α ^ 2 * Real.exp (-2 * α * t) * ‖z‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos hα_pos, abs_of_pos (Real.exp_pos _), mul_pow, mul_pow,
        sq (Real.exp _), ← Real.exp_add]
      have : -α * t + -α * t = -2 * α * t := by ring
      rw [this]
    rw [hnormU, hnormV]
    have hcoeff : (1 + lam ^ 2) + α ^ 2 ≤ 2 * α ^ 2 := by
      dsimp [α]
      nlinarith
    have htp : 0 ≤ t ^ (2 * s) := Real.rpow_nonneg ht.le _
    have hexp : 0 ≤ Real.exp (-2 * α * t) := (Real.exp_pos _).le
    have hz : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
    have hprod : 0 ≤ t ^ (2 * s) * (Real.exp (-2 * α * t) * ‖z‖ ^ 2) :=
      mul_nonneg htp (mul_nonneg hexp hz)
    calc t ^ (2 * s) * ((1 + lam ^ 2) * (Real.exp (-2 * α * t) * ‖z‖ ^ 2) +
            α ^ 2 * Real.exp (-2 * α * t) * ‖z‖ ^ 2)
        = ((1 + lam ^ 2) + α ^ 2) * (t ^ (2 * s) * (Real.exp (-2 * α * t) * ‖z‖ ^ 2)) := by
            ring
      _ ≤ (2 * α ^ 2) * (t ^ (2 * s) * (Real.exp (-2 * α * t) * ‖z‖ ^ 2)) :=
            mul_le_mul_of_nonneg_right hcoeff hprod
      _ = 2 * α ^ 2 * ‖z‖ ^ 2 * (t ^ (2 * s) * Real.exp (-2 * α * t)) := by ring
  have hstep1 :
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (2 * s) *
          ((1 + lam ^ 2) * ‖((Real.exp (-α * t) : ℝ) : ℂ) * z‖ ^ 2 +
            ‖((-α * Real.exp (-α * t) : ℝ) : ℂ) * z‖ ^ 2)) ≤
      ENNReal.ofReal (2 * α ^ 2 * ‖z‖ ^ 2) *
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * α * t)) := by
    calc _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (2 * α ^ 2 * ‖z‖ ^ 2) *
              ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * α * t)) :=
          setLIntegral_mono' measurableSet_Ioi hpt_le
      _ = ENNReal.ofReal (2 * α ^ 2 * ‖z‖ ^ 2) *
            ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * α * t)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hsplit : Set.Ioi (0 : ℝ) ⊆ Set.Ioc 0 R ∪ Set.Ioi R := by
    intro t ht
    by_cases h : t ≤ R
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr (lt_of_not_ge h)
  have hpiece1 :
      ∫⁻ t in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * α * t)) ≤
        ENNReal.ofReal (R ^ (1 + 2 * s) / (1 + 2 * s)) := by
    have hmono :
        ∫⁻ t in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * α * t)) ≤
          ∫⁻ t in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (t ^ (2 * s)) := by
      refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
      apply ENNReal.ofReal_le_ofReal
      have hexp1 : Real.exp (-2 * α * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [ht.1]
      have htp : 0 ≤ t ^ (2 * s) := Real.rpow_nonneg ht.1.le _
      nlinarith
    refine le_trans hmono ?_
    have hint : IntegrableOn (fun t : ℝ => t ^ (2 * s)) (Set.Ioc 0 R) volume :=
      integrableOn_Ioc_rpow (by linarith)
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) R)] (fun t : ℝ => t ^ (2 * s)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact Real.rpow_nonneg ht.1.le _
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Ioc_rpow (by linarith) hR_pos]
    have : 2 * s + 1 = 1 + 2 * s := by ring
    rw [this]
  have hpiece2 :
      ∫⁻ t in Set.Ioi R, ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * α * t)) ≤
        ENNReal.ofReal (R ^ (1 + 2 * s)) := by
    have hpt2 : ∀ t ∈ Set.Ioi R,
        ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * α * t)) ≤
          ENNReal.ofReal (R ^ (2 * s)) * ENNReal.ofReal (Real.exp (-α * t)) := by
      intro t ht
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR_pos.le _)]
      apply ENNReal.ofReal_le_ofReal
      have ht_pos : 0 < t := lt_trans hR_pos ht
      have hdiv_ge1 : 1 ≤ t / R := (one_le_div hR_pos).mpr ht.le
      have hrpow_le : (t / R) ^ (2 * s) ≤ t / R := by
        calc (t / R) ^ (2 * s) ≤ (t / R) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hdiv_ge1 (by linarith)
          _ = t / R := Real.rpow_one _
      have htpow : t ^ (2 * s) ≤ R ^ (2 * s) * (α * t) := by
        have htr : t = R * (t / R) := by field_simp [hR_pos.ne']
        have htr2 : t / R = α * t := by
          dsimp [R]
          rw [div_inv_eq_mul, mul_comm]
        calc t ^ (2 * s) = (R * (t / R)) ^ (2 * s) := by rw [← htr]
          _ = R ^ (2 * s) * (t / R) ^ (2 * s) :=
              Real.mul_rpow hR_pos.le (div_nonneg ht_pos.le hR_pos.le)
          _ ≤ R ^ (2 * s) * (t / R) :=
              mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg hR_pos.le _)
          _ = R ^ (2 * s) * (α * t) := by rw [htr2]
      have hexp_bound : α * t * Real.exp (-2 * α * t) ≤ Real.exp (-α * t) := by
        have h1 : α * t ≤ Real.exp (α * t) := by linarith [Real.add_one_le_exp (α * t)]
        calc α * t * Real.exp (-2 * α * t)
            ≤ Real.exp (α * t) * Real.exp (-2 * α * t) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = Real.exp (-α * t) := by
              rw [← Real.exp_add]
              congr 1
              ring
      calc t ^ (2 * s) * Real.exp (-2 * α * t)
          ≤ (R ^ (2 * s) * (α * t)) * Real.exp (-2 * α * t) :=
            mul_le_mul_of_nonneg_right htpow (Real.exp_pos _).le
        _ = R ^ (2 * s) * (α * t * Real.exp (-2 * α * t)) := by ring
        _ ≤ R ^ (2 * s) * Real.exp (-α * t) :=
            mul_le_mul_of_nonneg_left hexp_bound (Real.rpow_nonneg hR_pos.le _)
    calc ∫⁻ t in Set.Ioi R, ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * α * t))
        ≤ ∫⁻ t in Set.Ioi R,
            ENNReal.ofReal (R ^ (2 * s)) * ENNReal.ofReal (Real.exp (-α * t)) :=
          setLIntegral_mono' measurableSet_Ioi hpt2
      _ = ENNReal.ofReal (R ^ (2 * s)) *
            ∫⁻ t in Set.Ioi R, ENNReal.ofReal (Real.exp (-α * t)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (R ^ (2 * s)) *
            ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-α * t)) := by
          gcongr
      _ = ENNReal.ofReal (R ^ (2 * s)) * ENNReal.ofReal R := by
          rw [lintegral_exp_neg_mul_Ioi hα_pos]
      _ = ENNReal.ofReal (R ^ (1 + 2 * s)) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR_pos.le _)]
          congr 1
          conv_rhs => rw [show (1 + 2 * s : ℝ) = 2 * s + 1 by ring]
          rw [Real.rpow_add hR_pos, Real.rpow_one]
  have hI_le :
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * α * t)) ≤
        ENNReal.ofReal ((1 / (1 + 2 * s) + 1) * R ^ (1 + 2 * s)) := by
    calc ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * α * t))
        ≤ ∫⁻ t in Set.Ioc 0 R ∪ Set.Ioi R,
            ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * α * t)) :=
          lintegral_mono_set hsplit
      _ ≤ (∫⁻ t in Set.Ioc 0 R, ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * α * t))) +
            (∫⁻ t in Set.Ioi R, ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * α * t))) :=
          lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal (R ^ (1 + 2 * s) / (1 + 2 * s)) + ENNReal.ofReal (R ^ (1 + 2 * s)) :=
          add_le_add hpiece1 hpiece2
      _ = ENNReal.ofReal ((1 / (1 + 2 * s) + 1) * R ^ (1 + 2 * s)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  have hstep2 :
      ENNReal.ofReal (2 * α ^ 2 * ‖z‖ ^ 2) *
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * α * t)) ≤
        ENNReal.ofReal (2 * α ^ 2 * ‖z‖ ^ 2) *
          ENNReal.ofReal ((1 / (1 + 2 * s) + 1) * R ^ (1 + 2 * s)) := by
    gcongr
  refine le_trans hstep1 (le_trans hstep2 ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hαR : α ^ 2 * R ^ (1 + 2 * s) = α ^ (1 - 2 * s) := by
    dsimp [R]
    rw [Real.inv_rpow hα_pos.le, ← div_eq_mul_inv]
    have h2 : α ^ (2 : ℕ) = α ^ (2 : ℝ) := (Real.rpow_natCast α 2).symm
    rw [h2, ← Real.rpow_sub hα_pos]
    congr 1
    ring
  have hα_le : α ^ (1 - 2 * s) ≤ 4 * (1 + lam ^ (1 - 2 * s)) :=
    one_add_rpow_le hlam h1ms (by linarith)
  calc 2 * α ^ 2 * ‖z‖ ^ 2 * ((1 / (1 + 2 * s) + 1) * R ^ (1 + 2 * s))
      = 2 * (1 / (1 + 2 * s) + 1) * (α ^ 2 * R ^ (1 + 2 * s)) * ‖z‖ ^ 2 := by ring
    _ = 2 * (1 / (1 + 2 * s) + 1) * α ^ (1 - 2 * s) * ‖z‖ ^ 2 := by rw [hαR]
    _ ≤ 2 * (1 / (1 + 2 * s) + 1) * (4 * (1 + lam ^ (1 - 2 * s))) * ‖z‖ ^ 2 := by
        have hcoef : 0 ≤ 2 * (1 / (1 + 2 * s) + 1) := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_le hcoef) (sq_nonneg _)
    _ = 8 * (1 / (1 + 2 * s) + 1) * ((1 + lam ^ (1 - 2 * s)) * ‖z‖ ^ 2) := by ring

private lemma energyW_swap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (lam : Ω → ℝ) (hlam : Measurable lam) (s : ℝ) (U V : ℝ → Ω → ℂ)
    (hU : Measurable (Function.uncurry U)) (hV : Measurable (Function.uncurry V)) :
    energyW μ lam s U V =
      ∫⁻ ω, (∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (2 * s) * ((1 + lam ω ^ 2) * ‖U t ω‖ ^ 2 + ‖V t ω‖ ^ 2))) ∂μ := by
  unfold energyW
  have hmeas : Measurable (Function.uncurry fun t ω =>
      ENNReal.ofReal (t ^ (2 * s) * ((1 + lam ω ^ 2) * ‖U t ω‖ ^ 2 + ‖V t ω‖ ^ 2))) := by
    have h1 : Measurable (fun p : ℝ × Ω => p.1 ^ (2 * s)) := measurable_fst.pow_const _
    have h2 : Measurable (fun p : ℝ × Ω => 1 + lam p.2 ^ 2) :=
      measurable_const.add ((hlam.comp measurable_snd).pow_const 2)
    have h3 : Measurable (fun p : ℝ × Ω => ‖U p.1 p.2‖ ^ 2) := (hU.norm).pow_const 2
    have h4 : Measurable (fun p : ℝ × Ω => ‖V p.1 p.2‖ ^ 2) := (hV.norm).pow_const 2
    exact ENNReal.measurable_ofReal.comp (h1.mul ((h2.mul h3).add h4))
  exact lintegral_lintegral_swap hmeas.aemeasurable

end MO222534Proof

theorem OMA.solution : type_of% @OMA.S_mo_222534.main := by
  intro s hs1 hs2
  set C1 : ℝ := 2 * (1 + 2 * s) + 2 * (1 + 2 * s) / (1 - 2 * s)
  set C2 : ℝ := 8 * (1 / (1 + 2 * s) + 1)
  have h1ps : 0 < 1 + 2 * s := by linarith
  have h1ms : 0 < 1 - 2 * s := by linarith
  have hC1_pos : 0 < C1 := by positivity
  have hC2_pos : 0 < C2 := by positivity
  refine ⟨C1 + C2, by linarith, ?_⟩
  intro Ω _ μ _ lam hlam hlam_nn
  constructor
  · intro U V hU hV hac
    rw [MO222534Proof.energyW_swap μ lam hlam s U V hU hV]
    unfold traceNormSq
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hac] with ω hω
    have hUω : Measurable (fun t => U t ω) :=
      hU.comp (measurable_id.prodMk measurable_const)
    have hVω : Measurable (fun t => V t ω) :=
      hV.comp (measurable_id.prodMk measurable_const)
    have hpt := MO222534Proof.pointwise_trace_ineq hs1 hs2 (hlam_nn ω) hUω hVω hω
    refine le_trans hpt ?_
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by dsimp [C1]; linarith)) le_rfl
  · intro f hf
    let U : ℝ → Ω → ℂ := fun t ω => ((Real.exp (-(1 + lam ω) * t) : ℝ) : ℂ) * f ω
    let V : ℝ → Ω → ℂ := fun t ω =>
      ((-(1 + lam ω) * Real.exp (-(1 + lam ω) * t) : ℝ) : ℂ) * f ω
    have hU : Measurable (Function.uncurry U) := by
      have hexp : Measurable (fun p : ℝ × Ω => Real.exp (-(1 + lam p.2) * p.1)) :=
        Real.continuous_exp.measurable.comp
          (((measurable_const.add (hlam.comp measurable_snd)).neg).mul measurable_fst)
      exact (Complex.continuous_ofReal.measurable.comp hexp).mul (hf.comp measurable_snd)
    have hV : Measurable (Function.uncurry V) := by
      have hα : Measurable (fun p : ℝ × Ω => -(1 + lam p.2)) :=
        (measurable_const.add (hlam.comp measurable_snd)).neg
      have hexp : Measurable (fun p : ℝ × Ω => Real.exp (-(1 + lam p.2) * p.1)) :=
        Real.continuous_exp.measurable.comp (hα.mul measurable_fst)
      exact (Complex.continuous_ofReal.measurable.comp (hα.mul hexp)).mul (hf.comp measurable_snd)
    refine ⟨U, V, hU, hV, ?_, ?_, ?_⟩
    · refine Filter.Eventually.of_forall fun ω b _ => ?_
      have hVcont : Continuous (fun t : ℝ => V t ω) := by
        dsimp [V]
        fun_prop
      refine ⟨hVcont.intervalIntegrable 0 b, ?_⟩
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) b, HasDerivAt (fun r : ℝ => U r ω) (V t ω) t := by
        intro t _
        dsimp [U, V]
        have h1 : HasDerivAt (fun r : ℝ => -(1 + lam ω) * r) (-(1 + lam ω)) t := by
          simpa using (hasDerivAt_id t).const_mul (-(1 + lam ω))
        have h2 : HasDerivAt (fun r : ℝ => Real.exp (-(1 + lam ω) * r))
            (-(1 + lam ω) * Real.exp (-(1 + lam ω) * t)) t := by
          simpa [mul_comm] using h1.exp
        exact (h2.ofReal_comp).mul_const (f ω)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hVcont.intervalIntegrable 0 b)
      rw [hftc]
      abel
    · ext ω
      simp [U]
    · rw [MO222534Proof.energyW_swap μ lam hlam s U V hU hV]
      unfold traceNormSq
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun ω => ?_
      have hpt := MO222534Proof.pointwise_extension_bound hs1 hs2 (hlam_nn ω) (f ω)
      refine le_trans hpt ?_
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by dsimp [C2]; linarith)) le_rfl
