import OMAStatements.S_mo_501476
import Mathlib


namespace OMA.MO501476

open Real MeasureTheory Set OMA.S_mo_501476

lemma gamma_three_halves : Gamma (3 / 2) = √π / 2 := by
  have : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
  rw [this, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

lemma A_two : A 2 = π / 4 := by
  unfold A
  have h1 : (2 * ((2 : ℕ) : ℝ) - 1) / (2 * ((2 : ℕ) : ℝ) - 2) = 3 / 2 := by norm_num
  have h2 : ((2 : ℕ) : ℝ) ^ 2 / (2 * ((2 : ℕ) : ℝ) - 2) = 2 := by norm_num
  have h3 : (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 := by norm_num
  rw [h1, h2, h3, gamma_three_halves, Real.Gamma_two, ← Real.sqrt_eq_rpow]
  have := Real.mul_self_sqrt Real.pi_pos.le
  push_cast
  field_simp
  nlinarith [this]

lemma sqrt_pi_div_four : √(π / 4) = √π / 2 := by
  rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4)]
  have : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [this]

/-- The threshold `A^{1/n-1} m^{1-1/n}` for `n = 2`. -/
lemma thr1 (m : ℝ) (hm : 0 < m) :
    A 2 ^ (1 / ((2 : ℕ) : ℝ) - 1) * m ^ (1 - 1 / ((2 : ℕ) : ℝ)) = 2 * √m / √π := by
  rw [A_two]
  have e1 : (1 / ((2 : ℕ) : ℝ) - 1) = -(1 / 2) := by norm_num
  have e2 : (1 - 1 / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
  rw [e1, e2, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    sqrt_pi_div_four]
  have : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  field_simp

lemma thr2 (m : ℝ) (hm : 0 < m) :
    A 2 ^ (-(1 / ((2 : ℕ) : ℝ))) * m ^ (1 / ((2 : ℕ) : ℝ)) = 2 * √m / √π := by
  rw [A_two]
  have e1 : (1 / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
  rw [e1, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    sqrt_pi_div_four]
  have : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  field_simp

lemma Cn_two : Cn 2 = π := by
  unfold Cn
  have h1 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  rw [h1, Real.rpow_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, div_one]

/-- The measurable equivalence `ℝ^2 ≃ ℝ × ℝ`. -/
noncomputable def e2 : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

lemma e2_mp : MeasurePreserving e2 :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)

lemma x1_e2_symm (p : ℝ × ℝ) : x1 (e2.symm p) = p.1 := by
  simp [x1, e2, MeasurableEquiv.finTwoArrow]

lemma norm_e2_symm (p : ℝ × ℝ) : ‖e2.symm p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [e2, MeasurableEquiv.finTwoArrow, Fin.sum_univ_two]

/-- The integrand in polar coordinates. -/
noncomputable def gpol (K : ℝ) (q : ℝ × ℝ) : ℝ := if q.1 < K * cos q.2 then cos q.2 else 0

lemma inner_int (K : ℝ) (hK : 0 < K) (θ : ℝ) :
    ∫ r in Ioi (0 : ℝ), gpol K (r, θ) = K * (max (cos θ) 0) ^ 2 := by
  rcases lt_or_ge 0 (cos θ) with hc | hc
  · have : ∀ r, gpol K (r, θ) = (Iio (K * cos θ)).indicator (fun _ => cos θ) r := by
      intro r; simp [gpol, Set.indicator, Set.mem_Iio]
    simp_rw [this]
    rw [setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio, setIntegral_const,
      Measure.real, Real.volume_Ioo, max_eq_left hc.le]
    rw [ENNReal.toReal_ofReal (by nlinarith), smul_eq_mul]
    ring
  · have : ∀ r ∈ Ioi (0 : ℝ), gpol K (r, θ) = 0 := by
      intro r hr
      simp only [gpol]
      rw [if_neg]
      have : K * cos θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK.le hc
      simp only [Set.mem_Ioi] at hr
      linarith
    rw [setIntegral_congr_fun measurableSet_Ioi this, integral_zero, max_eq_right hc]
    ring

lemma gpol_meas (K : ℝ) : Measurable (gpol K) := by
  unfold gpol
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  exact measurableSet_lt measurable_fst (by fun_prop)

lemma gpol_integrable (K : ℝ) (hK : 0 < K) :
    Integrable (gpol K) ((volume.restrict (Ioi (0 : ℝ))).prod
      (volume.restrict (Ioo (-π) π))) := by
  set μ := (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-π) π))
  have hb : Integrable ((Iic K ×ˢ (univ : Set ℝ)).indicator (fun _ => (1 : ℝ))) μ := by
    rw [integrable_indicator_iff (measurableSet_Iic.prod MeasurableSet.univ)]
    refine integrableOn_const ?_
    simp only [μ]
    rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Iic,
      Measure.restrict_apply MeasurableSet.univ, univ_inter]
    refine ENNReal.mul_ne_top ?_ ?_
    · refine ne_of_lt (lt_of_le_of_lt (measure_mono (t := Icc 0 K) ?_) ?_)
      · intro x hx; simp only [mem_inter_iff, mem_Iic, mem_Ioi] at hx
        exact ⟨hx.2.le, hx.1⟩
      · rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    · rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  refine hb.mono' (gpol_meas K).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro q
  simp only [gpol, Set.indicator, mem_prod, mem_Iic, mem_univ, and_true]
  split_ifs with h1 h2 h2
  · rw [Real.norm_eq_abs]; exact abs_cos_le_one _
  · exfalso; apply h2
    have := cos_le_one q.2
    nlinarith
  · simp
  · simp

lemma outer_int (K : ℝ) :
    ∫ θ in Ioo (-π) π, K * (max (cos θ) 0) ^ 2 = K * (π / 2) := by
  have hc : Continuous (fun θ : ℝ => K * (max (cos θ) 0) ^ 2) := by fun_prop
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos])]
  have hpi := Real.pi_pos
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := -(π / 2))
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (a := -(π / 2)) (b := π / 2)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have p1 : ∫ θ in (-π)..(-(π / 2)), K * (max (cos θ) 0) ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    intro θ hθ
    rw [Set.uIcc_of_le (by linarith)] at hθ
    have : cos θ ≤ 0 := by
      rw [← Real.cos_neg]
      apply Real.cos_nonpos_of_pi_div_two_le_of_le <;> linarith [hθ.1, hθ.2]
    simp [max_eq_right this]
  have p3 : ∫ θ in (π / 2)..π, K * (max (cos θ) 0) ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    intro θ hθ
    rw [Set.uIcc_of_le (by linarith)] at hθ
    have : cos θ ≤ 0 := by
      apply Real.cos_nonpos_of_pi_div_two_le_of_le <;> linarith [hθ.1, hθ.2]
    simp [max_eq_right this]
  have p2 : ∫ θ in (-(π / 2))..(π / 2), K * (max (cos θ) 0) ^ 2 = K * (π / 2) := by
    rw [intervalIntegral.integral_congr (g := fun θ => K * cos θ ^ 2)]
    · rw [intervalIntegral.integral_const_mul, integral_cos_sq]
      simp only [Real.cos_pi_div_two, Real.cos_neg]
      ring
    intro θ hθ
    rw [Set.uIcc_of_le (by linarith)] at hθ
    have : 0 ≤ cos θ := Real.cos_nonneg_of_mem_Icc hθ
    simp [max_eq_left this]
  rw [p1, p2, p3]; ring

lemma integral_value (m : ℝ) (hm : 0 < m) :
    ∫ x : EuclideanSpace ℝ (Fin 2), (S 2 m).indicator (fun y => x1 y / ‖y‖ ^ 2) x
      = (2 * √m / √π) * (π / 2) := by
  set K := 2 * √m / √π with hKdef
  have hK : 0 < K := by
    have := Real.sqrt_pos.2 hm; have := Real.sqrt_pos.2 Real.pi_pos; positivity
  set f : ℝ × ℝ → ℝ := fun p =>
    if p.1 ^ 2 + p.2 ^ 2 < p.1 * K ∧ 0 ≤ p.1 ∧ p.1 ≤ K then p.1 / (p.1 ^ 2 + p.2 ^ 2) else 0
    with hfdef
  have step1 : ∫ x : EuclideanSpace ℝ (Fin 2), (S 2 m).indicator (fun y => x1 y / ‖y‖ ^ 2) x
      = ∫ p : ℝ × ℝ, f p := by
    have := e2_mp.integral_comp'
      (fun p => (S 2 m).indicator (fun y => x1 y / ‖y‖ ^ 2) (e2.symm p))
    simp only [MeasurableEquiv.symm_apply_apply] at this
    rw [this]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
    have hmem : e2.symm p ∈ S 2 m ↔
        (p.1 ^ 2 + p.2 ^ 2 < p.1 * K ∧ 0 ≤ p.1 ∧ p.1 ≤ K) := by
      simp only [S, Set.mem_ofPred_eq, norm_e2_symm, x1_e2_symm]
      rw [mul_assoc, thr1 m hm, thr2 m hm]
    simp only [Set.indicator, hfdef]
    by_cases hc : p.1 ^ 2 + p.2 ^ 2 < p.1 * K ∧ 0 ≤ p.1 ∧ p.1 ≤ K
    · rw [if_pos (hmem.2 hc), if_pos hc, x1_e2_symm, norm_e2_symm]
    · rw [if_neg (fun h => hc (hmem.1 h)), if_neg hc]
  have step2 : ∫ p : ℝ × ℝ, f p = ∫ q in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, gpol K q := by
    rw [← integral_comp_polarCoord_symm, polarCoord_target]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (fun q hq => ?_)
    obtain ⟨r, θ⟩ := q
    simp only [Set.mem_prod, Set.mem_Ioi] at hq
    have hr := hq.1
    simp only [polarCoord_symm_apply, hfdef, gpol, smul_eq_mul]
    have hsq : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by
      have := Real.cos_sq_add_sin_sq θ; nlinarith
    rw [hsq]
    by_cases hc : r < K * cos θ
    · have hcos : 0 < cos θ := by
        by_contra h; push Not at h; nlinarith
      have hc1 := cos_le_one θ
      rw [if_pos ⟨by nlinarith, by positivity, by nlinarith⟩, if_pos hc]
      field_simp
    · rw [if_neg, if_neg hc]
      · ring
      rintro ⟨h1, -, -⟩
      apply hc; nlinarith
  have step3 : ∫ q in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, gpol K q = K * (π / 2) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_symm _ (gpol_integrable K hK)]
    simp_rw [inner_int K hK]
    exact outer_int K
  rw [step1, step2, step3]

end OMA.MO501476

open OMA.MO501476 Real in
theorem OMA.solution : type_of% @OMA.S_mo_501476.main := by
  have hval : ∀ m : ℝ, 0 < m → OMA.S_mo_501476.gradAtZero 2 m = m ^ (1 / 2 : ℝ) / (2 * √π) := by
    intro m hm
    unfold OMA.S_mo_501476.gradAtZero
    rw [Cn_two, integral_value m hm, ← Real.sqrt_eq_rpow]
    have := Real.sqrt_pos.2 Real.pi_pos
    have hpi := Real.pi_pos
    push_cast
    field_simp
  refine ⟨hval, fun H => ?_⟩
  have h1 := H 2 le_rfl 1 one_pos
  rw [hval 1 one_pos, Real.one_rpow, Real.one_rpow, mul_one] at h1
  -- bound Q 2 from below
  have hQ : OMA.S_mo_501476.Q 2
      = 2 * π ^ (5 / 4 : ℝ) / ((2 : ℝ) ^ (3 / 2 : ℝ) * 1) * (√π / 2) ^ (1 / 2 : ℝ) := by
    unfold OMA.S_mo_501476.Q
    have a1 : ((2 : ℕ) : ℝ) - 1 + 1 / (2 * ((2 : ℕ) : ℝ)) = 5 / 4 := by norm_num
    have a2 : (2 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 3 / 2 := by norm_num
    have a3 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
    have a4 : (2 * ((2 : ℕ) : ℝ) - 1) / (2 * ((2 : ℕ) : ℝ) - 2) = 3 / 2 := by norm_num
    have a5 : ((2 : ℕ) : ℝ) ^ 2 / (2 * ((2 : ℕ) : ℝ) - 2) = 2 := by norm_num
    have a6 : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    rw [a1, a2, a3, a4, a5, a6, Real.Gamma_one, gamma_three_halves, Real.Gamma_two, div_one]
    norm_num
  have hpi := Real.pi_pos
  have hs1 : 1 ≤ √π := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have hs2 : √π ≤ 2 := by
    rw [show (2 : ℝ) = √4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt Real.pi_le_four
  have b1 : 3 ≤ π ^ (5 / 4 : ℝ) := by
    have : π ^ (1 : ℝ) ≤ π ^ (5 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by norm_num)
    rw [Real.rpow_one] at this
    linarith [Real.pi_gt_three]
  have b2 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    have : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 2 ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] at this
    exact this
  have b2' : 0 < (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have b3 : 1 / 2 ≤ (√π / 2) ^ (1 / 2 : ℝ) := by
    have : (√π / 2) ^ (1 : ℝ) ≤ (√π / 2) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) (by norm_num)
    rw [Real.rpow_one] at this
    linarith
  have hQb : 3 / 4 ≤ OMA.S_mo_501476.Q 2 := by
    rw [hQ, mul_one]
    have : 3 / 2 ≤ 2 * π ^ (5 / 4 : ℝ) / (2 : ℝ) ^ (3 / 2 : ℝ) := by
      rw [le_div_iff₀ b2']; nlinarith
    nlinarith
  have hl : 1 / (2 * √π) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith
