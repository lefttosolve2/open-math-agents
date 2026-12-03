import OMAStatements.S_mo_293820

open MeasureTheory Filter Set Complex
open scoped Topology Real

namespace OMA.Mo293820Disproof

open OMA.S_mo_293820

private instance : Fact ((0 : ℝ) < 4) := ⟨by norm_num⟩

/-- Piecewise linear trapezoid on `[0, 4]`: `x` on `[0, 1]`, `1` on `[1, 2]`, `3 - x` on `[2, 3]`,
and `0` on `[3, 4]`. -/
private def trapR (x : ℝ) : ℝ :=
  max 0 (min 1 (min x (3 - x)))

private lemma trapR_eq_x {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : trapR x = x := by
  unfold trapR
  rw [min_eq_left (by linarith : x ≤ 3 - x), min_eq_right h1, max_eq_right h0]

private lemma trapR_eq_one {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : trapR x = 1 := by
  unfold trapR
  rw [min_eq_left (le_min h1 (by linarith)), max_eq_right (by norm_num)]

private lemma trapR_eq_sub {x : ℝ} (h2 : 2 ≤ x) (h3 : x ≤ 3) : trapR x = 3 - x := by
  unfold trapR
  rw [min_eq_right (by linarith : 3 - x ≤ x), min_eq_right (by linarith : 3 - x ≤ 1),
    max_eq_right (by linarith)]

private lemma trapR_eq_zero {x : ℝ} (h3 : 3 ≤ x) : trapR x = 0 := by
  unfold trapR
  have hle : min 1 (min x (3 - x)) ≤ 0 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith))
  exact max_eq_left hle

private lemma continuous_trapR : Continuous trapR := by
  unfold trapR; fun_prop

private noncomputable def trapC : C(AddCircle (4 : ℝ), ℂ) :=
  ⟨AddCircle.liftIco (4 : ℝ) 0 (fun x => (trapR x : ℂ)),
    AddCircle.liftIco_continuous
      (by rw [zero_add, trapR_eq_x (le_refl 0) (by norm_num), trapR_eq_zero (by norm_num)])
      (Complex.continuous_ofReal.comp continuous_trapR).continuousOn⟩

private lemma trapC_apply_coe {x : ℝ} (h0 : 0 ≤ x) (h4 : x < 4) :
    trapC (x : AddCircle (4 : ℝ)) = (trapR x : ℂ) := by
  change AddCircle.liftIco (4 : ℝ) 0 (fun x => (trapR x : ℂ)) (x : AddCircle (4 : ℝ)) = (trapR x : ℂ)
  exact AddCircle.liftIco_coe_apply (by simp [Set.mem_Ico, h0, h4])

private lemma fourierCoeff_trapC_zero : fourierCoeff trapC 0 = (1 / 2 : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral trapC 0 0]
  simp only [neg_zero, fourier_zero, one_smul, zero_add]
  have hcongr : ∫ x in (0 : ℝ)..4, trapC (x : AddCircle (4 : ℝ)) =
      ∫ x in (0 : ℝ)..4, (trapR x : ℂ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne4 : ∀ᵐ x : ℝ ∂volume, x ≠ 4 := by
      rw [ae_iff]; simpa using (measure_singleton (4 : ℝ) : volume {(4 : ℝ)} = 0)
    filter_upwards [hne4] with x hx hmem
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 4)] at hmem
    have hlt : x < 4 := lt_of_le_of_ne hmem.2 hx
    exact trapC_apply_coe (le_of_lt hmem.1) hlt
  rw [hcongr, intervalIntegral.integral_ofReal]
  have h01 : IntervalIntegrable trapR volume 0 1 := continuous_trapR.intervalIntegrable _ _
  have h12 : IntervalIntegrable trapR volume 1 2 := continuous_trapR.intervalIntegrable _ _
  have h23 : IntervalIntegrable trapR volume 2 3 := continuous_trapR.intervalIntegrable _ _
  have h34 : IntervalIntegrable trapR volume 3 4 := continuous_trapR.intervalIntegrable _ _
  have hsplit : ∫ x in (0 : ℝ)..4, trapR x =
      (∫ x in (0 : ℝ)..1, trapR x) + (∫ x in (1 : ℝ)..2, trapR x) +
      (∫ x in (2 : ℝ)..3, trapR x) + (∫ x in (3 : ℝ)..4, trapR x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 3)
      ((h01.trans h12).trans h23) h34]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 2) (h01.trans h12) h23]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1) h01 h12]
  have i01 : ∫ x in (0 : ℝ)..1, trapR x = 1 / 2 := by
    rw [intervalIntegral.integral_congr fun x hx =>
      trapR_eq_x (Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1) ▸ hx).1
                 (Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1) ▸ hx).2]
    norm_num
  have i12 : ∫ x in (1 : ℝ)..2, trapR x = 1 := by
    rw [intervalIntegral.integral_congr fun x hx =>
      trapR_eq_one (Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2) ▸ hx).1
                   (Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2) ▸ hx).2]
    norm_num
  have i23 : ∫ x in (2 : ℝ)..3, trapR x = 1 / 2 := by
    rw [intervalIntegral.integral_congr fun x hx =>
      trapR_eq_sub (Set.uIcc_of_le (by norm_num : (2:ℝ) ≤ 3) ▸ hx).1
                   (Set.uIcc_of_le (by norm_num : (2:ℝ) ≤ 3) ▸ hx).2]
    have hid : IntervalIntegrable (fun x : ℝ => x) volume 2 3 := continuous_id.intervalIntegrable 2 3
    rw [intervalIntegral.integral_sub intervalIntegrable_const hid,
      intervalIntegral.integral_const, integral_id]
    norm_num
  have i34 : ∫ x in (3 : ℝ)..4, trapR x = 0 := by
    rw [intervalIntegral.integral_congr fun x hx =>
      trapR_eq_zero (Set.uIcc_of_le (by norm_num : (3:ℝ) ≤ 4) ▸ hx).1]
    norm_num
  rw [hsplit, i01, i12, i23, i34]
  norm_num

private lemma fourierCoeff_trapC_bound {n : ℤ} (hn : n ≠ 0) :
    ‖fourierCoeff trapC n‖ ≤ 1 / (n : ℝ) ^ 2 := by
  rw [fourierCoeff_eq_intervalIntegral trapC n 0]
  simp only [zero_add]
  let α : ℂ := -((Real.pi * (n : ℝ) / 2 : ℝ) : ℂ) * Complex.I
  have hα_ne : α ≠ 0 := by
    simp only [α]
    refine mul_ne_zero (neg_ne_zero.mpr ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr (div_ne_zero (mul_ne_zero (ne_of_gt Real.pi_pos)
      (Int.cast_ne_zero.mpr hn)) (by norm_num))
  have hα_norm : ‖α‖ = Real.pi * |(n : ℝ)| / 2 := by
    simp only [α, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hfourier : ∀ x : ℝ, (@fourier 4 (-n) (x : AddCircle (4 : ℝ)) : ℂ) = Complex.exp (α * x) := by
    intro x
    rw [fourier_coe_apply]
    congr 1
    simp only [α]
    push_cast
    ring
  have hcongr : ∫ x in (0 : ℝ)..4, @fourier 4 (-n) (x : AddCircle (4 : ℝ)) •
        trapC (x : AddCircle (4 : ℝ)) =
      ∫ x in (0 : ℝ)..4, Complex.exp (α * x) * (trapR x : ℂ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne4 : ∀ᵐ x : ℝ ∂volume, x ≠ 4 := by
      rw [ae_iff]; simpa using (measure_singleton (4 : ℝ) : volume {(4 : ℝ)} = 0)
    filter_upwards [hne4] with x hx hmem
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 4)] at hmem
    have hlt : x < 4 := lt_of_le_of_ne hmem.2 hx
    rw [smul_eq_mul, hfourier x, trapC_apply_coe (le_of_lt hmem.1) hlt]
  rw [hcongr]
  have hcont : Continuous (fun x : ℝ => Complex.exp (α * x) * (trapR x : ℂ)) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp continuous_trapR)
  have h01 : IntervalIntegrable (fun x : ℝ => Complex.exp (α * x) * (trapR x : ℂ)) volume 0 1 :=
    hcont.intervalIntegrable 0 1
  have h12 : IntervalIntegrable (fun x : ℝ => Complex.exp (α * x) * (trapR x : ℂ)) volume 1 2 :=
    hcont.intervalIntegrable 1 2
  have h23 : IntervalIntegrable (fun x : ℝ => Complex.exp (α * x) * (trapR x : ℂ)) volume 2 3 :=
    hcont.intervalIntegrable 2 3
  have h34 : IntervalIntegrable (fun x : ℝ => Complex.exp (α * x) * (trapR x : ℂ)) volume 3 4 :=
    hcont.intervalIntegrable 3 4
  have hsplit : ∫ x in (0 : ℝ)..4, Complex.exp (α * x) * (trapR x : ℂ) =
      (∫ x in (0 : ℝ)..1, Complex.exp (α * x) * (trapR x : ℂ)) +
      (∫ x in (1 : ℝ)..2, Complex.exp (α * x) * (trapR x : ℂ)) +
      (∫ x in (2 : ℝ)..3, Complex.exp (α * x) * (trapR x : ℂ)) +
      (∫ x in (3 : ℝ)..4, Complex.exp (α * x) * (trapR x : ℂ)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 3) ((h01.trans h12).trans h23) h34]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 2) (h01.trans h12) h23]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1) h01 h12]
  -- Explicit FTC on each of the four intervals
  have hderiv_exp : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (α * (t : ℂ)))
      (α * Complex.exp (α * (x : ℂ))) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => α * (t : ℂ)) α x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul α
    simpa [mul_comm] using h1.cexp
  have i01 : ∫ x in (0 : ℝ)..1, Complex.exp (α * x) * (trapR x : ℂ) =
      ((1 : ℂ) / α - 1 / α ^ 2) * Complex.exp α + 1 / α ^ 2 := by
    rw [intervalIntegral.integral_congr fun x hx => by
      rw [trapR_eq_x (Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1) ▸ hx).1
                     (Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1) ▸ hx).2]]
    let F : ℝ → ℂ := fun t => ((t : ℂ) / α - 1 / α ^ 2) * Complex.exp (α * (t : ℂ))
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Complex.exp (α * t) * (t : ℂ)) t := by
      intro t _
      have hd1 : HasDerivAt (fun t : ℝ => (t : ℂ) / α - 1 / α ^ 2) (1 / α) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).div_const α).sub_const (1 / α ^ 2)
      have hd := hd1.mul (hderiv_exp t)
      refine hd.congr_deriv ?_
      field_simp [hα_ne]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun x : ℝ => Complex.exp (α * (x : ℂ)) * (x : ℂ)).intervalIntegrable 0 1)]
    simp only [F, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero,
      zero_div, zero_sub]
    ring
  have i12 : ∫ x in (1 : ℝ)..2, Complex.exp (α * x) * (trapR x : ℂ) =
      Complex.exp (2 * α) / α - Complex.exp α / α := by
    rw [intervalIntegral.integral_congr fun x hx => by
      rw [trapR_eq_one (Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2) ▸ hx).1
                       (Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2) ▸ hx).2]]
    let F : ℝ → ℂ := fun t => Complex.exp (α * (t : ℂ)) / α
    have hF : ∀ t ∈ Set.uIcc (1 : ℝ) 2, HasDerivAt F (Complex.exp (α * t) * ((1 : ℝ) : ℂ)) t := by
      intro t _
      have hd := (hderiv_exp t).div_const α
      refine hd.congr_deriv ?_
      rw [Complex.ofReal_one, mul_one]
      field_simp [hα_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun x : ℝ => Complex.exp (α * (x : ℂ)) * ((1 : ℝ) : ℂ)).intervalIntegrable 1 2)]
    simp only [F, Complex.ofReal_ofNat, Complex.ofReal_one, mul_one, mul_comm α 2]
  have i23 : ∫ x in (2 : ℝ)..3, Complex.exp (α * x) * (trapR x : ℂ) =
      Complex.exp (3 * α) / α ^ 2 - (1 / α + 1 / α ^ 2) * Complex.exp (2 * α) := by
    rw [intervalIntegral.integral_congr fun x hx => by
      rw [trapR_eq_sub (Set.uIcc_of_le (by norm_num : (2:ℝ) ≤ 3) ▸ hx).1
                       (Set.uIcc_of_le (by norm_num : (2:ℝ) ≤ 3) ▸ hx).2]]
    let F : ℝ → ℂ := fun t => (((3 - t : ℝ) : ℂ) / α + 1 / α ^ 2) * Complex.exp (α * (t : ℂ))
    have hF : ∀ t ∈ Set.uIcc (2 : ℝ) 3,
        HasDerivAt F (Complex.exp (α * t) * ((3 - t : ℝ) : ℂ)) t := by
      intro t _
      have hd0 : HasDerivAt (fun t : ℝ => ((3 - t : ℝ) : ℂ)) (-1) t := by
        have : (fun t : ℝ => ((3 - t : ℝ) : ℂ)) = (fun t : ℝ => (3 : ℂ) - (t : ℂ)) := by
          ext t; push_cast; rfl
        rw [this]
        have h := (hasDerivAt_const t (3 : ℂ)).fun_sub (Complex.ofRealCLM.hasDerivAt (x := t))
        simpa using h
      have hd1 : HasDerivAt (fun t : ℝ => ((3 - t : ℝ) : ℂ) / α + 1 / α ^ 2) (-1 / α) t := by
        simpa using (hd0.div_const α).add_const (1 / α ^ 2)
      have hd := hd1.mul (hderiv_exp t)
      refine hd.congr_deriv ?_
      field_simp [hα_ne]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun x : ℝ => Complex.exp (α * (x : ℂ)) * ((3 - x : ℝ) : ℂ)).intervalIntegrable 2 3)]
    simp only [F, sub_self, Complex.ofReal_zero, zero_div, zero_add,
      show (3 - 2 : ℝ) = 1 by norm_num, Complex.ofReal_one, Complex.ofReal_ofNat,
      mul_comm α 3, mul_comm α 2]
    ring
  have i34 : ∫ x in (3 : ℝ)..4, Complex.exp (α * x) * (trapR x : ℂ) = 0 := by
    rw [intervalIntegral.integral_congr fun x hx => by
      rw [trapR_eq_zero (Set.uIcc_of_le (by norm_num : (3:ℝ) ≤ 4) ▸ hx).1,
        Complex.ofReal_zero, mul_zero]]
    simp
  rw [hsplit, i01, i12, i23, i34]
  have hsum_eq : (((1 : ℂ) / α - 1 / α ^ 2) * Complex.exp α + 1 / α ^ 2) +
      (Complex.exp (2 * α) / α - Complex.exp α / α) +
      (Complex.exp (3 * α) / α ^ 2 - (1 / α + 1 / α ^ 2) * Complex.exp (2 * α)) + 0 =
      (1 - Complex.exp α - Complex.exp (2 * α) + Complex.exp (3 * α)) / α ^ 2 := by
    field_simp [hα_ne]; ring
  rw [hsum_eq, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hexp_norm : ∀ k : ℝ, ‖Complex.exp ((k : ℂ) * α)‖ = 1 := fun k => by
    have hrew : (k : ℂ) * α = (((-k * (Real.pi * (n : ℝ) / 2)) : ℝ) : ℂ) * Complex.I := by
      simp only [α]; push_cast; ring
    rw [hrew]
    exact Complex.norm_exp_ofReal_mul_I _
  have hnum_le : ‖(1 : ℂ) - Complex.exp α - Complex.exp (2 * α) + Complex.exp (3 * α)‖ ≤ 4 := by
    have h1 : ‖Complex.exp α‖ = 1 := by simpa using hexp_norm 1
    have h2 : ‖Complex.exp (2 * α)‖ = 1 := by simpa using hexp_norm 2
    have h3 : ‖Complex.exp (3 * α)‖ = 1 := by simpa using hexp_norm 3
    calc
      ‖(1 : ℂ) - Complex.exp α - Complex.exp (2 * α) + Complex.exp (3 * α)‖
          ≤ ‖(1 : ℂ) - Complex.exp α - Complex.exp (2 * α)‖ + ‖Complex.exp (3 * α)‖ := norm_add_le _ _
      _ ≤ ‖(1 : ℂ) - Complex.exp α‖ + ‖Complex.exp (2 * α)‖ + ‖Complex.exp (3 * α)‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp α‖ + ‖Complex.exp (2 * α)‖ + ‖Complex.exp (3 * α)‖ :=
        add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
      _ = 4 := by rw [norm_one, h1, h2, h3]; norm_num
  rw [norm_mul, norm_div, norm_div, norm_one, norm_pow, hα_norm]
  have hnorm4 : ‖(4 : ℂ)‖ = 4 := by simp
  rw [hnorm4]
  have hpi2 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn)
  have hdenom_pos : 0 < (Real.pi * |(n : ℝ)| / 2) ^ 2 := by
    have : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
    positivity
  calc
    1 / 4 * (‖(1 : ℂ) - Complex.exp α - Complex.exp (2 * α) + Complex.exp (3 * α)‖ /
        (Real.pi * |(n : ℝ)| / 2) ^ 2)
        ≤ 1 / 4 * (4 / (Real.pi * |(n : ℝ)| / 2) ^ 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum_le (le_of_lt hdenom_pos))
        (by norm_num)
    _ = 4 / (Real.pi ^ 2 * (n : ℝ) ^ 2) := by
      have habs : |(n : ℝ)| ^ 2 = (n : ℝ) ^ 2 := sq_abs _
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt hn_pos]
      rw [habs]; ring
    _ ≤ 4 / (4 * (n : ℝ) ^ 2) := by
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right hpi2 (le_of_lt hn_pos))
    _ = 1 / (n : ℝ) ^ 2 := by field_simp [ne_of_gt hn_pos]

private lemma summable_norm_fourierCoeff_trapC :
    Summable (fun n : ℤ => ‖fourierCoeff trapC n‖) := by
  have hinv_nat : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have hinv_int : Summable (fun n : ℤ => (1 : ℝ) / (n : ℝ) ^ 2) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · simpa using hinv_nat
    · simpa using hinv_nat
  have h0_sum : Summable (fun n : ℤ => if n = 0 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun n hn => if_neg (Finset.notMem_singleton.mp hn))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => ?_) (hinv_int.add h0_sum)
  by_cases hn : n = 0
  · subst hn
    simp only [fourierCoeff_trapC_zero, Pi.add_apply, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero, zero_add, ite_true]
    norm_num
  · have h1 := fourierCoeff_trapC_bound hn
    simp only [Pi.add_apply, if_neg hn, add_zero]
    exact h1

private lemma trapC_fourier_eq_one {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 2) :
    HasSum (fun n : ℤ => fourierCoeff trapC n * Complex.exp (2 * Real.pi * Complex.I * n * t / 4)) 1 := by
  have hsum := hasSum_fourier_series_of_summable summable_norm_fourierCoeff_trapC.of_norm
  have heval := (ContinuousMap.evalCLM ℂ (t : AddCircle (4 : ℝ))).hasSum hsum
  simp only [ContinuousMap.evalCLM_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
    fourier_coe_apply] at heval
  rw [trapC_apply_coe (by linarith) (by linarith), trapR_eq_one h1 h2, Complex.ofReal_one] at heval
  exact heval

end OMA.Mo293820Disproof

open OMA.S_mo_293820 OMA.Mo293820Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_293820.main) := by
  intro hmain
  let E := EuclideanSpace ℝ (Fin 1)
  let I : Set E := {t : E | 1 ≤ t 0 ∧ t 0 ≤ 2}
  let f : E → ℂ := I.indicator (fun _ => (1 : ℂ))
  have hI_meas : MeasurableSet I :=
    (measurableSet_le measurable_const (PiLp.continuous_apply 2 _ 0).measurable).inter
      (measurableSet_le (PiLp.continuous_apply 2 _ 0).measurable measurable_const)
  -- Compute volume I = 1 via the measure-preserving equivalence E ≃ᵐ (Fin 1 → ℝ) ≃ᵐ ℝ
  have hvolI : volume I = 1 := by
    let e1 : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
    let e2 : (Fin 1 → ℝ) ≃ᵐ E := MeasurableEquiv.toLp 2 (Fin 1 → ℝ)
    have mp1 : MeasurePreserving e1 volume volume :=
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
    have mp2 : MeasurePreserving e2 volume volume :=
      PiLp.volume_preserving_toLp (Fin 1)
    have mp : MeasurePreserving (e1.trans e2) volume volume := mp2.comp mp1
    have hpre : (e1.trans e2) ⁻¹' I = Set.Icc (1 : ℝ) 2 := by
      ext x; rfl
    rw [← mp.measure_preimage hI_meas.nullMeasurableSet, hpre, Real.volume_Icc]
    norm_num
  have hf_memLp : MemLp f 2 volume := by
    have hfin : volume I ≠ ⊤ := by rw [hvolI]; exact ENNReal.one_ne_top
    exact memLp_indicator_const 2 hI_meas (1 : ℂ) (Or.inr hfin)
  have hf_ne : ¬ (f =ᵐ[volume] 0) := by
    intro h0
    have hsub : I ⊆ {t : E | ¬ f t = (0 : E → ℂ) t} := fun t ht => by
      change I.indicator (fun _ => (1 : ℂ)) t ≠ 0
      rw [Set.indicator_of_mem ht]
      exact one_ne_zero
    have hle : volume I ≤ volume {t : E | ¬ f t = (0 : E → ℂ) t} := measure_mono hsub
    rw [hvolI, ae_iff.mp h0] at hle
    exact not_lt_of_ge hle zero_lt_one
  let S : ℝ := ∑' n : ℤ, ‖fourierCoeff trapC n‖
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ => norm_nonneg _
  let K : ℕ := 2 * (Nat.ceil S + 1)
  have hK_pos : 0 < K := by positivity
  obtain ⟨g, hg_memLp, hg_bound⟩ := hmain 1 f hf_memLp hf_ne K hK_pos (1 / 8) (by norm_num)
  let h : E → ℂ := fun t => f t * (starRingEnd ℂ) (g t)
  have hg_conj_memLp : MemLp (fun t => (starRingEnd ℂ) (g t)) 2 volume := by
    simpa using hg_memLp.continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap
  have hh_int : Integrable h volume := hf_memLp.integrable_mul hg_conj_memLp
  let ω : ℤ → E := fun n => WithLp.toLp 2 (fun _ : Fin 1 => -(n : ℝ) / 4)
  have hinner : ∀ (n : ℤ) (t : E),
      ((-(2 * Real.pi * inner ℝ t (ω n)) : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * Complex.I * n * (t 0 : ℂ) / 4 := by
    intro n t
    have hi : inner ℝ t (ω n) = -(n : ℝ) / 4 * t 0 := by
      rw [PiLp.inner_apply]
      simp [ω, mul_comm]
    rw [hi]
    push_cast
    ring
  have hstft_eq : ∀ n : ℤ,
      stft f g 0 (ω n) =
        ∫ t, h t * Complex.exp (2 * Real.pi * Complex.I * n * (t 0 : ℂ) / 4) := by
    intro n
    simp only [stft, sub_zero, hinner, h]
    rfl
  -- Pointwise identity: ∀ t, HasSum (fun n => fourierCoeff trapC n * (h t * exp ...)) (h t)
  have hpt_sum : ∀ t : E,
      HasSum (fun n : ℤ => fourierCoeff trapC n *
        (h t * Complex.exp (2 * Real.pi * Complex.I * n * (t 0 : ℂ) / 4))) (h t) := by
    intro t
    by_cases ht : t ∈ I
    · have hs := (trapC_fourier_eq_one ht.1 ht.2).mul_left (h t)
      rw [mul_one] at hs
      refine hs.congr_fun fun n => ?_
      ring
    · have hht : h t = 0 := by simp [h, f, Set.indicator_of_notMem ht]
      simp only [hht, zero_mul, mul_zero]
      exact hasSum_zero
  -- Apply integral_tsum to exchange ∫ and ∑'
  have hint_eq : ∫ t, h t = ∑' n : ℤ, fourierCoeff trapC n * stft f g 0 (ω n) := by
    have hterm_int : ∀ n : ℤ, Integrable (fun t : E => fourierCoeff trapC n *
        (h t * Complex.exp (2 * Real.pi * Complex.I * n * (t 0 : ℂ) / 4))) volume := by
      intro n
      have hmeas : AEStronglyMeasurable
          (fun t : E => fourierCoeff trapC n *
            (h t * Complex.exp (2 * Real.pi * Complex.I * n * (t 0 : ℂ) / 4))) volume := by
        refine (hh_int.aestronglyMeasurable.mul ?_).const_mul _
        have hcont : Continuous (fun t : E =>
            Complex.exp (2 * Real.pi * Complex.I * n * (t 0 : ℂ) / 4)) := by
          have h0 : Continuous (fun t : E => t 0) := PiLp.continuous_apply 2 _ 0
          exact Complex.continuous_exp.comp
            ((continuous_const.mul (Complex.continuous_ofReal.comp h0)).div_const 4)
        exact hcont.aestronglyMeasurable
      refine Integrable.mono' (hh_int.norm.const_mul ‖fourierCoeff trapC n‖) hmeas
        (Eventually.of_forall fun t => ?_)
      rw [norm_mul, norm_mul]
      have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * n * (t 0 : ℂ) / 4)‖ = 1 := by
        have hrew : 2 * Real.pi * Complex.I * n * (t 0 : ℂ) / 4 =
            (((2 * Real.pi * (n : ℝ) * t 0 / 4) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [hrew]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hexp1, mul_one]
    have hsum_int : Summable (fun n : ℤ => ∫ t : E, ‖fourierCoeff trapC n *
        (h t * Complex.exp (2 * Real.pi * Complex.I * n * (t 0 : ℂ) / 4))‖) := by
      refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (fun n => ?_) (summable_norm_fourierCoeff_trapC.mul_right (∫ t : E, ‖h t‖))
      refine le_of_eq ?_
      calc
        ∫ t : E, ‖fourierCoeff trapC n *
            (h t * Complex.exp (2 * Real.pi * Complex.I * n * (t 0 : ℂ) / 4))‖
            = ∫ t : E, ‖fourierCoeff trapC n‖ * ‖h t‖ := by
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          dsimp only
          rw [norm_mul, norm_mul]
          have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * n * (t 0 : ℂ) / 4)‖ = 1 := by
            have hrew : 2 * Real.pi * Complex.I * n * (t 0 : ℂ) / 4 =
                (((2 * Real.pi * (n : ℝ) * t 0 / 4) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [hrew]
            exact Complex.norm_exp_ofReal_mul_I _
          rw [hexp1, mul_one]
        _ = ‖fourierCoeff trapC n‖ * ∫ t : E, ‖h t‖ := integral_const_mul _ _
    have htsum_eq : ∫ t : E, (∑' n : ℤ, fourierCoeff trapC n *
        (h t * Complex.exp (2 * Real.pi * Complex.I * n * (t 0 : ℂ) / 4))) =
        ∑' n : ℤ, ∫ t : E, fourierCoeff trapC n *
          (h t * Complex.exp (2 * Real.pi * Complex.I * n * (t 0 : ℂ) / 4)) :=
      integral_tsum (fun n => (hterm_int n).aestronglyMeasurable)
        (by
          have hnn : ∀ n : ℤ, ∫⁻ t : E, ‖fourierCoeff trapC n *
              (h t * Complex.exp (2 * Real.pi * Complex.I * n * (t 0 : ℂ) / 4))‖ₑ =
              ENNReal.ofReal (∫ t : E, ‖fourierCoeff trapC n *
                (h t * Complex.exp (2 * Real.pi * Complex.I * n * (t 0 : ℂ) / 4))‖) :=
            fun n => (ofReal_integral_norm_eq_lintegral_enorm (hterm_int n)).symm
          simp_rw [hnn]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hsum_int]
          exact ENNReal.ofReal_ne_top)
    have hlhs : ∫ t : E, h t = ∫ t : E, (∑' n : ℤ, fourierCoeff trapC n *
        (h t * Complex.exp (2 * Real.pi * Complex.I * n * (t 0 : ℂ) / 4))) := by
      refine integral_congr_ae (Eventually.of_forall fun t => (hpt_sum t).tsum_eq.symm)
    rw [hlhs, htsum_eq]
    refine tsum_congr fun n => ?_
    rw [integral_const_mul, hstft_eq]
  -- Bound each n ≠ 0 term using hg_bound
  let I0 : ℂ := ∫ t : E, h t
  have hω_out : ∀ n : ℤ, n ≠ 0 → ((1 / 8 : ℝ) ^ 2) < ‖(0 : E)‖ ^ 2 + ‖ω n‖ ^ 2 := by
    intro n hn
    have hnorm : ‖ω n‖ = |(n : ℝ)| / 4 := by
      rw [EuclideanSpace.norm_eq]
      simp only [ω, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        Real.sqrt_sq (by positivity : (0 : ℝ) ≤ |(n : ℝ)| / 4)]
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    rw [norm_zero, zero_pow two_ne_zero, zero_add, hnorm]
    nlinarith
  have hstft_lt : ∀ n : ℤ, n ≠ 0 → ‖stft f g 0 (ω n)‖ < ‖I0‖ / (K : ℝ) := fun n hn =>
    hg_bound 0 (ω n) (hω_out n hn)
  have hI0_pos : 0 < ‖I0‖ := by
    have h1 := hstft_lt 1 one_ne_zero
    have h0 : (0 : ℝ) ≤ ‖stft f g 0 (ω 1)‖ := norm_nonneg _
    have hK_rpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    have : 0 < ‖I0‖ / (K : ℝ) := lt_of_le_of_lt h0 h1
    exact (div_pos_iff_of_pos_right hK_rpos).mp this
  -- Split tsum at n = 0
  have hterm_summable_norm : Summable (fun n : ℤ => ‖fourierCoeff trapC n * stft f g 0 (ω n)‖) := by
    have hstft_le : ∀ n : ℤ, ‖stft f g 0 (ω n)‖ ≤ ∫ t : E, ‖h t‖ := by
      intro n
      rw [hstft_eq]
      have hnorm_eq : ∀ t : E,
          ‖h t * Complex.exp (2 * Real.pi * Complex.I * n * (t 0 : ℂ) / 4)‖ = ‖h t‖ := by
        intro t
        rw [norm_mul]
        have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * n * (t 0 : ℂ) / 4)‖ = 1 := by
          have hrew : 2 * Real.pi * Complex.I * n * (t 0 : ℂ) / 4 =
              (((2 * Real.pi * (n : ℝ) * t 0 / 4) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [hrew]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [hexp1, mul_one]
      calc
        ‖∫ t : E, h t * Complex.exp (2 * Real.pi * Complex.I * n * (t 0 : ℂ) / 4)‖
            ≤ ∫ t : E, ‖h t * Complex.exp (2 * Real.pi * Complex.I * n * (t 0 : ℂ) / 4)‖ :=
          norm_integral_le_integral_norm _
        _ = ∫ t : E, ‖h t‖ := by simp_rw [hnorm_eq]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_norm_fourierCoeff_trapC.mul_right (∫ t : E, ‖h t‖))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hstft_le n) (norm_nonneg _)
  let tail : ℤ → ℂ := fun n => if n = 0 then 0 else fourierCoeff trapC n * stft f g 0 (ω n)
  have htail_summable_norm : Summable (fun n : ℤ => ‖tail n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hterm_summable_norm
    by_cases hn : n = 0
    · simp only [tail, if_pos hn, norm_zero]; exact norm_nonneg _
    · simp [tail, hn]
  have h0_term : fourierCoeff trapC 0 * stft f g 0 (ω 0) = (1 / 2 : ℂ) * I0 := by
    rw [fourierCoeff_trapC_zero, hstft_eq]
    simp [I0]
  have hI0_split : I0 = (1 / 2 : ℂ) * I0 + ∑' n : ℤ, tail n := by
    have hs1 : HasSum (fun n : ℤ => if n = 0 then (1 / 2 : ℂ) * I0 else 0) ((1 / 2 : ℂ) * I0) :=
      hasSum_ite_eq 0 _
    have hs2 := htail_summable_norm.of_norm.hasSum
    have hcomb := hs1.add hs2
    have heq_fn : ∀ n : ℤ, fourierCoeff trapC n * stft f g 0 (ω n) =
        (if n = 0 then (1 / 2 : ℂ) * I0 else 0) + tail n := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp [tail, h0_term]
      · simp [tail, hn]
    have htot := hterm_summable_norm.of_norm.hasSum.unique (hcomb.congr_fun heq_fn)
    exact hint_eq.trans htot
  have hhalf : (1 / 2 : ℂ) * I0 = ∑' n : ℤ, tail n := by linear_combination hI0_split
  have hnorm_half : (1 / 2 : ℝ) * ‖I0‖ ≤ S * (‖I0‖ / (K : ℝ)) := by
    have hlhs_norm : ‖(1 / 2 : ℂ) * I0‖ = (1 / 2 : ℝ) * ‖I0‖ := by
      rw [norm_mul]; simp
    rw [← hlhs_norm, hhalf]
    calc
      ‖∑' n : ℤ, tail n‖ ≤ ∑' n : ℤ, ‖tail n‖ := norm_tsum_le_tsum_norm htail_summable_norm
      _ ≤ ∑' n : ℤ, ‖fourierCoeff trapC n‖ * (‖I0‖ / (K : ℝ)) := by
        refine htail_summable_norm.tsum_le_tsum (fun n => ?_)
          (summable_norm_fourierCoeff_trapC.mul_right _)
        by_cases hn : n = 0
        · simp only [tail, if_pos hn, norm_zero]
          exact mul_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
        · simp only [tail, if_neg hn, norm_mul]
          exact mul_le_mul_of_nonneg_left (le_of_lt (hstft_lt n hn)) (norm_nonneg _)
      _ = S * (‖I0‖ / (K : ℝ)) := tsum_mul_right
  -- Contradiction since S / K < 1 / 2
  have hSK : S / (K : ℝ) < 1 / 2 := by
    have hceil : S ≤ (Nat.ceil S : ℝ) := Nat.le_ceil S
    have hK_eq : (K : ℝ) = 2 * ((Nat.ceil S : ℝ) + 1) := by exact_mod_cast rfl
    rw [div_lt_div_iff₀ (by exact_mod_cast hK_pos) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hstrict : S * (‖I0‖ / (K : ℝ)) < (1 / 2 : ℝ) * ‖I0‖ := by
    rw [show S * (‖I0‖ / (K : ℝ)) = (S / (K : ℝ)) * ‖I0‖ by ring]
    exact mul_lt_mul_of_pos_right hSK hI0_pos
  linarith
