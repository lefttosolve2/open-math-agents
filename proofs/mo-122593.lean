import OMAStatements.S_mo_122593
import Mathlib

namespace OMA.B122593

open MeasureTheory Complex Set

noncomputable def PP (y t : ℝ) : ℝ := 1 / (1 + (y - t) ^ 2)

noncomputable def QQ (y t : ℝ) : ℝ := (y - t) / (1 + (y - t) ^ 2)

noncomputable def gg (t : ℝ) : ℝ :=
  Set.indicator (Icc (-1) 1) (fun _ => (1 / 4 : ℝ)) t +
    Set.indicator (Icc (-1000) 1000) (fun _ => (1 / 4000 : ℝ)) t

theorem den_ne (y t : ℝ) : (1 : ℂ) + (y : ℂ) * I - (t : ℂ) * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem inv_form (y t : ℝ) :
    ((1 : ℂ) + (y : ℂ) * I - (t : ℂ) * I)⁻¹ = (PP y t : ℂ) - I * (QQ y t : ℂ) := by
  apply inv_eq_of_mul_eq_one_right
  have h : (1 + (y - t) ^ 2 : ℝ) ≠ 0 := by positivity
  have r1 : PP y t + (y - t) * QQ y t = 1 := by unfold PP QQ; field_simp <;> ring
  have r2 : (y - t) * PP y t - QQ y t = 0 := by unfold PP QQ; field_simp <;> ring
  have eP : (PP y t : ℂ) + ((y : ℂ) - t) * (QQ y t : ℂ) = 1 := by exact_mod_cast r1
  have eQ : ((y : ℂ) - t) * (PP y t : ℂ) - (QQ y t : ℂ) = 0 := by exact_mod_cast r2
  linear_combination eP + I * eQ - ((y : ℂ) - t) * (QQ y t : ℂ) * Complex.I_sq

theorem cont_PP (y : ℝ) : Continuous (PP y) := by
  unfold PP
  exact continuous_const.div (by fun_prop) (fun t => by positivity)

theorem cont_QQ (y : ℝ) : Continuous (QQ y) := by
  unfold QQ
  exact (by fun_prop : Continuous fun t : ℝ => y - t).div (by fun_prop) (fun t => by positivity)

theorem int_piece (y c d C : ℝ) (hcd : c ≤ d) :
    ∫ t in Icc c d, (C : ℂ) / (1 + (y : ℂ) * I - (t : ℂ) * I) =
      (C : ℂ) * ((↑(∫ t in c..d, PP y t) : ℂ) - I * ↑(∫ t in c..d, QQ y t)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd]
  have e : ∀ t : ℝ, (C : ℂ) / (1 + (y : ℂ) * I - (t : ℂ) * I) =
      (C : ℂ) * ((PP y t : ℂ) - I * (QQ y t : ℂ)) := by
    intro t
    rw [div_eq_mul_inv, inv_form]
  simp_rw [e]
  have h1 : IntervalIntegrable (fun t => (PP y t : ℂ)) volume c d :=
    (Complex.continuous_ofReal.comp (cont_PP y)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t => I * (QQ y t : ℂ)) volume c d :=
    (continuous_const.mul (Complex.continuous_ofReal.comp (cont_QQ y))).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal]

theorem cont_k (y C : ℝ) : Continuous (fun t : ℝ => (C : ℂ) / (1 + (y : ℂ) * I - (t : ℂ) * I)) :=
  continuous_const.div (by fun_prop) (den_ne y)

theorem disp_eq (y : ℝ) : OMA.S_mo_122593.dispersion gg (1 + (y : ℂ) * I) =
    ((1 / 4 : ℝ) : ℂ) * ((↑(∫ t in (-1 : ℝ)..1, PP y t) : ℂ) - I * ↑(∫ t in (-1 : ℝ)..1, QQ y t)) +
    ((1 / 4000 : ℝ) : ℂ) * ((↑(∫ t in (-1000 : ℝ)..1000, PP y t) : ℂ) -
      I * ↑(∫ t in (-1000 : ℝ)..1000, QQ y t)) := by
  unfold OMA.S_mo_122593.dispersion
  have hpt : ∀ t : ℝ, ((gg t : ℝ) : ℂ) / (1 + (y : ℂ) * I - (t : ℂ) * I) =
      Set.indicator (Icc (-1 : ℝ) 1) (fun t : ℝ => ((1 / 4 : ℝ) : ℂ) / (1 + (y : ℂ) * I - (t : ℂ) * I)) t +
      Set.indicator (Icc (-1000 : ℝ) 1000)
        (fun t : ℝ => ((1 / 4000 : ℝ) : ℂ) / (1 + (y : ℂ) * I - (t : ℂ) * I)) t := by
    intro t
    unfold gg
    simp only [Set.indicator]
    split_ifs <;> push_cast <;> ring
  simp_rw [hpt]
  rw [integral_add, integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc,
    int_piece _ _ _ _ (by norm_num), int_piece _ _ _ _ (by norm_num)]
  · exact (integrable_indicator_iff measurableSet_Icc).2 ((cont_k y _).continuousOn.integrableOn_Icc)
  · exact (integrable_indicator_iff measurableSet_Icc).2 ((cont_k y _).continuousOn.integrableOn_Icc)

theorem int_P (y c d : ℝ) : ∫ t in c..d, PP y t = Real.arctan (y - c) - Real.arctan (y - d) := by
  have hd : ∀ t ∈ uIcc c d, HasDerivAt (fun t => -Real.arctan (y - t)) (PP y t) t := by
    intro t _
    have h1 := ((Real.hasDerivAt_arctan (y - t)).comp t ((hasDerivAt_id t).const_sub y)).neg
    refine h1.congr_deriv ?_
    unfold PP
    simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((cont_PP y).intervalIntegrable _ _)]
  ring

theorem int_Q (y c d : ℝ) : ∫ t in c..d, QQ y t =
    (Real.log (1 + (y - c) ^ 2) - Real.log (1 + (y - d) ^ 2)) / 2 := by
  have hd : ∀ t ∈ uIcc c d, HasDerivAt (fun t => -Real.log (1 + (y - t) ^ 2) / 2) (QQ y t) t := by
    intro t _
    have hpos : (1 + (y - t) ^ 2 : ℝ) ≠ 0 := by positivity
    have hin : HasDerivAt (fun t => 1 + (y - t) ^ 2) (2 * (y - t) * (-1)) t := by
      have := (((hasDerivAt_id t).const_sub y).pow 2).const_add 1
      refine this.congr_deriv ?_
      norm_num [id]
    have h1 := ((hin.log hpos).neg).div_const 2
    refine h1.congr_deriv ?_
    unfold QQ
    field_simp <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((cont_QQ y).intervalIntegrable _ _)]
  ring

theorem re_inv (p q : ℝ) : (((p : ℂ) - I * (q : ℂ))⁻¹).re = p / (p ^ 2 + q ^ 2) := by
  rw [Complex.inv_re, Complex.normSq_apply]
  simp
  ring

theorem combine (a b c d : ℝ) :
    ((1 / 4 : ℝ) : ℂ) * ((a : ℂ) - I * (b : ℂ)) + ((1 / 4000 : ℝ) : ℂ) * ((c : ℂ) - I * (d : ℂ)) =
      ((1 / 4 * a + 1 / 4000 * c : ℝ) : ℂ) - I * ((1 / 4 * b + 1 / 4000 * d : ℝ) : ℂ) := by
  push_cast
  ring

theorem gg_nonneg (t : ℝ) : 0 ≤ gg t := by
  unfold gg
  apply add_nonneg <;> apply Set.indicator_nonneg <;> intro _ _ <;> norm_num

theorem gg_int : Integrable gg := by
  unfold gg
  apply Integrable.add
  · exact (integrable_indicator_iff measurableSet_Icc).2 (continuous_const.continuousOn.integrableOn_Icc)
  · exact (integrable_indicator_iff measurableSet_Icc).2 (continuous_const.continuousOn.integrableOn_Icc)

theorem gg_one : (∫ t, gg t) = 1 := by
  unfold gg
  rw [integral_add, integral_indicator_const _ measurableSet_Icc,
    integral_indicator_const _ measurableSet_Icc]
  · rw [Real.volume_real_Icc_of_le (by norm_num), Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  · exact (integrable_indicator_iff measurableSet_Icc).2 (continuous_const.continuousOn.integrableOn_Icc)
  · exact (integrable_indicator_iff measurableSet_Icc).2 (continuous_const.continuousOn.integrableOn_Icc)

theorem gg_even (t : ℝ) : gg (-t) = gg t := by
  unfold gg
  simp only [Set.indicator, Set.mem_Icc]
  congr 1
  · by_cases h : -1 ≤ t ∧ t ≤ 1
    · rw [if_pos h, if_pos ⟨by linarith, by linarith⟩]
    · rw [if_neg h, if_neg (fun h' => h ⟨by linarith [h'.2], by linarith [h'.1]⟩)]
  · by_cases h : -1000 ≤ t ∧ t ≤ 1000
    · rw [if_pos h, if_pos ⟨by linarith, by linarith⟩]
    · rw [if_neg h, if_neg (fun h' => h ⟨by linarith [h'.2], by linarith [h'.1]⟩)]

theorem ind_anti (a c s t : ℝ) (hc : 0 ≤ c) (hs : 0 ≤ s) (hst : s ≤ t) :
    Set.indicator (Icc (-a) a) (fun _ => c) t ≤ Set.indicator (Icc (-a) a) (fun _ => c) s := by
  by_cases ht1 : t ∈ Icc (-a) a
  · have hs1 : s ∈ Icc (-a) a := ⟨by linarith [ht1.1, ht1.2], by linarith [ht1.2]⟩
    rw [Set.indicator_apply, if_pos ht1, Set.indicator_apply, if_pos hs1]
  · rw [Set.indicator_apply, if_neg ht1]
    exact Set.indicator_nonneg (fun _ _ => hc) _

theorem gg_anti : AntitoneOn gg (Ici 0) := by
  intro s hs t ht hst
  simp only [Set.mem_Ici] at hs ht
  unfold gg
  apply add_le_add
  · exact ind_anti 1 (1 / 4) s t (by norm_num) hs hst
  · exact ind_anti 1000 (1 / 4000) s t (by norm_num) hs hst

theorem final_arith (A B C E At Lg : ℝ) (hA : 1 ≤ A) (hB : 0 ≤ B) (hC0 : 0 ≤ C)
    (hC1 : C ≤ 2 / (1 + 499 ^ 2)) (hE0 : 0 ≤ E) (hE1 : E ≤ 2 / 499) (hAt0 : 3 / 2 ≤ At)
    (hAt1 : At ≤ 3.15) (hL0 : 0 ≤ Lg) (hL1 : Lg ≤ 8) :
    (1 / 4 * A + 1 / 4000 * B) / ((1 / 4 * A + 1 / 4000 * B) ^ 2 + (1 / 4 * 0 + 1 / 4000 * 0) ^ 2) <
    (1 / 4 * C + 1 / 4000 * At) /
      ((1 / 4 * C + 1 / 4000 * At) ^ 2 + (1 / 4 * E + 1 / 4000 * (Lg / 2)) ^ 2) := by
  have hz : (1 / 4 * (0 : ℝ) + 1 / 4000 * 0) ^ 2 = 0 := by norm_num
  rw [hz, add_zero]
  have hp0 : 1 / 4 ≤ 1 / 4 * A + 1 / 4000 * B := by linarith
  have hR : (1 / 4 * A + 1 / 4000 * B) / (1 / 4 * A + 1 / 4000 * B) ^ 2 ≤ 4 := by
    rw [div_le_iff₀ (pow_pos (by linarith) 2)]
    nlinarith
  have c1 : 2 / (1 + 499 ^ 2 : ℝ) ≤ 1 / 100000 := by norm_num
  have c2 : 2 / (499 : ℝ) ≤ 1 / 200 := by norm_num
  have hp5lo : 3 / 8000 ≤ 1 / 4 * C + 1 / 4000 * At := by linarith
  have hp5hi : 1 / 4 * C + 1 / 4000 * At ≤ 1 / 1000 := by linarith
  have hq5lo : 0 ≤ 1 / 4 * E + 1 / 4000 * (Lg / 2) := by linarith
  have hq5hi : 1 / 4 * E + 1 / 4000 * (Lg / 2) ≤ 3 / 1000 := by linarith
  have s1 := pow_le_pow_left₀ (by linarith) hp5hi 2
  have s2 := pow_le_pow_left₀ hq5lo hq5hi 2
  have hden : 0 < (1 / 4 * C + 1 / 4000 * At) ^ 2 + (1 / 4 * E + 1 / 4000 * (Lg / 2)) ^ 2 := by
    have := pow_pos (by linarith : (0 : ℝ) < 1 / 4 * C + 1 / 4000 * At) 2
    have := sq_nonneg (1 / 4 * E + 1 / 4000 * (Lg / 2))
    linarith
  have hL : 4 < (1 / 4 * C + 1 / 4000 * At) /
      ((1 / 4 * C + 1 / 4000 * At) ^ 2 + (1 / 4 * E + 1 / 4000 * (Lg / 2)) ^ 2) := by
    rw [lt_div_iff₀ hden]
    norm_num at s1 s2
    linarith
  linarith

end OMA.B122593

open MeasureTheory Complex Set OMA.B122593 in
theorem OMA.solution : type_of% @OMA.S_mo_122593.main := by
  intro h
  have hg := h gg gg_nonneg gg_int gg_one gg_even gg_anti 500
  have e1 : OMA.S_mo_122593.dispersion gg 1 =
      OMA.S_mo_122593.dispersion gg (1 + ((0 : ℝ) : ℂ) * I) := by
    congr 1
    simp
  rw [e1, disp_eq, disp_eq, combine, combine, re_inv, re_inv] at hg
  -- quantities at y = 0
  have q0n : ∫ t in (-1 : ℝ)..1, QQ 0 t = 0 := by rw [int_Q]; norm_num
  have q0w : ∫ t in (-1000 : ℝ)..1000, QQ 0 t = 0 := by rw [int_Q]; norm_num
  have p0n : 1 ≤ ∫ t in (-1 : ℝ)..1, PP 0 t := by
    have := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
      (f := fun _ => (1 / 2 : ℝ)) (g := PP 0) intervalIntegrable_const
      ((cont_PP 0).intervalIntegrable _ _) (by
        intro t ht
        unfold PP
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [ht.1, ht.2])
    simp at this
    linarith
  have p0w : 0 ≤ ∫ t in (-1000 : ℝ)..1000, PP 0 t :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t _ => by unfold PP; positivity)
  -- quantities at y = 500
  have p5n_le : ∫ t in (-1 : ℝ)..1, PP 500 t ≤ 2 / (1 + 499 ^ 2) := by
    have := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
      (f := PP 500) (g := fun _ => (1 / (1 + 499 ^ 2) : ℝ))
      ((cont_PP 500).intervalIntegrable _ _) intervalIntegrable_const (by
        intro t ht
        unfold PP
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith [ht.1, ht.2])
    simp at this
    linarith
  have p5n_ge : 0 ≤ ∫ t in (-1 : ℝ)..1, PP 500 t :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t _ => by unfold PP; positivity)
  have q5n_le : ∫ t in (-1 : ℝ)..1, QQ 500 t ≤ 2 / 499 := by
    have := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
      (f := QQ 500) (g := fun _ => (1 / 499 : ℝ))
      ((cont_QQ 500).intervalIntegrable _ _) intervalIntegrable_const (by
        intro t ht
        unfold QQ
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [ht.1, ht.2])
    simp at this
    linarith
  have q5n_ge : 0 ≤ ∫ t in (-1 : ℝ)..1, QQ 500 t :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t ht => by
      unfold QQ
      apply div_nonneg (by linarith [ht.2]) (by positivity))
  have p5w : ∫ t in (-1000 : ℝ)..1000, PP 500 t =
      Real.arctan 1500 + Real.arctan 500 := by
    rw [int_P]
    have : (500 : ℝ) - 1000 = -500 := by norm_num
    rw [this, Real.arctan_neg]
    norm_num
  have q5w : ∫ t in (-1000 : ℝ)..1000, QQ 500 t =
      (Real.log (1 + 1500 ^ 2) - Real.log (1 + 500 ^ 2)) / 2 := by
    rw [int_Q]
    norm_num
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  have a1 : Real.arctan 1500 < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have a2 : Real.arctan 500 < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have a3 : Real.pi / 4 ≤ Real.arctan 1500 := by
    rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone (by norm_num)
  have a4 : Real.pi / 4 ≤ Real.arctan 500 := by
    rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone (by norm_num)
  have l1 : Real.log (1 + 1500 ^ 2) - Real.log (1 + 500 ^ 2) ≤ 8 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (1 + 1500 ^ 2) / (1 + 500 ^ 2))
    have h9 : (1 + 1500 ^ 2 : ℝ) / (1 + 500 ^ 2) ≤ 9 := by norm_num
    linarith
  have l2 : 0 ≤ Real.log (1 + 1500 ^ 2) - Real.log (1 + 500 ^ 2) := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 1 + 500 ^ 2) (by norm_num : (1 + 500 ^ 2 : ℝ) ≤ 1 + 1500 ^ 2)
    linarith
  rw [q0n, q0w, p5w, q5w] at hg
  exact absurd hg (not_le.mpr (final_arith _ _ _ _ _ _ p0n p0w p5n_ge p5n_le q5n_ge q5n_le
    (by linarith) (by linarith) l2 l1))
