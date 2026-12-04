import OMAStatements.S_arxiv_2304_04823

open MeasureTheory Filter Topology Real

namespace OMA.X_arxiv_2304_04823
open OMA.S_arxiv_2304_04823

theorem hasDerivAt_tanh' (x : ℝ) : HasDerivAt Real.tanh (sechSq x) x := by
  have h : Real.tanh = fun y => Real.sinh y / Real.cosh y := by
    funext y; exact Real.tanh_eq_sinh_div_cosh y
  rw [h]
  have := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  refine this.congr_deriv ?_
  unfold sechSq
  have := Real.cosh_sq_sub_sinh_sq x
  rw [← this]; ring

theorem sechSq_eq (x : ℝ) : sechSq x = 1 - Real.tanh x ^ 2 := by
  rw [sechSq, Real.tanh_eq_sinh_div_cosh, div_pow]
  have hc := (Real.cosh_pos x).ne'
  have := Real.cosh_sq_sub_sinh_sq x
  field_simp
  linarith

theorem sechSq_nonneg (x : ℝ) : 0 ≤ sechSq x := by rw [sechSq]; positivity

theorem sechSq_le_one (x : ℝ) : sechSq x ≤ 1 := by
  rw [sechSq_eq]; nlinarith [sq_nonneg (Real.tanh x)]

theorem tanh_tendsto_top : Tendsto Real.tanh atTop (𝓝 1) := by
  have h : ∀ x, Real.tanh x = (1 - Real.exp (-x) ^ 2) / (1 + Real.exp (-x) ^ 2) := by
    intro x
    rw [Real.tanh_eq, Real.exp_neg]
    have := Real.exp_pos x
    field_simp
  rw [show Real.tanh = _ from funext h]
  have h0 : Tendsto (fun x => Real.exp (-x)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have := ((tendsto_const_nhds (x := (1:ℝ))).sub (h0.pow 2)).div
    ((tendsto_const_nhds (x := (1:ℝ))).add (h0.pow 2)) (by norm_num)
  convert this using 2 <;> norm_num

theorem tanh_tendsto_bot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have h : ∀ x, Real.tanh x = (Real.exp x ^ 2 - 1) / (Real.exp x ^ 2 + 1) := by
    intro x
    rw [Real.tanh_eq, Real.exp_neg]
    have := Real.exp_pos x
    field_simp
  rw [show Real.tanh = _ from funext h]
  have h0 : Tendsto (fun x => Real.exp x) atBot (𝓝 0) := Real.tendsto_exp_atBot
  have := ((h0.pow 2).sub (tendsto_const_nhds (x := (1:ℝ)))).div
    ((h0.pow 2).add (tendsto_const_nhds (x := (1:ℝ)))) (by norm_num)
  convert this using 2 <;> norm_num

theorem sechSq_integrable : Integrable sechSq := by
  have hIoi : IntegrableOn sechSq (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hasDerivAt_tanh' x)
      (fun x _ => sechSq_nonneg x) tanh_tendsto_top
  have heven : sechSq ∘ (Neg.neg : ℝ → ℝ) = sechSq := by
    funext x; simp [sechSq, Real.cosh_neg]
  have hIic : IntegrableOn sechSq (Set.Iic 0) := by
    have hIci : IntegrableOn sechSq (Set.Ici 0) :=
      (integrableOn_Ici_iff_integrableOn_Ioi (f := sechSq) (b := 0) (hb := by simp)).2 hIoi
    have := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := sechSq) (s := Set.Ici 0)).2 hIci
    have hs : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ici 0 = Set.Iic 0 := by ext; simp
    rw [hs, heven] at this
    exact this
  have := hIic.union hIoi
  rw [Set.Iic_union_Ioi, integrableOn_univ] at this
  exact this

theorem sechSq_continuous : Continuous sechSq := by
  unfold sechSq
  exact Continuous.div continuous_const (Real.continuous_cosh.pow 2) (fun x => by positivity)

end OMA.X_arxiv_2304_04823

open OMA.S_arxiv_2304_04823 OMA.X_arxiv_2304_04823 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2304_04823.main := by
  intro ε
  set A : ℝ := 1 - 4 * ε ^ 2
  set B : ℝ := 6 * ε ^ 2
  set C : ℝ := -(1 + 2 * ε ^ 2) / 2
  set D : ℝ := (3 / 2) * ε ^ 2
  have hform : indexIntegrand ε = fun x => sechSq x * ((A + B * sechSq x) * (C + D * sechSq x)) := by
    funext x; simp only [indexIntegrand, A, B, C, D]; ring
  have hint : Integrable (indexIntegrand ε) := by
    rw [hform]
    refine Integrable.mono' (sechSq_integrable.const_mul ((|A| + |B|) * (|C| + |D|))) ?_ ?_
    · have hc := sechSq_continuous
      exact (hc.mul (((continuous_const).add (continuous_const.mul hc)).mul
        ((continuous_const).add (continuous_const.mul hc)))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      have h0 := sechSq_nonneg x
      have h1 := sechSq_le_one x
      have e1 : |A + B * sechSq x| ≤ |A| + |B| := by
        calc |A + B * sechSq x| ≤ |A| + |B * sechSq x| := abs_add_le _ _
          _ = |A| + |B| * sechSq x := by rw [abs_mul, abs_of_nonneg h0]
          _ ≤ |A| + |B| := by nlinarith [abs_nonneg B]
      have e2 : |C + D * sechSq x| ≤ |C| + |D| := by
        calc |C + D * sechSq x| ≤ |C| + |D * sechSq x| := abs_add_le _ _
          _ = |C| + |D| * sechSq x := by rw [abs_mul, abs_of_nonneg h0]
          _ ≤ |C| + |D| := by nlinarith [abs_nonneg D]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h0]
      have := mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
      nlinarith [abs_nonneg (A + B * sechSq x), abs_nonneg (C + D * sechSq x)]
  refine ⟨hint, ?_⟩
  let Q : ℝ → ℝ := fun t => A * C * t + (A * D + B * C) * (t - t ^ 3 / 3) +
    B * D * (t - 2 * t ^ 3 / 3 + t ^ 5 / 5)
  have hQc : Continuous Q := by fun_prop
  have hderiv : ∀ x, HasDerivAt (fun x => Q (Real.tanh x)) (indexIntegrand ε x) x := by
    intro x
    have hT := hasDerivAt_tanh' x
    have h3 := hT.pow 3
    have h5 := hT.pow 5
    have := ((hT.const_mul (A * C)).add ((hT.sub (h3.div_const 3)).const_mul (A * D + B * C))).add
      (((hT.sub ((h3.const_mul 2).div_const 3)).add (h5.div_const 5)).const_mul (B * D))
    refine this.congr_deriv ?_
    rw [hform]
    simp only [sechSq_eq]
    push_cast
    ring
  rw [integral_of_hasDerivAt_of_tendsto hderiv hint
    ((hQc.tendsto (-1)).comp tanh_tendsto_bot) ((hQc.tendsto 1).comp tanh_tendsto_top)]
  simp only [Q, A, B, C, D]
  ring
