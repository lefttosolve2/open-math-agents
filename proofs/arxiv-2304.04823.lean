import OMAStatements.S_arxiv_2304_04823
import Mathlib

open MeasureTheory Filter Topology
open OMA.S_arxiv_2304_04823

theorem aux04823_sechSq_eq (x : ℝ) : sechSq x = 1 - Real.tanh x ^ 2 := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h2 := Real.cosh_sq x
  show 1 / Real.cosh x ^ 2 = 1 - Real.tanh x ^ 2
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, eq_sub_iff_add_eq, ← add_div,
    div_eq_one_iff_eq (pow_ne_zero 2 hc)]
  linarith

theorem aux04823_sechSq_nonneg (x : ℝ) : 0 ≤ sechSq x := by
  show 0 ≤ 1 / Real.cosh x ^ 2
  positivity

theorem aux04823_sechSq_le_one (x : ℝ) : sechSq x ≤ 1 := by
  rw [aux04823_sechSq_eq]
  nlinarith [sq_nonneg (Real.tanh x)]

theorem aux04823_continuous_sechSq : Continuous sechSq := by
  show Continuous (fun x : ℝ => 1 / Real.cosh x ^ 2)
  exact continuous_const.div (Real.continuous_cosh.pow 2)
    (fun x => pow_ne_zero 2 (Real.cosh_pos x).ne')

theorem aux04823_hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (sechSq x) x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h : HasDerivAt (fun y => Real.sinh y / Real.cosh y) _ x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have hfun : (fun y => Real.sinh y / Real.cosh y) = Real.tanh := by
    funext y
    rw [Real.tanh_eq_sinh_div_cosh]
  rw [hfun] at h
  have h1 : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    have := Real.cosh_sq x
    nlinarith
  rw [h1] at h
  exact h

theorem aux04823_tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have h0 : Tendsto (fun x : ℝ => Real.exp (-(2 * x))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => 2 * x) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h2
  have h1 : Tendsto (fun x : ℝ => (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))))
      atTop (𝓝 ((1 - 0) / (1 + 0))) :=
    (tendsto_const_nhds.sub h0).div (tendsto_const_nhds.add h0) (by norm_num)
  have h2 : (fun x : ℝ => (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x)))) = Real.tanh := by
    funext x
    rw [Real.tanh_eq]
    have e : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by
      rw [← Real.exp_add]
      ring_nf
    have e2 : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add]
      simp
    have hp := Real.exp_pos x
    have hn := Real.exp_pos (-x)
    rw [e, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-2 * Real.exp (-x)) * e2
  rw [h2] at h1
  simpa using h1

theorem aux04823_tendsto_tanh_atBot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have h : Tendsto (fun x : ℝ => -Real.tanh (-x)) atBot (𝓝 (-1)) :=
    (aux04823_tendsto_tanh_atTop.comp tendsto_neg_atBot_atTop).neg
  have hfun : (fun x : ℝ => -Real.tanh (-x)) = Real.tanh := by
    funext x
    rw [Real.tanh_neg, neg_neg]
  rw [hfun] at h
  exact h

theorem aux04823_integrable_sechSq : Integrable sechSq := by
  have hcont := aux04823_continuous_sechSq
  refine integrable_of_intervalIntegral_norm_bounded (l := atTop) (a := fun i : ℝ => -i)
    (b := fun i : ℝ => i) 2 (fun i => hcont.integrableOn_Ioc) tendsto_neg_atTop_atBot tendsto_id
    (Filter.Eventually.of_forall fun i => ?_)
  have h1 : ∀ x, ‖sechSq x‖ = sechSq x := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (aux04823_sechSq_nonneg x)]
  have key : ∫ x in (-i)..i, sechSq x = Real.tanh i - Real.tanh (-i) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => aux04823_hasDerivAt_tanh x)
      (hcont.intervalIntegrable _ _)
  simp only [h1]
  rw [key]
  linarith [Real.tanh_lt_one i, Real.neg_one_lt_tanh (-i)]

theorem aux04823_hasDerivAt_G (c1 c2 c3 x : ℝ) :
    HasDerivAt (fun y => c1 * Real.tanh y + c2 * (Real.tanh y - Real.tanh y ^ 3 / 3) +
        c3 * (Real.tanh y - 2 * Real.tanh y ^ 3 / 3 + Real.tanh y ^ 5 / 5))
      (c1 * sechSq x + c2 * sechSq x ^ 2 + c3 * sechSq x ^ 3) x := by
  have ht := aux04823_hasDerivAt_tanh x
  have h : HasDerivAt (fun y => c1 * Real.tanh y + c2 * (Real.tanh y - Real.tanh y ^ 3 / 3) +
        c3 * (Real.tanh y - 2 * Real.tanh y ^ 3 / 3 + Real.tanh y ^ 5 / 5)) _ x :=
    ((ht.const_mul c1).add ((ht.sub ((ht.pow 3).div_const 3)).const_mul c2)).add
      (((ht.sub (((ht.pow 3).const_mul 2).div_const 3)).add ((ht.pow 5).div_const 5)).const_mul c3)
  convert h using 1
  simp only [aux04823_sechSq_eq]
  push_cast
  ring

theorem aux04823_tendsto_G (c1 c2 c3 L : ℝ) (l : Filter ℝ) (tb : Tendsto Real.tanh l (𝓝 L)) :
    Tendsto (fun y => c1 * Real.tanh y + c2 * (Real.tanh y - Real.tanh y ^ 3 / 3) +
        c3 * (Real.tanh y - 2 * Real.tanh y ^ 3 / 3 + Real.tanh y ^ 5 / 5)) l
      (𝓝 (c1 * L + c2 * (L - L ^ 3 / 3) + c3 * (L - 2 * L ^ 3 / 3 + L ^ 5 / 5))) :=
  ((tb.const_mul c1).add ((tb.sub ((tb.pow 3).div_const 3)).const_mul c2)).add
    (((tb.sub (((tb.pow 3).const_mul 2).div_const 3)).add ((tb.pow 5).div_const 5)).const_mul c3)

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_04823.main := by
  intro ε
  have hs := aux04823_integrable_sechSq
  have hcont := aux04823_continuous_sechSq
  have h0 := aux04823_sechSq_nonneg
  have h1 := aux04823_sechSq_le_one
  have hs2 : Integrable (fun x => sechSq x ^ 2) := by
    refine Integrable.mono' hs (hcont.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (h0 x) 2)]
    nlinarith [h0 x, h1 x]
  have hs3 : Integrable (fun x => sechSq x ^ 3) := by
    refine Integrable.mono' hs (hcont.pow 3).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (h0 x) 3)]
    have h2 : sechSq x ^ 2 ≤ 1 := by nlinarith [h0 x, h1 x]
    nlinarith [h0 x, h1 x, mul_nonneg (h0 x) (sub_nonneg.mpr h2)]
  have hfun : indexIntegrand ε = fun x =>
      (-(1 - 4 * ε ^ 2) * (1 + 2 * ε ^ 2) / 2) * sechSq x +
        ((1 - 4 * ε ^ 2) * (3 / 2) * ε ^ 2 - 3 * ε ^ 2 * (1 + 2 * ε ^ 2)) * sechSq x ^ 2 +
        (9 * ε ^ 4) * sechSq x ^ 3 := by
    funext x
    unfold indexIntegrand
    ring
  have hint : Integrable (fun x =>
      (-(1 - 4 * ε ^ 2) * (1 + 2 * ε ^ 2) / 2) * sechSq x +
        ((1 - 4 * ε ^ 2) * (3 / 2) * ε ^ 2 - 3 * ε ^ 2 * (1 + 2 * ε ^ 2)) * sechSq x ^ 2 +
        (9 * ε ^ 4) * sechSq x ^ 3) :=
    ((hs.const_mul _).add (hs2.const_mul _)).add (hs3.const_mul _)
  have hval := integral_of_hasDerivAt_of_tendsto
    (fun x => aux04823_hasDerivAt_G (-(1 - 4 * ε ^ 2) * (1 + 2 * ε ^ 2) / 2)
      ((1 - 4 * ε ^ 2) * (3 / 2) * ε ^ 2 - 3 * ε ^ 2 * (1 + 2 * ε ^ 2)) (9 * ε ^ 4) x) hint
    (aux04823_tendsto_G _ _ _ (-1) atBot aux04823_tendsto_tanh_atBot)
    (aux04823_tendsto_G _ _ _ 1 atTop aux04823_tendsto_tanh_atTop)
  rw [hfun]
  refine ⟨hint, ?_⟩
  rw [hval]
  ring
