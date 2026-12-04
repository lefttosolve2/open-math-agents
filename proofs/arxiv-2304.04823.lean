import OMAStatements.S_arxiv_2304_04823

namespace OMA.P_arxiv_2304_04823

open OMA.S_arxiv_2304_04823 MeasureTheory Filter
open scoped Topology

theorem solution : type_of% @OMA.S_arxiv_2304_04823.main := by
  intro ε
  -- Key facts about tanh and sechSq:
  have hcosh_pos : ∀ x : ℝ, 0 < Real.cosh x := Real.cosh_pos
  have hsech_eq : ∀ x : ℝ, sechSq x = 1 - Real.tanh x ^ 2 := by
    intro x
    unfold sechSq
    rw [Real.tanh_eq_sinh_div_cosh, div_pow]
    have hc : Real.cosh x ≠ 0 := (hcosh_pos x).ne'
    have hcs : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
    field_simp [hc]
    linarith
  have htanh_deriv : ∀ x : ℝ, HasDerivAt Real.tanh (sechSq x) x := by
    intro x
    have hc : Real.cosh x ≠ 0 := (hcosh_pos x).ne'
    have h1 : HasDerivAt (fun t => Real.sinh t / Real.cosh t)
        ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
      (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
    have h2 : (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 =
        sechSq x := by
      unfold sechSq
      have hcs := Real.cosh_sq_sub_sinh_sq x
      rw [← sq, ← sq, hcs]
    rw [h2] at h1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t => Real.tanh_eq_sinh_div_cosh t)
  have htanh_top : Tendsto Real.tanh atTop (𝓝 1) := by
    have h1 : Real.tanh = fun x : ℝ => (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)) := by
      ext x
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
      have hexp : Real.exp (-2 * x) = Real.exp (-x) / Real.exp x := by
        rw [← Real.exp_sub]; congr 1; ring
      rw [hexp]
      field_simp [hne]
    rw [h1]
    have h0 : Tendsto (fun x : ℝ => Real.exp (-2 * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
    have hlim1 : (1 - (0 : ℝ)) / (1 + 0) = 1 := by norm_num
    have hnum : Tendsto (fun x : ℝ => 1 - Real.exp (-2 * x)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h0
    have hden : Tendsto (fun x : ℝ => 1 + Real.exp (-2 * x)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add h0
    have hdiv : Tendsto (fun x : ℝ => (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)))
        atTop (𝓝 ((1 - 0) / (1 + 0))) := hnum.div hden (by norm_num)
    rwa [hlim1] at hdiv
  have htanh_bot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
    have h1 : Real.tanh = fun x : ℝ => - Real.tanh (-x) := by
      ext x; rw [Real.tanh_neg, neg_neg]
    rw [h1]
    exact (htanh_top.comp tendsto_neg_atBot_atTop).neg
  -- Antiderivatives for sech^2, sech^4, sech^6!
  let c1 : ℝ := -(1 - 4 * ε ^ 2) * (1 + 2 * ε ^ 2) / 2
  let c2 : ℝ := (3 / 2) * ε ^ 2 * (1 - 4 * ε ^ 2) - 3 * ε ^ 2 * (1 + 2 * ε ^ 2)
  let c3 : ℝ := 9 * ε ^ 4
  have hdecomp : ∀ x : ℝ, indexIntegrand ε x =
      c1 * sechSq x + c2 * sechSq x ^ 2 + c3 * sechSq x ^ 3 := by
    intro x
    unfold indexIntegrand
    dsimp only [c1, c2, c3]
    ring
  let F : ℝ → ℝ := fun x =>
    c1 * Real.tanh x + c2 * (Real.tanh x - Real.tanh x ^ 3 / 3) +
      c3 * (Real.tanh x - (2 / 3) * Real.tanh x ^ 3 + (1 / 5) * Real.tanh x ^ 5)
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (indexIntegrand ε x) x := by
    intro x
    have ht := htanh_deriv x
    have ht3 : HasDerivAt (fun t => Real.tanh t ^ 3) (3 * Real.tanh x ^ 2 * sechSq x) x :=
      ((hasDerivAt_pow 3 (Real.tanh x)).comp x ht).congr_deriv (by ring)
    have ht5 : HasDerivAt (fun t => Real.tanh t ^ 5) (5 * Real.tanh x ^ 4 * sechSq x) x :=
      ((hasDerivAt_pow 5 (Real.tanh x)).comp x ht).congr_deriv (by ring)
    have h1 : HasDerivAt (fun t => c1 * Real.tanh t) (c1 * sechSq x) x := ht.const_mul c1
    have h2 : HasDerivAt (fun t => c2 * (Real.tanh t - Real.tanh t ^ 3 / 3))
        (c2 * (sechSq x - 3 * Real.tanh x ^ 2 * sechSq x / 3)) x :=
      (ht.sub (ht3.div_const 3)).const_mul c2
    have h3 : HasDerivAt (fun t => c3 * (Real.tanh t - (2 / 3) * Real.tanh t ^ 3 + (1 / 5) * Real.tanh t ^ 5))
        (c3 * (sechSq x - (2 / 3) * (3 * Real.tanh x ^ 2 * sechSq x) +
          (1 / 5) * (5 * Real.tanh x ^ 4 * sechSq x))) x :=
      ((ht.sub (ht3.const_mul (2 / 3))).add (ht5.const_mul (1 / 5))).const_mul c3
    refine ((h1.add h2).add h3).congr_deriv ?_
    rw [hdecomp x, hsech_eq x]
    ring
  have hsech_cont : Continuous sechSq := by
    unfold sechSq
    fun_prop (disch := intro x; exact pow_ne_zero 2 (hcosh_pos x).ne')
  have hsech_int : Integrable sechSq := by
    have hpos_int : IntegrableOn sechSq (Set.Ioi 0) := by
      have hexp : IntegrableOn (fun x : ℝ => (4 : ℝ) * Real.exp ((-2 : ℝ) * x)) (Set.Ioi 0) :=
        (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul 4
      refine hexp.mono' hsech_cont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold sechSq; positivity)]
      unfold sechSq
      have hge : Real.exp x / 2 ≤ Real.cosh x := by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-x)]
      have hge2 : Real.exp x ^ 2 / 4 ≤ Real.cosh x ^ 2 := by nlinarith [Real.exp_pos x]
      have hexp2 : Real.exp ((-2 : ℝ) * x) = (Real.exp x ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) * x = -(x + x) by ring, Real.exp_neg, Real.exp_add, sq]
      rw [hexp2, one_div]
      have hpos2 : 0 < Real.exp x ^ 2 / 4 := by positivity
      calc (Real.cosh x ^ 2)⁻¹ ≤ (Real.exp x ^ 2 / 4)⁻¹ := inv_anti₀ hpos2 hge2
        _ = 4 * (Real.exp x ^ 2)⁻¹ := by field_simp
    have hneg_int : IntegrableOn sechSq (Set.Iic 0) := by
      have hexp : IntegrableOn (fun x : ℝ => (4 : ℝ) * Real.exp ((2 : ℝ) * x)) (Set.Iic 0) :=
        (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 2) 0).const_mul 4
      refine hexp.mono' hsech_cont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold sechSq; positivity)]
      unfold sechSq
      have hge : Real.exp (-x) / 2 ≤ Real.cosh x := by
        rw [Real.cosh_eq]; linarith [Real.exp_pos x]
      have hge2 : Real.exp (-x) ^ 2 / 4 ≤ Real.cosh x ^ 2 := by nlinarith [Real.exp_pos (-x)]
      have hexp2 : Real.exp ((2 : ℝ) * x) = (Real.exp (-x) ^ 2)⁻¹ := by
        rw [sq, ← Real.exp_add, ← Real.exp_neg]; congr 1; ring
      rw [hexp2, one_div]
      have hpos2 : 0 < Real.exp (-x) ^ 2 / 4 := by positivity
      calc (Real.cosh x ^ 2)⁻¹ ≤ (Real.exp (-x) ^ 2 / 4)⁻¹ := inv_anti₀ hpos2 hge2
        _ = 4 * (Real.exp (-x) ^ 2)⁻¹ := by field_simp
    have hunion : IntegrableOn sechSq (Set.Iic 0 ∪ Set.Ioi 0) := hneg_int.union hpos_int
    rw [Set.Iic_union_Ioi] at hunion
    exact integrableOn_univ.mp hunion
  have hsech_le1 : ∀ x : ℝ, sechSq x ≤ 1 := by
    intro x
    unfold sechSq
    have h1 : 1 ≤ Real.cosh x := Real.one_le_cosh x
    have h2 : 1 ≤ Real.cosh x ^ 2 := by nlinarith
    exact div_le_one_of_le₀ h2 (by positivity)
  have hint : Integrable (indexIntegrand ε) := by
    have hcont : Continuous (indexIntegrand ε) := by
      unfold indexIntegrand sechSq
      fun_prop (disch := intro x; exact pow_ne_zero 2 (hcosh_pos x).ne')
    refine Integrable.mono' (hsech_int.const_mul (|c1| + |c2| + |c3|))
      hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, hdecomp x]
    have hs0 : 0 ≤ sechSq x := by unfold sechSq; positivity
    have hs1 : sechSq x ≤ 1 := hsech_le1 x
    have hs2 : sechSq x ^ 2 ≤ sechSq x := by nlinarith
    have hs3 : sechSq x ^ 3 ≤ sechSq x := by nlinarith
    calc |c1 * sechSq x + c2 * sechSq x ^ 2 + c3 * sechSq x ^ 3|
        ≤ |c1 * sechSq x + c2 * sechSq x ^ 2| + |c3 * sechSq x ^ 3| := abs_add_le _ _
      _ ≤ |c1 * sechSq x| + |c2 * sechSq x ^ 2| + |c3 * sechSq x ^ 3| := by
          linarith [abs_add_le (c1 * sechSq x) (c2 * sechSq x ^ 2)]
      _ = |c1| * sechSq x + |c2| * sechSq x ^ 2 + |c3| * sechSq x ^ 3 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_nonneg (sq_nonneg (sechSq x)),
            abs_of_nonneg (pow_nonneg hs0 3)]
      _ ≤ |c1| * sechSq x + |c2| * sechSq x + |c3| * sechSq x := by
          nlinarith [abs_nonneg c2, abs_nonneg c3]
      _ = (|c1| + |c2| + |c3|) * sechSq x := by ring
  refine ⟨hint, ?_⟩
  have hF_top : Tendsto F atTop (𝓝 (c1 * 1 + c2 * (2 / 3) + c3 * (8 / 15))) := by
    have h1 := htanh_top.const_mul c1
    have h2 := (htanh_top.sub ((htanh_top.pow 3).div_const 3)).const_mul c2
    have h3 := ((htanh_top.sub ((htanh_top.pow 3).const_mul (2 / 3))).add
      ((htanh_top.pow 5).const_mul (1 / 5))).const_mul c3
    have hsum := (h1.add h2).add h3
    convert hsum using 2
    ring
  have hF_bot : Tendsto F atBot (𝓝 (-(c1 * 1 + c2 * (2 / 3) + c3 * (8 / 15)))) := by
    have h1 := htanh_bot.const_mul c1
    have h2 := (htanh_bot.sub ((htanh_bot.pow 3).div_const 3)).const_mul c2
    have h3 := ((htanh_bot.sub ((htanh_bot.pow 3).const_mul (2 / 3))).add
      ((htanh_bot.pow 5).const_mul (1 / 5))).const_mul c3
    have hsum := (h1.add h2).add h3
    convert hsum using 2
    ring
  rw [integral_of_hasDerivAt_of_tendsto hF_deriv hint hF_bot hF_top]
  dsimp only [c1, c2, c3]
  ring

end OMA.P_arxiv_2304_04823

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_04823.main :=
  OMA.P_arxiv_2304_04823.solution
