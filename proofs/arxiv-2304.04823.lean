import OMAStatements.S_arxiv_2304_04823

open MeasureTheory Filter Topology

namespace OMA.Aux

noncomputable def T (x : ℝ) : ℝ := 1 - 2 / (Real.exp (2 * x) + 1)

lemma sechSq_eq (x : ℝ) :
    OMA.S_arxiv_2304_04823.sechSq x = 4 * Real.exp (2 * x) / (Real.exp (2 * x) + 1) ^ 2 := by
  unfold OMA.S_arxiv_2304_04823.sechSq
  rw [Real.cosh_eq]
  have h1 : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos x
  have hq := Real.exp_pos (-x)
  rw [h1]
  field_simp
  have : Real.exp (-x) = (Real.exp x)⁻¹ := by rw [Real.exp_neg]
  rw [this]
  field_simp
  ring

lemma one_sub_T_sq (x : ℝ) : 1 - T x ^ 2 = OMA.S_arxiv_2304_04823.sechSq x := by
  rw [sechSq_eq, T]
  have := Real.exp_pos (2 * x)
  field_simp
  ring

lemma hasDerivAt_T (x : ℝ) : HasDerivAt T (OMA.S_arxiv_2304_04823.sechSq x) x := by
  have hp := Real.exp_pos (2 * x)
  have h1 : HasDerivAt (fun x => Real.exp (2 * x) + 1) (Real.exp (2 * x) * 2) x := by
    have := ((hasDerivAt_id x).const_mul 2).exp
    simpa using this.add_const 1
  have h2 := (h1.inv (by positivity)).const_mul 2
  have h3 := h2.const_sub 1
  have e : T = fun x => 1 - 2 * (fun x => Real.exp (2 * x) + 1)⁻¹ x := by
    ext; simp [T, div_eq_mul_inv]
  rw [e]
  refine h3.congr_deriv ?_
  rw [sechSq_eq]; field_simp; ring

lemma T_top : Tendsto T atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => Real.exp (2 * x) + 1) atTop atTop := by
    apply tendsto_atTop_add_const_right
    exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
  have := (h.inv_tendsto_atTop).const_mul 2
  have := this.const_sub 1
  have e : T = fun x => 1 - 2 * (Real.exp (2 * x) + 1)⁻¹ := by ext; simp [T, div_eq_mul_inv]
  rw [e]; simpa using this

lemma T_bot : Tendsto T atBot (𝓝 (-1)) := by
  have h : Tendsto (fun x : ℝ => Real.exp (2 * x) + 1) atBot (𝓝 (0 + 1)) := by
    apply Tendsto.add_const
    exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num))
  have h2 : Tendsto (fun x : ℝ => 1 - 2 / (Real.exp (2 * x) + 1)) atBot (𝓝 (1 - 2 / (0 + 1))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div h (by norm_num))
  norm_num at h2
  exact h2

lemma sechSq_nonneg (x : ℝ) : 0 ≤ OMA.S_arxiv_2304_04823.sechSq x := by
  unfold OMA.S_arxiv_2304_04823.sechSq; positivity

lemma sechSq_le_one (x : ℝ) : OMA.S_arxiv_2304_04823.sechSq x ≤ 1 := by
  unfold OMA.S_arxiv_2304_04823.sechSq
  have := Real.one_le_cosh x
  rw [div_le_one (by positivity)]; nlinarith

lemma sechSq_le (x : ℝ) : OMA.S_arxiv_2304_04823.sechSq x ≤ (1 + x ^ 2)⁻¹ := by
  unfold OMA.S_arxiv_2304_04823.sechSq
  have hc := Real.cosh_sq' x
  have hs : x ^ 2 ≤ Real.sinh x ^ 2 := by
    rcases le_total 0 x with h | h
    · have := Real.self_le_sinh_iff.mpr h; nlinarith
    · have := Real.sinh_le_self_iff.mpr h; nlinarith
  rw [one_div]
  apply inv_anti₀ (by positivity)
  linarith

lemma continuous_sechSq : Continuous OMA.S_arxiv_2304_04823.sechSq := by
  unfold OMA.S_arxiv_2304_04823.sechSq
  apply Continuous.div continuous_const (by fun_prop)
  intro x; have := Real.cosh_pos x; positivity

lemma integrable_sechSq : Integrable OMA.S_arxiv_2304_04823.sechSq := by
  refine integrable_inv_one_add_sq.mono' continuous_sechSq.aestronglyMeasurable ?_
  refine Eventually.of_forall (fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sechSq_nonneg x)]
  exact sechSq_le x

end OMA.Aux

open OMA.Aux in
theorem OMA.solution : type_of% @OMA.S_arxiv_2304_04823.main := by
  intro ε
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 - 4 * ε ^ 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 6 * ε ^ 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = -(1 + 2 * ε ^ 2) / 2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (3 / 2) * ε ^ 2 := ⟨_, rfl⟩
  have hform : OMA.S_arxiv_2304_04823.indexIntegrand ε = fun x =>
      (a * c + (a * d + b * c) * OMA.S_arxiv_2304_04823.sechSq x
        + b * d * OMA.S_arxiv_2304_04823.sechSq x ^ 2) * OMA.S_arxiv_2304_04823.sechSq x := by
    ext x; unfold OMA.S_arxiv_2304_04823.indexIntegrand; subst ha hb hc hd; ring
  have hint : Integrable (OMA.S_arxiv_2304_04823.indexIntegrand ε) := by
    rw [hform]
    refine integrable_sechSq.bdd_mul (c := |a * c| + |a * d + b * c| + |b * d|)
      (by exact (by have := continuous_sechSq; fun_prop : Continuous fun x => a * c + (a * d + b * c) * OMA.S_arxiv_2304_04823.sechSq x
        + b * d * OMA.S_arxiv_2304_04823.sechSq x ^ 2).aestronglyMeasurable) ?_
    refine Eventually.of_forall (fun x => ?_)
    have h0 := sechSq_nonneg x
    have h1 := sechSq_le_one x
    rw [Real.norm_eq_abs]
    calc _ ≤ |a * c| + |(a * d + b * c) * OMA.S_arxiv_2304_04823.sechSq x|
          + |b * d * OMA.S_arxiv_2304_04823.sechSq x ^ 2| := abs_add_three _ _ _
      _ ≤ _ := by
        have e1 : |(a * d + b * c) * OMA.S_arxiv_2304_04823.sechSq x| =
            |a * d + b * c| * OMA.S_arxiv_2304_04823.sechSq x := by
          rw [abs_mul, abs_of_nonneg h0]
        have e2 : |b * d * OMA.S_arxiv_2304_04823.sechSq x ^ 2| =
            |b * d| * OMA.S_arxiv_2304_04823.sechSq x ^ 2 := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg h0 2)]
        have : OMA.S_arxiv_2304_04823.sechSq x ^ 2 ≤ 1 := by nlinarith
        rw [e1, e2]
        nlinarith [abs_nonneg (a * d + b * c), abs_nonneg (b * d),
          mul_le_mul_of_nonneg_left h1 (abs_nonneg (a * d + b * c)),
          mul_le_mul_of_nonneg_left this (abs_nonneg (b * d))]
  refine ⟨hint, ?_⟩
  let P : ℝ → ℝ := fun t => a * c * t + (a * d + b * c) * (t - t ^ 3 / 3)
      + b * d * (t - 2 * t ^ 3 / 3 + t ^ 5 / 5)
  have hP : Continuous P := by fun_prop
  have hderiv : ∀ x, HasDerivAt (fun x => P (T x)) (OMA.S_arxiv_2304_04823.indexIntegrand ε x) x := by
    intro x
    have hT := hasDerivAt_T x
    have h : HasDerivAt (fun x => P (T x))
        ((a * c * 1 + (a * d + b * c) * (1 - 3 * T x ^ 2 / 3)
          + b * d * (1 - 2 * (3 * T x ^ 2) / 3 + 5 * T x ^ 4 / 5)) *
          OMA.S_arxiv_2304_04823.sechSq x) x := by
      have := (((hT.const_mul (a * c)).add ((hT.sub ((hT.pow 3).div_const 3)).const_mul (a * d + b * c))).add
        (((hT.sub (((hT.pow 3).const_mul 2).div_const 3)).add ((hT.pow 5).div_const 5)).const_mul (b * d)))
      refine this.congr_deriv ?_
      push_cast
      ring
    convert h using 1
    rw [hform]
    simp only
    rw [← one_sub_T_sq]
    ring
  rw [integral_of_hasDerivAt_of_tendsto hderiv hint
    ((hP.tendsto _).comp T_bot) ((hP.tendsto _).comp T_top)]
  simp only [P]
  subst ha hb hc hd
  ring
