import OMAStatements.S_arxiv_2304_04823
import Mathlib

namespace A2304P

open MeasureTheory Filter Topology OMA.S_arxiv_2304_04823

noncomputable def T (x : ℝ) : ℝ := 1 - 2 / (Real.exp (2 * x) + 1)

theorem sech_eq (x : ℝ) : sechSq x = 4 * Real.exp (2 * x) / (Real.exp (2 * x) + 1) ^ 2 := by
  have h1 : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [two_mul, Real.exp_add]
  have h2 : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  have hp : 0 < Real.exp x := Real.exp_pos x
  unfold sechSq
  rw [Real.cosh_eq, h1, h2]
  field_simp
  ring

theorem one_sub_T_sq (x : ℝ) : 1 - T x ^ 2 = sechSq x := by
  rw [sech_eq, T]
  have hp : 0 < Real.exp (2 * x) := Real.exp_pos _
  field_simp
  ring

theorem hasDerivAt_T (x : ℝ) : HasDerivAt T (sechSq x) x := by
  have hp : 0 < Real.exp (2 * x) := Real.exp_pos _
  have h1 : HasDerivAt (fun x => Real.exp (2 * x)) (Real.exp (2 * x) * 2) x := by
    have := ((hasDerivAt_id x).const_mul 2).exp
    simpa using this
  have h2 := (((h1.add_const 1).inv (by positivity)).const_mul 2).const_sub 1
  have hfun : T = fun x => 1 - 2 * (fun x => Real.exp (2 * x) + 1)⁻¹ x := by
    funext y
    simp only [T, Pi.inv_apply, div_eq_mul_inv]
  rw [hfun, sech_eq]
  exact h2.congr_deriv (by ring)

theorem T_top : Tendsto T atTop (𝓝 1) := by
  have h0 : Tendsto (fun x : ℝ => Real.exp (2 * x) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos))
  have h3 := (h0.inv_tendsto_atTop.const_mul 2).const_sub 1
  have hfun : T = fun x => 1 - 2 * (Real.exp (2 * x) + 1)⁻¹ := by
    funext y
    simp only [T, div_eq_mul_inv]
  rw [hfun]
  simpa using h3

theorem T_bot : Tendsto T atBot (𝓝 (-1)) := by
  have h0 : Tendsto (fun x : ℝ => Real.exp (2 * x)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot two_pos)
  have h1 : Tendsto (fun x : ℝ => 1 - 2 / (Real.exp (2 * x) + 1)) atBot
      (𝓝 (1 - 2 / (0 + 1))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div (h0.add_const 1) (by norm_num))
  have e : (1 : ℝ) - 2 / (0 + 1) = -1 := by norm_num
  rw [e] at h1
  exact h1

theorem sech_nonneg (x : ℝ) : 0 ≤ sechSq x := by unfold sechSq; positivity

theorem sech_le_one (x : ℝ) : sechSq x ≤ 1 := by
  unfold sechSq
  have : 1 ≤ Real.cosh x ^ 2 := one_le_pow₀ (Real.one_le_cosh x)
  rw [div_le_one (by positivity)]
  exact this

theorem sech_even (x : ℝ) : sechSq (-x) = sechSq x := by simp [sechSq, Real.cosh_neg]

theorem sech_cont : Continuous sechSq := by
  show Continuous (fun x => 1 / Real.cosh x ^ 2)
  exact continuous_const.div (Real.continuous_cosh.pow 2) (fun x => by positivity)

theorem sech_int : Integrable sechSq := by
  have hI : IntegrableOn sechSq (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (g := T) (fun x _ => hasDerivAt_T x)
      (fun x _ => sech_nonneg x) T_top
  have hI' : IntegrableOn sechSq (Set.Ici 0) := by
    first
      | (rw [integrableOn_Ici_iff_integrableOn_Ioi]; exact hI)
      | exact (integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2 hI
  have hA : Integrable (Set.indicator (Set.Ici (0 : ℝ)) sechSq) :=
    (integrable_indicator_iff measurableSet_Ici).2 hI'
  have hB : Integrable (fun x => Set.indicator (Set.Ici (0 : ℝ)) sechSq (-x)) := hA.comp_neg
  refine (hA.add hB).mono' sech_cont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sech_nonneg x)]
  simp only [Pi.add_apply]
  by_cases hx : 0 ≤ x
  · rw [Set.indicator_of_mem (Set.mem_Ici.2 hx)]
    have : 0 ≤ Set.indicator (Set.Ici 0) sechSq (-x) :=
      Set.indicator_nonneg (fun y _ => sech_nonneg y) _
    linarith
  · rw [Set.indicator_of_mem (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ -x)), sech_even]
    have : 0 ≤ Set.indicator (Set.Ici 0) sechSq x :=
      Set.indicator_nonneg (fun y _ => sech_nonneg y) _
    linarith

end A2304P

open MeasureTheory Filter Topology A2304P in
theorem OMA.solution : type_of% @OMA.S_arxiv_2304_04823.main := by
  intro ε
  obtain ⟨K1, hK1⟩ : ∃ K : ℝ, K = (1 - 4 * ε ^ 2) * (-(1 + 2 * ε ^ 2) / 2) := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K : ℝ, K = (1 - 4 * ε ^ 2) * ((3 / 2) * ε ^ 2) +
      6 * ε ^ 2 * (-(1 + 2 * ε ^ 2) / 2) := ⟨_, rfl⟩
  obtain ⟨K3, hK3⟩ : ∃ K : ℝ, K = 6 * ε ^ 2 * ((3 / 2) * ε ^ 2) := ⟨_, rfl⟩
  have hform : ∀ x, OMA.S_arxiv_2304_04823.indexIntegrand ε x =
      OMA.S_arxiv_2304_04823.sechSq x *
        (K1 + K2 * OMA.S_arxiv_2304_04823.sechSq x + K3 * OMA.S_arxiv_2304_04823.sechSq x ^ 2) := by
    intro x
    rw [OMA.S_arxiv_2304_04823.indexIntegrand, hK1, hK2, hK3]
    ring
  have hcont : Continuous (OMA.S_arxiv_2304_04823.indexIntegrand ε) := by
    have := sech_cont
    unfold OMA.S_arxiv_2304_04823.indexIntegrand
    fun_prop
  have hint : Integrable (OMA.S_arxiv_2304_04823.indexIntegrand ε) := by
    refine (sech_int.mul_const (|K1| + |K2| + |K3|)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have hs0 := sech_nonneg x
    have hs1 := sech_le_one x
    rw [hform x, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs0]
    apply mul_le_mul_of_nonneg_left _ hs0
    have h2 : |K2 * OMA.S_arxiv_2304_04823.sechSq x| ≤ |K2| := by
      rw [abs_mul, abs_of_nonneg hs0]
      exact mul_le_of_le_one_right (abs_nonneg _) hs1
    have h3 : |K3 * OMA.S_arxiv_2304_04823.sechSq x ^ 2| ≤ |K3| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hs0 2)]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hs0 hs1)
    have h4 := abs_add_three K1 (K2 * OMA.S_arxiv_2304_04823.sechSq x)
      (K3 * OMA.S_arxiv_2304_04823.sechSq x ^ 2)
    linarith
  refine ⟨hint, ?_⟩
  set F : ℝ → ℝ := fun t => K1 * t + K2 * (t - t ^ 3 / 3) + K3 * (t - 2 * t ^ 3 / 3 + t ^ 5 / 5)
    with hF
  have hFc : Continuous F := by rw [hF]; fun_prop
  have hderiv : ∀ x, HasDerivAt (fun y => F (T y)) (OMA.S_arxiv_2304_04823.indexIntegrand ε x) x := by
    intro x
    have hT := hasDerivAt_T x
    have h := ((hT.const_mul K1).add ((hT.sub ((hT.pow 3).div_const 3)).const_mul K2)).add
      (((hT.sub (((hT.pow 3).const_mul 2).div_const 3)).add ((hT.pow 5).div_const 5)).const_mul K3)
    refine h.congr_deriv ?_
    rw [hform x, ← one_sub_T_sq x]
    first
      | ring1
      | (norm_num; ring1)
      | (simp; ring1)
  have hbot : Tendsto (fun y => F (T y)) atBot (𝓝 (F (-1))) := (hFc.tendsto _).comp T_bot
  have htop : Tendsto (fun y => F (T y)) atTop (𝓝 (F 1)) := (hFc.tendsto _).comp T_top
  rw [integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop, hF]
  simp only
  rw [hK1, hK2, hK3]
  ring
