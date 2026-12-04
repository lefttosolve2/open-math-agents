import OMAStatements.S_arxiv_2304_04823
import Mathlib

open MeasureTheory Filter Topology

namespace OMA.S_arxiv_2304_04823

noncomputable def T (x : ℝ) : ℝ := (Real.exp x ^ 2 - 1) / (Real.exp x ^ 2 + 1)

lemma s_eq (x : ℝ) : sechSq x = 4 * Real.exp x ^ 2 / (Real.exp x ^ 2 + 1) ^ 2 := by
  unfold sechSq
  rw [Real.cosh_eq, Real.exp_neg]
  have h := Real.exp_pos x
  field_simp
  ring

lemma one_sub_T_sq (x : ℝ) : 1 - T x ^ 2 = sechSq x := by
  rw [s_eq]; unfold T
  have h := Real.exp_pos x
  field_simp
  ring

lemma hasDerivAt_T (x : ℝ) : HasDerivAt T (sechSq x) x := by
  have he := Real.exp_pos x
  have h1 : HasDerivAt (fun y => Real.exp y ^ 2) (2 * Real.exp x * Real.exp x) x := by
    have := (hasDerivAt_pow 2 (Real.exp x)).comp x (Real.hasDerivAt_exp x)
    refine this.congr_deriv ?_
    push_cast; ring
  have hd : Real.exp x ^ 2 + 1 ≠ 0 := by positivity
  have := (h1.sub_const 1).div (h1.add_const 1) hd
  refine this.congr_deriv ?_
  rw [s_eq]
  field_simp
  ring

lemma s_nonneg (x : ℝ) : 0 ≤ sechSq x := by unfold sechSq; positivity

lemma s_le_one (x : ℝ) : sechSq x ≤ 1 := by
  unfold sechSq
  have : 1 ≤ Real.cosh x ^ 2 := by nlinarith [Real.one_le_cosh x]
  rw [div_le_one (by positivity)]; exact this

lemma s_le (x : ℝ) : sechSq x ≤ 4 * (1 + x ^ 2)⁻¹ := by
  unfold sechSq
  have hc : Real.exp |x| / 2 ≤ Real.cosh x := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    have := Real.exp_pos (-|x|); linarith
  have hq := Real.quadratic_le_exp_of_nonneg (abs_nonneg x)
  have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have hc2 : (1 + x ^ 2) / 4 ≤ Real.cosh x ^ 2 := by
    have h0 : 0 ≤ Real.exp |x| / 2 := by positivity
    have h3 : (1 + |x| + |x| ^ 2 / 2) / 2 ≤ Real.cosh x := by linarith
    have h4 : (1 + x ^ 2) / 4 ≤ ((1 + |x| + |x| ^ 2 / 2) / 2) ^ 2 := by
      nlinarith [abs_nonneg x, sq_nonneg (|x|), sq_nonneg (|x| ^ 2)]
    nlinarith [abs_nonneg x]
  have hp : 0 < 1 + x ^ 2 := by positivity
  rw [div_le_iff₀ (by positivity : (0:ℝ) < Real.cosh x ^ 2)]
  rw [show 4 * (1 + x ^ 2)⁻¹ * Real.cosh x ^ 2 = 4 * Real.cosh x ^ 2 / (1 + x ^ 2) by ring]
  rw [le_div_iff₀ hp]
  nlinarith

end OMA.S_arxiv_2304_04823

open OMA.S_arxiv_2304_04823 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2304_04823.main := by
  intro ε
  set A : ℝ := (1 - 4 * ε ^ 2) * (-(1 + 2 * ε ^ 2) / 2)
  set B : ℝ := -(3 / 2) * ε ^ 2 - 12 * ε ^ 4
  set C : ℝ := 9 * ε ^ 4
  have hf : ∀ x, indexIntegrand ε x = A * sechSq x + B * sechSq x ^ 2 + C * sechSq x ^ 3 := by
    intro x; unfold indexIntegrand; simp only [A, B, C]; ring
  set F : ℝ → ℝ := fun x => A * T x + B * (T x - T x ^ 3 / 3) +
    C * (T x - 2 * T x ^ 3 / 3 + T x ^ 5 / 5)
  have hF : ∀ x, HasDerivAt F (indexIntegrand ε x) x := by
    intro x
    have hT := hasDerivAt_T x
    have h := ((hT.const_mul A).add ((hT.sub ((hT.pow 3).div_const 3)).const_mul B)).add
      (((hT.sub (((hT.pow 3).const_mul 2).div_const 3)).add ((hT.pow 5).div_const 5)).const_mul C)
    refine h.congr_deriv ?_
    rw [hf x, ← one_sub_T_sq x]
    push_cast
    ring
  have hint : Integrable (indexIntegrand ε) := by
    refine (integrable_inv_one_add_sq.const_mul (4 * (|A| + |B| + |C|))).mono'
      (by
        have : Continuous (indexIntegrand ε) := by
          unfold indexIntegrand sechSq
          have : ∀ x, Real.cosh x ^ 2 ≠ 0 := fun x => by positivity
          fun_prop (disch := exact this _)
        exact this.aestronglyMeasurable) ?_
    refine ae_of_all _ fun x => ?_
    rw [hf x, Real.norm_eq_abs]
    have h0 := s_nonneg x
    have h1 := s_le_one x
    have h2 := s_le x
    have hs2 : sechSq x ^ 2 ≤ sechSq x := by nlinarith
    have hs3 : sechSq x ^ 3 ≤ sechSq x := by nlinarith [pow_nonneg h0 2]
    calc |A * sechSq x + B * sechSq x ^ 2 + C * sechSq x ^ 3|
        ≤ |A| * sechSq x + |B| * sechSq x ^ 2 + |C| * sechSq x ^ 3 := by
          have e1 : |A * sechSq x| = |A| * sechSq x := by rw [abs_mul, abs_of_nonneg h0]
          have e2 : |B * sechSq x ^ 2| = |B| * sechSq x ^ 2 := by
            rw [abs_mul, abs_of_nonneg (pow_nonneg h0 2)]
          have e3 : |C * sechSq x ^ 3| = |C| * sechSq x ^ 3 := by
            rw [abs_mul, abs_of_nonneg (pow_nonneg h0 3)]
          calc _ ≤ |A * sechSq x + B * sechSq x ^ 2| + |C * sechSq x ^ 3| := abs_add_le _ _
            _ ≤ |A * sechSq x| + |B * sechSq x ^ 2| + |C * sechSq x ^ 3| := by
                gcongr; exact abs_add_le _ _
            _ = _ := by rw [e1, e2, e3]
      _ ≤ (|A| + |B| + |C|) * sechSq x := by
          nlinarith [abs_nonneg A, abs_nonneg B, abs_nonneg C,
            mul_le_mul_of_nonneg_left hs2 (abs_nonneg B), mul_le_mul_of_nonneg_left hs3 (abs_nonneg C)]
      _ ≤ (|A| + |B| + |C|) * (4 * (1 + x ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 4 * (|A| + |B| + |C|) * (1 + x ^ 2)⁻¹ := by ring
  have hTtop : Tendsto T atTop (𝓝 1) := by
    have hv : Tendsto (fun x => Real.exp x ^ 2 + 1) atTop atTop := by
      refine tendsto_atTop_mono (fun x => ?_) Real.tendsto_exp_atTop
      nlinarith [Real.exp_pos x, sq_nonneg (Real.exp x - 1)]
    have h2 : Tendsto (fun x => 2 / (Real.exp x ^ 2 + 1)) atTop (𝓝 0) :=
      hv.const_div_atTop 2
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h2
    rw [sub_zero] at this
    refine this.congr fun x => ?_
    unfold T
    have : Real.exp x ^ 2 + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hTbot : Tendsto T atBot (𝓝 (-1)) := by
    have hc : Continuous fun y : ℝ => (y ^ 2 - 1) / (y ^ 2 + 1) := by
      have : ∀ y : ℝ, y ^ 2 + 1 ≠ 0 := fun y => by positivity
      fun_prop (disch := exact this _)
    have := (hc.tendsto 0).comp Real.tendsto_exp_atBot
    show Tendsto (fun x => (Real.exp x ^ 2 - 1) / (Real.exp x ^ 2 + 1)) atBot (𝓝 (-1))
    simpa [Function.comp_def] using this
  set P : ℝ → ℝ := fun y => A * y + B * (y - y ^ 3 / 3) + C * (y - 2 * y ^ 3 / 3 + y ^ 5 / 5)
    with hP
  have hPc : Continuous P := by simp only [hP]; fun_prop
  have hFP : F = P ∘ T := rfl
  have hFtop : Tendsto F atTop (𝓝 (P 1)) := by rw [hFP]; exact (hPc.tendsto 1).comp hTtop
  have hFbot : Tendsto F atBot (𝓝 (P (-1))) := by rw [hFP]; exact (hPc.tendsto (-1)).comp hTbot
  refine ⟨hint, ?_⟩
  rw [integral_of_hasDerivAt_of_tendsto hF hint hFbot hFtop]
  simp only [hP, A, B, C]
  ring
