import OMAStatements.S_arxiv_2109_12019

namespace OMA.P_arxiv_2109_12019

open OMA.S_arxiv_2109_12019 MeasureTheory
open scoped BigOperators

private lemma entropyDensity_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ entropyDensity x y := by
  dsimp only [entropyDensity]
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [hy.le]
  · have hxy : 0 < x / y := div_pos hx_pos hy
    have hlog : 1 - y / x ≤ Real.log (x / y) := by
      have h := Real.add_one_le_exp (-(Real.log (x / y)))
      rw [Real.exp_neg, Real.exp_log hxy, inv_div] at h
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlog hx_pos.le
    have hsimp : x * (1 - y / x) = x - y := by
      field_simp [hx_pos.ne']
    linarith

private lemma le_two_mul_entropyDensity_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x ≤ 2 * (entropyDensity x y + y) := by
  dsimp only [entropyDensity]
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp; linarith
  · have hxy : 0 < x / y := div_pos hx_pos hy
    have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      have h1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hlog : ((1 / 2 : ℝ) - Real.log (x / y)) + 1 ≤ Real.exp ((1 / 2 : ℝ) - Real.log (x / y)) :=
      Real.add_one_le_exp _
    rw [Real.exp_sub, Real.exp_log hxy] at hlog
    have hdiv : Real.exp (1 / 2 : ℝ) / (x / y) ≤ 2 * y / x := by
      rw [div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right (by nlinarith) hx_pos.le
    have hcomb : (3 / 2 : ℝ) - Real.log (x / y) ≤ 2 * y / x := by linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb hx_pos.le
    have hsimp : x * (2 * y / x) = 2 * y := mul_div_cancel₀ (2 * y) hx_pos.ne'
    linarith

theorem solution : type_of% @OMA.S_arxiv_2109_12019.main := by
  intro X _ μ _ I _ u uInf hmeas hnn huInf hint i
  have hnorm_eq : (∫ x, ‖u i x‖ ∂μ) = ∫ x, u i x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hnn i] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
  refine ⟨hnorm_eq, ?_⟩
  have hu_int : Integrable (u i) μ := by
    refine Integrable.mono' (((hint i).add (integrable_const (uInf i))).const_mul 2)
      (hmeas i).aestronglyMeasurable ?_
    filter_upwards [hnn i] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
    exact le_two_mul_entropyDensity_add hx (huInf i)
  have hbound_i : (∫ x, u i x ∂μ) ≤ 2 * ((∫ x, entropyDensity (u i x) (uInf i) ∂μ) + uInf i) := by
    have hle : (∫ x, u i x ∂μ) ≤ ∫ x, 2 * (entropyDensity (u i x) (uInf i) + uInf i) ∂μ := by
      refine integral_mono_ae hu_int (((hint i).add (integrable_const (uInf i))).const_mul 2) ?_
      filter_upwards [hnn i] with x hx
      exact le_two_mul_entropyDensity_add hx (huInf i)
    rw [integral_const_mul, integral_add (hint i) (integrable_const (uInf i)),
      integral_const, probReal_univ, one_smul] at hle
    exact hle
  have hent_nn : ∀ j : I, 0 ≤ ∫ x, entropyDensity (u j x) (uInf j) ∂μ := fun j => by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hnn j] with x hx
    exact entropyDensity_nonneg hx (huInf j)
  have hsum1 : (∫ x, entropyDensity (u i x) (uInf i) ∂μ) ≤
      ∑ j : I, ∫ x, entropyDensity (u j x) (uInf j) ∂μ :=
    Finset.single_le_sum (f := fun j => ∫ x, entropyDensity (u j x) (uInf j) ∂μ)
      (fun j _ => hent_nn j) (Finset.mem_univ i)
  have hsum2 : uInf i ≤ ∑ j : I, uInf j :=
    Finset.single_le_sum (f := uInf) (fun j _ => (huInf j).le) (Finset.mem_univ i)
  linarith

end OMA.P_arxiv_2109_12019

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_12019.main :=
  OMA.P_arxiv_2109_12019.solution
