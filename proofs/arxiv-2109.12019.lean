import OMAStatements.S_arxiv_2109_12019

open MeasureTheory Filter OMA.S_arxiv_2109_12019

namespace OMA.X_arxiv_2109_12019

private theorem entropy_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ entropyDensity x y := by
  by_cases h : x = 0
  · simpa [h, entropyDensity] using hy.le
  have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
  have hl := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (div_pos hx' hy)) hx
  have he : x * (x / y)⁻¹ = y := by field_simp
  rw [mul_sub, mul_one, he] at hl
  unfold entropyDensity
  linarith

private theorem mass_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    x ≤ 2 * (entropyDensity x y + y) := by
  by_cases h : x = 0
  · simp [h, entropyDensity, hy.le]
  have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
  have hy' : 0 < 2 * y := by positivity
  have hlog : Real.log (x / (2 * y)) = Real.log (x / y) - Real.log 2 := by
    rw [Real.log_div hx'.ne' hy'.ne', Real.log_div hx'.ne' hy.ne', Real.log_mul (by norm_num) hy.ne']
    ring
  have h₂ : 1 / 2 ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (show 0 < (2 : ℝ) by norm_num) using 1 <;> norm_num
  have hent := entropy_nonneg x (2 * y) hx hy'
  unfold entropyDensity at hent ⊢
  rw [hlog, mul_sub] at hent
  have hmul := mul_le_mul_of_nonneg_left h₂ hx
  linarith

end OMA.X_arxiv_2109_12019

open OMA.X_arxiv_2109_12019

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_12019.main := by
  intro X mX μ hμ I hI u uInf hmeas hpos hInf hint i
  let H (i : I) (x : X) := entropyDensity (u i x) (uInf i)
  have hH (j : I) : 0 ≤ᵐ[μ] H j := by
    filter_upwards [hpos j] with x hx using entropy_nonneg _ _ hx (hInf j)
  constructor
  · apply integral_congr_ae
    filter_upwards [hpos i] with x hx
    exact Real.norm_of_nonneg hx
  · have hdom : ∀ᵐ x ∂μ, u i x ≤ 2 * (H i x + uInf i) := by
      filter_upwards [hpos i] with x hx using mass_le _ _ hx (hInf i)
    have hHi : Integrable (H i) μ := hint i
    have hadd : Integrable (fun x => H i x + uInf i) μ := hHi.add (integrable_const _)
    have hfull : Integrable (fun x => 2 * (H i x + uInf i)) μ := hadd.const_mul _
    have hu : Integrable (u i) μ := hfull.mono_nonneg (hmeas i).aestronglyMeasurable (hpos i) hdom
    have hsum : (∫ x, H i x ∂μ) ≤ ∑ j, ∫ x, H j x ∂μ :=
      Finset.single_le_sum (fun j _ => integral_nonneg_of_ae (hH j)) (Finset.mem_univ i)
    have hsumInf : uInf i ≤ ∑ j, uInf j :=
      Finset.single_le_sum (fun j _ => (hInf j).le) (Finset.mem_univ i)
    change (∫ x, u i x ∂μ) ≤ 2 * ((∑ j, ∫ x, H j x ∂μ) + ∑ j, uInf j)
    calc
      (∫ x, u i x ∂μ) ≤ ∫ x, 2 * (H i x + uInf i) ∂μ := integral_mono_ae hu hfull hdom
      _ = 2 * ((∫ x, H i x ∂μ) + uInf i) := by
        rw [integral_const_mul, integral_add hHi (integrable_const (uInf i))]
        simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hsum hsumInf) (by norm_num)
