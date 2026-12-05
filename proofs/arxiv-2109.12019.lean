import OMAStatements.S_arxiv_2109_12019

open MeasureTheory
open scoped BigOperators

namespace OMA.S_arxiv_2109_12019

lemma relativeEntropy_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ entropyDensity x y := by
  rcases hx.eq_or_lt with rfl | hxPos
  · simpa [entropyDensity] using hy.le
  · have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy hxPos)) hxPos.le
    have hcancel : x * (y / x) = y := by
      rw [mul_comm x, div_mul_cancel₀ _ hxPos.ne']
    simp only [Real.log_div hy.ne' hxPos.ne', mul_sub, hcancel, mul_one] at h
    unfold entropyDensity
    rw [Real.log_div hxPos.ne' hy.ne']
    linarith only [h]

lemma mass_le_twice_entropy_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x ≤ 2 * (entropyDensity x y + y) := by
  rcases hx.eq_or_lt with rfl | hxPos
  · simp [entropyDensity]
    positivity
  · have htilt := relativeEntropy_nonneg hxPos.le (mul_pos two_pos hy)
    have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by positivity)
      rw [Real.log_inv] at h
      linarith only [h]
    have hmul := mul_le_mul_of_nonneg_left hlog hxPos.le
    rw [entropyDensity, Real.log_div hxPos.ne' (mul_pos two_pos hy).ne',
      Real.log_mul two_ne_zero hy.ne'] at htilt
    unfold entropyDensity
    rw [Real.log_div hxPos.ne' hy.ne']
    linarith only [htilt, hmul]

end OMA.S_arxiv_2109_12019

open OMA.S_arxiv_2109_12019

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_12019.main := by
  intro X _ μ _ I _ u uInf hu hnonneg hInf hentropy i
  have hNorm : (fun x ↦ ‖u i x‖) =ᵐ[μ] u i := by
    filter_upwards [hnonneg i] with x hx
    exact Real.norm_of_nonneg hx
  refine ⟨integral_congr_ae hNorm, ?_⟩
  have hConst : Integrable (fun _ : X ↦ uInf i) μ := integrable_const _
  have hBoundIntegrable :
      Integrable (fun x ↦ 2 * (entropyDensity (u i x) (uInf i) + uInf i)) μ :=
    ((hentropy i).add hConst).const_mul 2
  have hBound : ∀ᵐ x ∂μ, u i x ≤ 2 * (entropyDensity (u i x) (uInf i) + uInf i) := by
    filter_upwards [hnonneg i] with x hx
    exact mass_le_twice_entropy_add hx (hInf i)
  have hIntegrable : Integrable (u i) μ := by
    refine hBoundIntegrable.mono' (hu i).aestronglyMeasurable ?_
    filter_upwards [hnonneg i, hBound] with x hx h
    simpa only [Real.norm_of_nonneg hx] using h
  have hMass := integral_mono_ae hIntegrable hBoundIntegrable hBound
  have hConstIntegral : (∫ _ : X, uInf i ∂μ) = uInf i := by
    simp [integral_const, measureReal_def]
  rw [integral_const_mul, integral_add (hentropy i) hConst, hConstIntegral] at hMass
  refine hMass.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num))
  · refine Finset.single_le_sum (f := fun j ↦ ∫ x, entropyDensity (u j x) (uInf j) ∂μ)
      (fun j _ ↦ ?_) (Finset.mem_univ i)
    refine integral_nonneg_of_ae ?_
    filter_upwards [hnonneg j] with x hx
    exact relativeEntropy_nonneg hx (hInf j)
  · exact Finset.single_le_sum (f := uInf) (fun j _ ↦ (hInf j).le) (Finset.mem_univ i)
