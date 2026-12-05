import OMAStatements.S_arxiv_2109_12019
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_12019.main := by
  intro X _ μ _ I _ u uInf hmeas hnn hpos hint i
  -- (A) pointwise nonnegativity of the entropy density
  have hA : ∀ x y : ℝ, 0 ≤ x → 0 < y →
      0 ≤ OMA.S_arxiv_2109_12019.entropyDensity x y := by
    intro x y hx hy
    unfold OMA.S_arxiv_2109_12019.entropyDensity
    rcases hx.eq_or_lt with h0 | hx0
    · subst h0
      simp
      exact hy.le
    · have h1 := Real.log_le_sub_one_of_pos (div_pos hy hx0)
      have h2 : Real.log (y / x) = - Real.log (x / y) := by
        rw [Real.log_div hy.ne' hx0.ne', Real.log_div hx0.ne' hy.ne']
        ring
      have h4 : x * Real.log (y / x) ≤ x * (y / x - 1) :=
        mul_le_mul_of_nonneg_left h1 hx0.le
      rw [h2] at h4
      have h5 : x * (y / x - 1) = y - x := by
        field_simp
      nlinarith
  -- (B) pointwise bound of x by the entropy density
  have hB : ∀ x y : ℝ, 0 ≤ x → 0 < y →
      x ≤ 2 * (OMA.S_arxiv_2109_12019.entropyDensity x y + y) := by
    intro x y hx hy
    unfold OMA.S_arxiv_2109_12019.entropyDensity
    rcases hx.eq_or_lt with h0 | hx0
    · subst h0
      simp
      exact hy.le
    · have hpos2 : (0 : ℝ) < 2 * y / x := by positivity
      have h1 := Real.log_le_sub_one_of_pos hpos2
      have h2 : Real.log (2 * y / x) = Real.log 2 + Real.log y - Real.log x := by
        rw [Real.log_div (by positivity) hx0.ne', Real.log_mul two_ne_zero hy.ne']
      have h3 : Real.log (x / y) = Real.log x - Real.log y :=
        Real.log_div hx0.ne' hy.ne'
      have h4 : x * Real.log (2 * y / x) ≤ x * (2 * y / x - 1) :=
        mul_le_mul_of_nonneg_left h1 hx0.le
      have h5 : x * (2 * y / x - 1) = 2 * y - x := by
        field_simp
      have h6 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      have h7 : x * (1 / 2 : ℝ) ≤ x * Real.log 2 :=
        mul_le_mul_of_nonneg_left h6 hx0.le
      rw [h2] at h4
      rw [h3]
      nlinarith
  constructor
  · apply integral_congr_ae
    filter_upwards [hnn i] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
  · have h2 : ∫ x, u i x ∂μ ≤
        ∫ x, 2 * (OMA.S_arxiv_2109_12019.entropyDensity (u i x) (uInf i) + uInf i) ∂μ := by
      apply integral_mono_of_nonneg (hnn i)
        (((hint i).add (integrable_const _)).const_mul 2)
      filter_upwards [hnn i] with x hx
      exact hB _ _ hx (hpos i)
    have h3 : ∫ x, 2 * (OMA.S_arxiv_2109_12019.entropyDensity (u i x) (uInf i) + uInf i) ∂μ
        = 2 * ((∫ x, OMA.S_arxiv_2109_12019.entropyDensity (u i x) (uInf i) ∂μ) + uInf i) := by
      rw [integral_const_mul, integral_add (hint i) (integrable_const _)]
      simp
    have h4 : ∫ x, OMA.S_arxiv_2109_12019.entropyDensity (u i x) (uInf i) ∂μ ≤
        ∑ j, ∫ x, OMA.S_arxiv_2109_12019.entropyDensity (u j x) (uInf j) ∂μ :=
      Finset.single_le_sum
        (f := fun j => ∫ x, OMA.S_arxiv_2109_12019.entropyDensity (u j x) (uInf j) ∂μ)
        (fun j _ => integral_nonneg_of_ae (by
          filter_upwards [hnn j] with x hx using hA _ _ hx (hpos j)))
        (Finset.mem_univ i)
    have h5 : uInf i ≤ ∑ j, uInf j :=
      Finset.single_le_sum (fun j _ => (hpos j).le) (Finset.mem_univ i)
    linarith
