import OMAStatements.S_arxiv_2109_12019
import Mathlib
open MeasureTheory
open scoped BigOperators
open OMA.S_arxiv_2109_12019

private lemma enn (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ entropyDensity x y := by
  rcases hx.eq_or_lt with rfl|hx
  · simp [entropyDensity, hy.le]
  · unfold entropyDensity
    rw [Real.log_div hx.ne' hy.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at h
    have h' := mul_le_mul_of_nonneg_right h hx.le
    field_simp at h'
    nlinarith

private lemma boundE (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) : x ≤ 2 * (entropyDensity x y + y) := by
  by_cases h : x ≤ 2*y
  · have hn := enn x y hx hy
    nlinarith
  · have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm (by intro z; apply h; rw [z]; linarith))
    have hq := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0:ℝ) < 2*y) hx')
    rw [Real.log_div (by positivity) hx'.ne'] at hq
    have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < (1/2) by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at h2
    have hlog : 3/2 - 2*y/x ≤ Real.log (x/y) := by
      have htwo : (1:ℝ)/2 ≤ Real.log 2 := by
        rw [show (2:ℝ) = 1 / (1/2) by norm_num, Real.log_div (by norm_num) (by norm_num)]
        norm_num [entropyDensity] at *
        simp_all
      rw [Real.log_div hx'.ne' hy.ne']
      have he : Real.log x - Real.log y = Real.log 2 + (Real.log x - Real.log (2*y)) := by
        rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hy.ne']
        ring
      rw [he]
      nlinarith
    unfold entropyDensity
    field_simp at *
    linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_12019.main := by
  intro X _ μ _ I _ u e hm hn hp hi i
  constructor
  · apply integral_congr_ae
    filter_upwards [hn i] with x hx
    exact Real.norm_of_nonneg hx
  · classical
    have hb : ∀ᵐ x ∂μ, u i x ≤ 2 * (entropyDensity (u i x) (e i) + e i) :=
      (hn i).mono fun x hx => boundE _ _ hx (hp i)
    have hg : Integrable (fun x => 2 * (entropyDensity (u i x) (e i) + e i)) μ :=
      ((hi i).add (integrable_const (e i))).const_mul 2
    have hu : Integrable (u i) μ := hg.mono' (hm i).aestronglyMeasurable (by
      filter_upwards [hb, hn i] with x h k
      simpa [Real.norm_of_nonneg k] using h)
    refine (integral_mono_ae hu hg hb).trans ?_
    rw [integral_const_mul, integral_add (hi i) (integrable_const (e i))]
    simp only [integral_const, probReal_univ, one_smul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply add_le_add
    · apply Finset.single_le_sum (fun j _ => integral_nonneg_of_ae ((hn j).mono fun x hx => enn _ _ hx (hp j))) (Finset.mem_univ i)
    · exact Finset.single_le_sum (fun j _ => (hp j).le) (Finset.mem_univ i)
