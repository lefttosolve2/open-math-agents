import OMAStatements.S_arxiv_2008_01654
import Mathlib

namespace OMA.S_arxiv_2008_01654

lemma deriv_arcsin_piece (d u : ℝ) (hd : 0 < d) (hu : u ∈ Set.Ioo 0 d) :
    HasDerivAt (fun u => Real.arcsin (2 * u / d - 1))
      (u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ)) u := by
  have hu0 : 0 < u := hu.1
  have hdu : 0 < d - u := by linarith [hu.2]
  set y := 2 * u / d - 1 with hy
  have hy1 : y ≠ -1 := by
    rw [hy]; intro h
    have : 2 * u / d = 0 := by linarith
    rw [div_eq_zero_iff] at this; rcases this with h | h <;> linarith
  have hy2 : y ≠ 1 := by
    rw [hy]; intro h
    have : 2 * u / d = 2 := by linarith
    rw [div_eq_iff hd.ne'] at this; linarith [hu.2]
  have hin : HasDerivAt (fun u => 2 * u / d - 1) (2 / d) u := by
    have := ((hasDerivAt_id u).const_mul 2).div_const d
    simpa using this.sub_const 1
  have h := (Real.hasDerivAt_arcsin hy1 hy2).comp u hin
  refine h.congr_deriv ?_
  set s := Real.sqrt u * Real.sqrt (d - u) with hs
  have hspos : 0 < s := mul_pos (Real.sqrt_pos.mpr hu0) (Real.sqrt_pos.mpr hdu)
  have hs2 : s ^ 2 = u * (d - u) := by
    rw [hs, mul_pow, Real.sq_sqrt hu0.le, Real.sq_sqrt hdu.le]
  have h1y : 1 - y ^ 2 = (2 * s / d) ^ 2 := by
    rw [hy, div_pow, mul_pow, hs2]; field_simp; ring
  rw [h1y, Real.sqrt_sq (by positivity), Real.rpow_neg hu0.le, Real.rpow_neg hdu.le,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  rw [hs]; field_simp

lemma beta_half (d : ℝ) (hd : 0 < d) :
    ∫ u in Set.Ioo 0 d, u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ) = Real.pi := by
  have hcont : ContinuousOn (fun u => Real.arcsin (2 * u / d - 1)) (Set.Icc 0 d) :=
    Real.continuous_arcsin.comp_continuousOn (by fun_prop)
  have hderiv := fun u hu => deriv_arcsin_piece d u hd hu
  have hnn : ∀ u ∈ Set.Ioo 0 d, 0 ≤ u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ) :=
    fun u hu => mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (by linarith [hu.2]) _)
  have hint := intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hnn
  have hii : IntervalIntegrable (fun u => u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ))
      MeasureTheory.volume 0 d :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le).mpr hint
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hd.le hcont hderiv hii
  rw [intervalIntegral.integral_of_le hd.le, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
  rw [hftc]
  simp only [mul_zero, zero_div, zero_sub, div_self hd.ne', show (2 : ℝ) * d / d = 2 by field_simp]
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.arcsin_one, Real.arcsin_neg_one]
  ring

lemma spike (d : ℝ) : halfSpikeIntegral d = if 0 < d then Real.sqrt Real.pi else 0 := by
  unfold halfSpikeIntegral
  split_ifs with hd
  · rw [beta_half d hd, Real.Gamma_one_half_eq]
    rw [div_eq_iff (Real.sqrt_pos.mpr Real.pi_pos).ne', Real.mul_self_sqrt Real.pi_pos.le]
  · rw [Set.Ioo_eq_empty (by linarith), MeasureTheory.Measure.restrict_empty,
      MeasureTheory.integral_zero_measure, zero_div]

end OMA.S_arxiv_2008_01654

open OMA.S_arxiv_2008_01654 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2008_01654.main := by
  intro c x t
  rw [spike, spike]
  constructor
  · simp only [sub_pos]
  · simp only [sub_pos]
