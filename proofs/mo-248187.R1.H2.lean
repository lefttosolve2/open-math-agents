import OMAReductions.R_mo_248187_R1
import Mathlib

open OMA.S_mo_248187 MeasureTheory Set

lemma mo248187_rpow (u : ℝ) (hu : 0 < u) :
    (u ^ (-(3:ℝ)/4)) ^ 2 = 1 / (Real.sqrt u) ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hu.le,
    ← Real.rpow_mul hu.le, one_div, ← Real.rpow_neg hu.le]
  congr 1
  norm_num

lemma mo248187_hasDerivAt (x : ℝ) : HasDerivAt vel ((amp x) ^ 2) x := by
  have hu : 0 < 1 + x ^ 2 := by positivity
  have hs : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr hu
  have hs2 : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt hu.le
  have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).const_add 1
  have h2 := h1.sqrt hu.ne'
  have h3 := (hasDerivAt_id x).div h2 hs.ne'
  have e : amp x ^ 2 = 1 / (Real.sqrt (1 + x ^ 2)) ^ 3 := mo248187_rpow _ hu
  rw [e]
  have h4 : HasDerivAt vel _ x := h3
  refine h4.congr_deriv ?_
  simp only [id]
  field_simp
  nlinarith [hs2]

lemma mo248187_one_sub (x : ℝ) : 1 - vel x ^ 2 = (1 / Real.sqrt (1 + x ^ 2)) ^ 2 := by
  have hu : 0 < 1 + x ^ 2 := by positivity
  have hs : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr hu
  have hs2 : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt hu.le
  unfold vel phase
  field_simp
  nlinarith [hs2]

lemma mo248187_leftInv (x : ℝ) : vel x / Real.sqrt (1 - vel x ^ 2) = x := by
  have hu : 0 < 1 + x ^ 2 := by positivity
  have hs : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr hu
  rw [mo248187_one_sub, Real.sqrt_sq (by positivity)]
  unfold vel phase
  field_simp

lemma mo248187_image : vel '' univ = Ioo (-1 : ℝ) 1 := by
  ext y
  simp only [image_univ, mem_range, mem_Ioo]
  constructor
  · rintro ⟨x, rfl⟩
    have hu : 0 < 1 + x ^ 2 := by positivity
    have hs : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr hu
    have h : 0 < 1 - vel x ^ 2 := by rw [mo248187_one_sub]; positivity
    have h' : vel x ^ 2 < 1 := by linarith
    exact abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp h')
  · rintro ⟨h1, h2⟩
    have hy : 0 < 1 - y ^ 2 := by nlinarith
    have ht : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr hy
    have ht2 : Real.sqrt (1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hy.le
    refine ⟨y / Real.sqrt (1 - y ^ 2), ?_⟩
    have e : 1 + (y / Real.sqrt (1 - y ^ 2)) ^ 2 = (1 / Real.sqrt (1 - y ^ 2)) ^ 2 := by
      field_simp
      nlinarith [ht2]
    unfold vel phase
    rw [e, Real.sqrt_sq (by positivity)]
    field_simp

theorem OMA.solution : OMA.R_mo_248187_R1.H2 := by
  intro a
  have hinj : InjOn vel univ := by
    intro x _ y _ h
    rw [← mo248187_leftInv x, ← mo248187_leftInv y, h]
  have key := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := vel)
    (f' := fun x => (amp x) ^ 2) MeasurableSet.univ
    (fun x _ => (mo248187_hasDerivAt x).hasDerivWithinAt) hinj
    (fun y : ℝ => Complex.exp ((Complex.I * a) * y))
  rw [mo248187_image] at key
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo, key,
    Measure.restrict_univ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [model]
  rw [abs_of_nonneg (by positivity), Complex.real_smul]
  congr 2
  push_cast
  ring
