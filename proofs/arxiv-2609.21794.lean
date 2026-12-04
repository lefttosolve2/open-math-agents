import OMAStatements.S_arxiv_2609_21794
import Mathlib

open MeasureTheory intervalIntegral Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_21794.main := by
  intro f t hf hc ht0 ht1 h0 h1
  have hint : ∀ a b, IntervalIntegrable f volume a b := fun a b => hf.intervalIntegrable a b
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  have mt : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
  have L1 : ∀ x ∈ Icc 0 t, f t / t * x ≤ f x := by
    intro x hx
    have ha : 0 ≤ 1 - x / t := by
      rw [sub_nonneg, div_le_one ht0]
      exact hx.2
    have hb : 0 ≤ x / t := div_nonneg hx.1 ht0.le
    have h := hc.2 m0 mt ha hb (by ring)
    simp only [smul_eq_mul] at h
    have e : (1 - x / t) * 0 + x / t * t = x := by rw [mul_zero, zero_add, div_mul_cancel₀ x ht0.ne']
    rw [e] at h
    have h2 : 0 ≤ (1 - x / t) * f 0 := mul_nonneg ha h0
    have e2 : f t / t * x = x / t * f t := by ring
    linarith
  have L2 : ∀ x ∈ Icc t 1, f t / (1 - t) * (1 - x) ≤ f x := by
    intro x hx
    have hpos : 0 < 1 - t := by linarith
    have ha : 0 ≤ (1 - x) / (1 - t) := div_nonneg (by linarith [hx.2]) hpos.le
    have hb : 0 ≤ (x - t) / (1 - t) := div_nonneg (by linarith [hx.1]) hpos.le
    have hab : (1 - x) / (1 - t) + (x - t) / (1 - t) = 1 := by
      field_simp
      ring
    have h := hc.2 mt m1 ha hb hab
    simp only [smul_eq_mul] at h
    have e : (1 - x) / (1 - t) * t + (x - t) / (1 - t) * 1 = x := by
      field_simp
      ring
    rw [e] at h
    have h2 : 0 ≤ (x - t) / (1 - t) * f 1 := mul_nonneg hb h1
    have e2 : f t / (1 - t) * (1 - x) = (1 - x) / (1 - t) * f t := by ring
    linarith
  have I1 : ∫ x in (0 : ℝ)..t, f t / t * x ≤ ∫ x in (0 : ℝ)..t, f x :=
    integral_mono_on ht0.le ((continuous_const_mul _).intervalIntegrable _ _) (hint 0 t) L1
  have I2 : ∫ x in t..1, f t / (1 - t) * (1 - x) ≤ ∫ x in t..1, f x :=
    integral_mono_on ht1.le
      ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _) (hint t 1) L2
  have E1 : ∫ x in (0 : ℝ)..t, f t / t * x = f t * t / 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    have := ht0.ne'
    field_simp
    ring
  have E2 : ∫ x in t..1, f t / (1 - t) * (1 - x) = f t * (1 - t) / 2 := by
    have hpos : (1 - t) ≠ 0 := by linarith
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [← integral_add_adjacent_intervals (hint 0 t) (hint t 1)]
  linarith
