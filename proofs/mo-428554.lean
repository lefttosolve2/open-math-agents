import OMAStatements.S_mo_428554
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_428554.main := by
  intro n
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.uIoc (0 : ℝ) 1 →
      (1 - x ^ n) / (1 - x) = ∑ k ∈ Finset.range n, x ^ k := by
    have h1 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ (1 : ℝ) := by
      simp [ae_iff, measure_singleton]
    filter_upwards [h1] with x hx _
    rw [geom_sum_eq hx]
    have : x - 1 ≠ 0 := sub_ne_zero.2 hx
    have : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
    field_simp
    ring
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_finsetSum]
  · simp only [integral_pow, one_pow]
    clear hae
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]
      simp
  · intro k _
    exact (continuous_pow k).intervalIntegrable 0 1
