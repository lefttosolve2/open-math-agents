import OMAStatements.S_mo_428554
import Mathlib

open MeasureTheory

theorem OMA.h428554 : ∀ n : ℕ,
    ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) = ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_mo_428554.main := by
  intro n
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ({1} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton 1)
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.uIoc (0 : ℝ) 1 →
      (1 - x ^ n) / (1 - x) = ∑ k ∈ Finset.range n, x ^ k := by
    filter_upwards [hne] with x hx _
    have h : (1 - x) ≠ 0 := by
      intro h0
      apply hx
      simp only [Set.mem_singleton_iff]
      linarith
    rw [div_eq_iff h]
    exact (geom_sum_mul_neg x n).symm
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_finsetSum (fun k _ => (continuous_pow k).intervalIntegrable 0 1)]
  simp only [integral_pow, one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    not_false_eq_true, zero_pow, sub_zero]
  rw [← OMA.h428554 n]
