import OMAStatements.S_mo_490637
import Mathlib

open OMA.S_mo_490637

private def weighted (m : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 m, Nat.fast_choose (2 * k - 1) k * f k

private lemma numerator (m : ℕ) (f : ℕ → ℕ) :
    (∑ k ∈ Finset.Icc 1 m, w k * (f k : ℚ)) = (weighted m f : ℚ) := by
  simp [weighted, w, Nat.choose_eq_fast_choose]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem finite_check : ∀ n ∈ Finset.Icc 7 150,
    weighted (n / 3) (fun k => Nat.fast_choose (n - 2 * k) k) ≤
    2 * weighted (n / 3) (fun k => Nat.fast_choose (n - 1 - 2 * k) k) := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_490637.main := by
  intro n hn
  have h := finite_check n hn
  simp only [E, numerator, Nat.choose_eq_fast_choose, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right
  · exact_mod_cast h
  · exact Finset.sum_nonneg (fun k _ => Nat.cast_nonneg _)
