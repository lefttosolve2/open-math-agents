import OMAStatements.S_mo_236806
import Mathlib

open Finset

private theorem finite_product_transform
    (F : Type*) [Field F] [CharZero F] (z : F) (N : ℕ) :
    (∏ t ∈ Finset.Icc 1 N, 1 / (2 - z ^ t)) =
      1 / (2 ^ (1 + N) *
        ∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : F) * z ^ j)) := by
  have hindex : ∀ N : ℕ,
      (∏ t ∈ Finset.Icc 1 N, (2 - z ^ t)) =
        ∏ j ∈ Finset.range (1 + N), (2 - z ^ j) := by
    intro n
    induction n with
    | zero =>
      norm_num
    | succ n ih =>
      rw [Finset.prod_Icc_succ_top (by omega), show 1 + (n + 1) = (1+n)+1 by omega,
        Finset.prod_range_succ]
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        congrArg (fun a : F => a * (2 - z ^ (n+1))) ih
  have hfactor :
      (∏ j ∈ Finset.range (1 + N), (2 - z ^ j)) =
        2 ^ (1 + N) *
          ∏ j ∈ Finset.range (1 + N), (1 - (1/2 : F) * z ^ j) := by
    calc
      (∏ j ∈ Finset.range (1 + N), (2 - z ^ j)) =
          ∏ j ∈ Finset.range (1 + N), (2:F) * (1 - (1/2:F) * z ^ j) := by
        apply Finset.prod_congr rfl
        intro j _
        ring
      _ = (∏ j ∈ Finset.range (1 + N), (2:F)) *
          ∏ j ∈ Finset.range (1 + N), (1 - (1/2:F) * z ^ j) := by
        rw [Finset.prod_mul_distrib]
      _ = 2 ^ (1 + N) *
          ∏ j ∈ Finset.range (1 + N), (1 - (1/2:F) * z ^ j) := by simp
  calc
    (∏ t ∈ Finset.Icc 1 N, 1 / (2 - z ^ t)) =
      1 / (∏ t ∈ Finset.Icc 1 N, (2 - z ^ t)) := by
        simp only [one_div, Finset.prod_inv_distrib]
    _ = 1 / (∏ j ∈ Finset.range (1 + N), (2 - z ^ j)) := by
      rw [hindex]
    _ = _ := by rw [hfactor]

theorem OMA.solution : type_of% @OMA.S_mo_236806.main := by
  intro N
  constructor
  · intro z
    exact finite_product_transform ℂ z N
  · intro k
    have hfun :
        (fun z : ℝ =>
          ∏ t ∈ Finset.Icc 1 N, (1 / (2 - z ^ t))) =
        (fun z : ℝ =>
          1 / (2 ^ (1 + N) *
            ∏ j ∈ Finset.range (1 + N), (1 - (1/2 : ℝ) * z ^ j))) := by
      funext z
      exact finite_product_transform ℝ z N
    exact congrArg (iteratedDeriv k) hfun
