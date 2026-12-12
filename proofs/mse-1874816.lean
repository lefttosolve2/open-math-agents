import OMAStatements.S_mse_1874816
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1874816.main := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hS : ∑ k ∈ Finset.range (n + 1 + 1), (Nat.choose (n + 1 + k) k : ℚ) / 2 ^ k
        = (∑ k ∈ Finset.range (n + 1), (Nat.choose (n + 1 + k) k : ℚ) / 2 ^ k)
          + (Nat.choose (n + 1 + (n + 1)) (n + 1) : ℚ) / 2 ^ (n + 1) := Finset.sum_range_succ _ _
    have hT : ∑ k ∈ Finset.range (n + 1), (Nat.choose (n + 1 + k) k : ℚ) / 2 ^ k
        = ∑ j ∈ Finset.range n, ((Nat.choose (n + 1 + j) j : ℚ) / 2 ^ (j + 1)
            + (Nat.choose (n + 1 + j) (j + 1) : ℚ) / 2 ^ (j + 1)) + 1 := by
      rw [Finset.sum_range_succ']
      congr 1
      · refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [show n + 1 + (j + 1) = n + 1 + j + 1 by omega, Nat.choose_succ_succ']
        push_cast
        ring
      · simp
    have hsplit : ∑ j ∈ Finset.range n, ((Nat.choose (n + 1 + j) j : ℚ) / 2 ^ (j + 1)
            + (Nat.choose (n + 1 + j) (j + 1) : ℚ) / 2 ^ (j + 1))
        = ∑ j ∈ Finset.range n, (Nat.choose (n + 1 + j) j : ℚ) / 2 ^ (j + 1)
          + ∑ j ∈ Finset.range n, (Nat.choose (n + 1 + j) (j + 1) : ℚ) / 2 ^ (j + 1) :=
      Finset.sum_add_distrib
    have hA : ∑ j ∈ Finset.range n, (Nat.choose (n + 1 + j) j : ℚ) / 2 ^ (j + 1)
        = 1 / 2 * ∑ j ∈ Finset.range n, (Nat.choose (n + 1 + j) j : ℚ) / 2 ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    have hB : ∑ j ∈ Finset.range n, (Nat.choose (n + 1 + j) (j + 1) : ℚ) / 2 ^ (j + 1) + 1
        = ∑ k ∈ Finset.range (n + 1), (Nat.choose (n + k) k : ℚ) / 2 ^ k := by
      rw [Finset.sum_range_succ']
      congr 1
      · refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [show n + 1 + j = n + (j + 1) by omega]
      · simp
    have hTs : ∑ k ∈ Finset.range (n + 1), (Nat.choose (n + 1 + k) k : ℚ) / 2 ^ k
        = ∑ k ∈ Finset.range n, (Nat.choose (n + 1 + k) k : ℚ) / 2 ^ k
          + (Nat.choose (n + 1 + n) n : ℚ) / 2 ^ n := Finset.sum_range_succ _ _
    have hC : (Nat.choose (n + 1 + (n + 1)) (n + 1) : ℚ) = 2 * Nat.choose (n + 1 + n) n := by
      have h1 : n + 1 + (n + 1) = n + 1 + n + 1 := by omega
      have h2 : Nat.choose (n + 1 + n) (n + 1) = Nat.choose (n + 1 + n) n :=
        Nat.choose_symm_of_eq_add (by omega)
      rw [h1, Nat.choose_succ_succ', h2]
      push_cast
      ring
    have hD : (Nat.choose (n + 1 + (n + 1)) (n + 1) : ℚ) / 2 ^ (n + 1)
        = (Nat.choose (n + 1 + n) n : ℚ) / 2 ^ n := by
      rw [hC]
      ring
    have hp : (2 : ℚ) ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [hS]
    linarith
