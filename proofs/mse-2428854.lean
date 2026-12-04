import OMAStatements.S_mse_2428854
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2428854.main := by
  have g : ∀ m : ℕ, ∑ i ∈ Finset.Icc 1 m, i = (m + 1).choose 2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, show (k + 1 + 1).choose 2 = (k + 1).choose 1 + (k + 1).choose 2 from Nat.choose_succ_succ' (k + 1) 1, Nat.choose_one_right]
      ring
  intro n
  induction n with
  | zero => simp <;> rfl
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, mul_zero, add_zero]
    have hc : ∀ i ∈ Finset.Icc 1 k, i * (k + 1 - i) = i * (k - i) + i := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      rw [show k + 1 - i = (k - i) + 1 by omega]
      ring
    rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, ih, g, show (k + 1 + 1).choose 3 = (k + 1).choose 2 + (k + 1).choose 3 from Nat.choose_succ_succ' (k + 1) 2]
    ring
