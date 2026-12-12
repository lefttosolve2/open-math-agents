import OMAStatements.S_mse_2946550
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2946550.main := by
  have g : ∀ m : ℕ, 2 * ∑ i ∈ Finset.Icc 1 m, i = m * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
      ring
  intro n x hgt
  by_contra hc
  push_neg at hc
  have hle := Finset.sum_le_sum hc
  have g2 := g n
  generalize n * (n + 1) = t at hgt g2
  generalize ∑ i ∈ Finset.Icc 1 n, x i = X at hgt hle
  generalize ∑ i ∈ Finset.Icc 1 n, i = S at hle g2
  omega
