import OMAStatements.S_mse_508664
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_508664.main := by
  have hS : ∀ n : ℕ, ∑ k ∈ Finset.Icc (n + 1) (2 * n), (1 : ℝ) / k = ∑ k ∈ Finset.Ioc 0 (2 * n), (1 : ℝ) / k - ∑ k ∈ Finset.Ioc 0 n, (1 : ℝ) / k := by
    intro n
    have h1 : Finset.Icc (n + 1) (2 * n) = Finset.Ioc n (2 * n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [h1, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le n) (by omega : n ≤ 2 * n)]
    ring
  have hH : ∀ m : ℕ, ∑ k ∈ Finset.Ioc 0 (m + 1), (1 : ℝ) / k = ∑ k ∈ Finset.Ioc 0 m, (1 : ℝ) / k + 1 / ((m : ℝ) + 1) := by
    intro m
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le m)]
    push_cast
    ring
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show (2 + 1 : ℕ) = 3 from rfl, show 2 * 2 = 4 from rfl]
    rw [show Finset.Icc 3 4 = {3, 4} by decide, Finset.sum_pair (by norm_num)]
    norm_num
  | succ m hm ih =>
    rw [hS] at ih ⊢
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, hH, hH, hH]
    push_cast
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have e : (1 : ℝ) / (2 * m + 1) + 1 / (2 * m + 1 + 1) - 1 / (m + 1) = 1 / ((2 * m + 1) * (2 * m + 2)) := by
      field_simp
      ring
    have hpos : (0 : ℝ) < 1 / ((2 * m + 1) * (2 * m + 2)) := by positivity
    linarith
