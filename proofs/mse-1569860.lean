import OMAStatements.S_mse_1569860
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1569860.main := by
  intro a h1 hrec
  have ha : ∀ k, 1 ≤ k → 2 * a k = k * (k + 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp [h1]
    | succ m hm ih =>
      rw [hrec (m + 1) (by omega), Nat.add_sub_cancel, mul_add, ih]
      ring
  have hs : ∀ n, 6 * ∑ k ∈ Finset.Icc 1 n, a k = n * (n + 1) * (n + 2) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
      have := ha (m + 1) (by omega)
      nlinarith [this]
  intro n
  rw [← hs n]
  exact (Nat.mul_div_cancel_left _ (by norm_num)).symm
