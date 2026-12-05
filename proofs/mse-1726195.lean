import OMAStatements.S_mse_1726195
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1726195.main := by
  intro n
  have s1 : ∀ m : ℕ, ∑ i ∈ Finset.Icc 1 m, (i : ℚ) = m * (m + 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast; ring
  have s2 : ∀ m : ℕ, ∑ i ∈ Finset.Icc 1 m, (i : ℚ) ^ 2 = m * (m + 1) * (2 * m + 1) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast; ring
  have e : ∀ i ∈ Finset.Icc 1 n, ((n : ℚ) + 1 - i) * ((n : ℚ) + i) =
      ((n : ℚ) * (n + 1) + i) - (i : ℚ) ^ 2 := by
    intro i _; ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Nat.card_Icc, s1, s2]
  simp only [nsmul_eq_mul, Nat.add_sub_cancel]
  ring
