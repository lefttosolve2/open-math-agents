import OMAStatements.S_mse_316734
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_316734.main := by
  have S1 : ∀ n : ℕ, (∑ i ∈ Finset.Icc 1 n, (i : ℚ)) = n * (n + 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring
  have S2 : ∀ n : ℕ, (∑ i ∈ Finset.Icc 1 n, (i : ℚ) ^ 2) = n * (n + 1) * (2 * n + 1) / 6 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring
  intro n
  have e : (∑ i ∈ Finset.Icc 1 n, ((n : ℚ) + 1 - i) * (n - i)) = (∑ i ∈ Finset.Icc 1 n, ((n : ℚ) + 1) * n) - (2 * n + 1) * (∑ i ∈ Finset.Icc 1 n, (i : ℚ)) + ∑ i ∈ Finset.Icc 1 n, (i : ℚ) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [e, S1, S2, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  ring
