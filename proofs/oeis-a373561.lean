import OMAStatements.S_oeis_a373561
import Mathlib

open OMA.S_oeis_a373561 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a373561.main := fun n => by
  have s (n : ℕ) : 6 * ∑ j ∈ range n, ((j + 1 : ℕ) : ℤ) ^ 2 = n * (n + 1) * (2 * n + 1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
  have g : groupedSum n = (n : ℤ) ^ 2 * ∑ j ∈ range n, ((j + 1 : ℕ) : ℤ) ^ 2 := by
    rcases n with _ | n
    · simp [groupedSum]
    have wg (w : ℤ) : (∑ k ∈ Icc 1 (n + 1), if Int.gcd w (n + 1 : ℕ) = k then w else 0) = w := by
      rw [sum_ite_eq, if_pos]
      change Nat.gcd w.natAbs (n + 1) ∈ _
      exact mem_Icc.2 ⟨Nat.gcd_pos_of_pos_right _ n.succ_pos, Nat.le_of_dvd n.succ_pos (Nat.gcd_dvd_right _ _)⟩
    unfold groupedSum
    simp_rw [sum_comm (s := Icc 1 (n + 1)) (t := range (n + 1)), wg]
    simp only [weight, sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
    ring
  have := congrArg (Int.cast : ℤ → ℚ) (s n)
  rw [g]
  push_cast at this ⊢
  linear_combination -(n : ℚ) ^ 2 / 6 * this
