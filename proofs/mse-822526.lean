import OMAStatements.S_mse_822526
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_822526.main := by
  have aux : ∀ n : ℕ, (∏ k ∈ Finset.range n, (2 * (k : ℝ) + 1)) ≤ 2 ^ n * (Nat.factorial n : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ j ih =>
      rw [Finset.prod_range_succ, Nat.factorial_succ]
      push_cast
      have hP : 0 ≤ ∏ k ∈ Finset.range j, (2 * (k : ℝ) + 1) := Finset.prod_nonneg (fun k _ => by positivity)
      have hF : (0 : ℝ) < (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      calc (∏ k ∈ Finset.range j, (2 * (k : ℝ) + 1)) * (2 * (j : ℝ) + 1)
          ≤ (2 ^ j * (Nat.factorial j : ℝ)) * (2 * (j : ℝ) + 1) := mul_le_mul_of_nonneg_right ih (by linarith)
        _ ≤ 2 ^ (j + 1) * (((j : ℝ) + 1) * (Nat.factorial j : ℝ)) := by
          rw [pow_succ (2 : ℝ) j]
          nlinarith [mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) j) hF]
  intro n
  rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos n)]
  exact aux n
