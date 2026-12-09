import OMAStatements.S_mse_2416446
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2416446.main := by
  intro m hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hterm : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + m + 1) ^ 2 ≤ 1 / ((n : ℝ) + m) - 1 / ((n : ℝ) + m + 1) := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (0 : ℝ) < (n : ℝ) + m := by linarith
    rw [div_sub_div _ _ h1.ne' (by linarith), div_le_div_iff₀ (by positivity) (mul_pos h1 (by linarith))]
    nlinarith
  have htel : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + m) - 1 / ((n : ℝ) + m + 1)) = 1 / (m : ℝ) - 1 / ((N : ℝ) + m) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + m + 1) ^ 2 ≤ 1 / (m : ℝ) := by
    intro N
    have hN : (0 : ℝ) ≤ 1 / ((N : ℝ) + m) := by positivity
    calc ∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + m + 1) ^ 2
        ≤ ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + m) - 1 / ((n : ℝ) + m + 1)) := Finset.sum_le_sum (fun n _ => hterm n)
      _ = 1 / (m : ℝ) - 1 / ((N : ℝ) + m) := htel N
      _ ≤ 1 / (m : ℝ) := by linarith
  exact Real.tsum_le_of_sum_range_le (fun n => by positivity) hsum
