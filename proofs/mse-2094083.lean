import OMAStatements.S_mse_2094083
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2094083.main := by
  intro n hn
  have hx : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 := Real.sum_le_exp_of_nonneg hx.le (n + 1)
  rw [Finset.sum_range_succ] at h1
  have h0 : 0 < ∑ i ∈ Finset.range n, (n : ℝ) ^ i / (Nat.factorial i : ℝ) :=
    Finset.sum_pos (fun i _ => by positivity) (Finset.nonempty_range_iff.mpr (by omega))
  have h2 : (n : ℝ) ^ n / (n.factorial : ℝ) < Real.exp n := by linarith
  rw [div_lt_iff₀ (by positivity)] at h2
  rw [div_pow, ← Real.exp_nat_mul, mul_one, div_lt_iff₀ (Real.exp_pos _)]
  linarith
