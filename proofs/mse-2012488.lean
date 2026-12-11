import OMAStatements.S_mse_2012488
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2012488.main := by
  have hsum : ∀ m : ℕ, 2 ≤ m → ∑ k ∈ Finset.Icc 2 m, Real.log k = Real.log (Nat.factorial m) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      rw [Finset.Icc_self, Finset.sum_singleton]
      norm_num [Nat.factorial]
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul (by positivity) (by positivity)]
      ring
  intro n hn
  have h2 : 2 ≤ Nat.factorial n := (Nat.factorial_le hn : Nat.factorial 2 ≤ Nat.factorial n)
  have hpos : (1 : ℝ) < Nat.factorial n := by exact_mod_cast (by omega : 1 < Nat.factorial n)
  have hL : 0 < Real.log (Nat.factorial n) := Real.log_pos hpos
  simp only [Real.logb, one_div, inv_div]
  rw [← Finset.sum_div, hsum n hn, div_self hL.ne']
