import OMAStatements.S_mse_2308843
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2308843.main := by
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n => ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  calc ∑ i ∈ Finset.Icc (1 : ℕ) n, ((i : ℝ)) ^ 2 ≤ ∑ i ∈ Finset.Icc (1 : ℕ) n, (n : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hin : (i : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hi).2
        exact pow_le_pow_left₀ (Nat.cast_nonneg i) hin 2
    _ = (n : ℝ) ^ 3 := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
        ring
