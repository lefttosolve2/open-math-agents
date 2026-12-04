import OMAStatements.S_mse_1862918
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1862918.main := by
  intro n
  have hr := Finset.sum_range_reflect (fun j => (2 * n + j).choose (2 * n)) (n + 1)
  beta_reduce at hr
  have e1 : ∑ k ∈ Finset.range (n + 1), (3 * n - k).choose (2 * n) =
      ∑ j ∈ Finset.range (n + 1), (2 * n + (n + 1 - 1 - j)).choose (2 * n) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    congr 1
    omega
  have e2 : ∑ j ∈ Finset.range (n + 1), (2 * n + j).choose (2 * n) = ∑ i ∈ Finset.Icc (2 * n) (3 * n), i.choose (2 * n) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, show 3 * n + 1 - 2 * n = n + 1 by omega]
  rw [e1, hr, e2, Nat.sum_Icc_choose, ← Nat.choose_symm (show n ≤ 3 * n + 1 by omega), show 3 * n + 1 - n = 2 * n + 1 by omega]
