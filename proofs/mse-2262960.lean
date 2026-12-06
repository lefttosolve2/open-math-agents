import OMAStatements.S_mse_2262960
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2262960.main := by
  intro k hk
  refine ⟨k + 1, ?_⟩
  have hs : ∀ m : ℕ, ∑ i ∈ Finset.Icc 1 m, (i : ℚ) = m * (m + 1) / 2 := by
    intro m
    induction m with
    | zero =>
      rw [Finset.Icc_eq_empty_of_lt (by norm_num)]
      simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      ring
  rw [hs k]
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  push_cast
  rw [div_div, mul_comm (2 : ℚ) (k : ℚ), mul_div_mul_left _ _ hk0]
