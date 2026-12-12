import OMAStatements.S_mse_2827221
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2827221.main := by
  intro n N hn hrec
  have claim : ∀ d k, k + d = n → N k = (Nat.factorial k : ℝ) * ∑ j ∈ Finset.Ico k (n + 1), 1 / (Nat.factorial j : ℝ) := by
    intro d
    induction d with
    | zero =>
      intro k hk
      simp only [add_zero] at hk
      subst hk
      rw [Nat.Ico_succ_singleton, Finset.sum_singleton, hn]
      have : (Nat.factorial k : ℝ) ≠ 0 := by positivity
      field_simp
    | succ d ih =>
      intro k hk
      have hkn : k < n := by omega
      rw [hrec k hkn, ih (k + 1) (by omega), Finset.sum_eq_sum_Ico_succ_bot (by omega : k < n + 1)]
      rw [Nat.factorial_succ]
      push_cast
      have h1 : (Nat.factorial k : ℝ) ≠ 0 := by positivity
      have h2 : (k : ℝ) + 1 ≠ 0 := by positivity
      first | (field_simp; ring) | field_simp
  have := claim n 0 (by omega)
  rw [this, Nat.factorial_zero, Nat.cast_one, one_mul, Finset.range_eq_Ico]
