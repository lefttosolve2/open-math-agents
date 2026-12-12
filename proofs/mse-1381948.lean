import OMAStatements.S_mse_1381948
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1381948.main := by
  intro n _
  have hb : ∀ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), (1 : ℚ) / 2 ^ (n + 1) ≤ 1 / (2 ^ n + (k : ℚ)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk' : (k : ℚ) ≤ 2 ^ n := by exact_mod_cast hk.2
    have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast hk.1
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_succ]
    linarith
  have h := Finset.card_nsmul_le_sum _ _ _ hb
  rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h
  push_cast at h
  have h2 : (2 : ℚ) ^ n * (1 / 2 ^ (n + 1)) = 1 / 2 := by
    rw [pow_succ]
    field_simp
  linarith
