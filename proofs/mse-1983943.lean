import OMAStatements.S_mse_1983943
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1983943.main := by
  intro n
  have h : ∀ i ∈ Finset.Icc (2 ^ n + 1 : ℕ) (2 ^ (n + 1)), (1 : ℝ) / (2 : ℝ) ^ (n + 1) ≤ (1 : ℝ) / ((i : ℕ) : ℝ) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hi0 : (0 : ℝ) < ((i : ℕ) : ℝ) := by
      have : 0 < i := by omega
      exact_mod_cast this
    apply one_div_le_one_div_of_le hi0
    exact_mod_cast hi.2
  have h2 := Finset.sum_le_sum h
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h2
  have e : 2 ^ (n + 1) + 1 - (2 ^ n + 1) = 2 ^ n := by
    rw [pow_succ]
    generalize 2 ^ n = t
    omega
  rw [e] at h2
  have h3 : ((2 ^ n : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (n + 1)) = 1 / 2 := by
    push_cast
    rw [pow_succ]
    field_simp
    <;> ring
  linarith
