import OMAStatements.S_mse_1141157
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1141157.main := by
  intro n hn
  have hnn : n ≤ n ^ 2 := by nlinarith
  rw [Finset.Icc_eq_cons_Ioc hnn, Finset.sum_cons]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∀ k ∈ Finset.Ioc n (n ^ 2), (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / k := by
    intro k hk
    have h := Finset.mem_Ioc.mp hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le n) h.1)
    apply one_div_le_one_div_of_le hk0
    exact_mod_cast h.2
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at hsum
  have hc : ((n ^ 2 - n : ℕ) : ℝ) = (n : ℝ) ^ 2 - n := by
    rw [Nat.cast_sub hnn]
    push_cast
    ring
  rw [hc] at hsum
  have e : 1 / (n : ℝ) + ((n : ℝ) ^ 2 - n) * (1 / (n : ℝ) ^ 2) = 1 := by
    field_simp <;> ring
  linarith
