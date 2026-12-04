import OMAStatements.S_mse_1522059
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1522059.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add]
    have h2 : ∀ x ∈ Finset.range (2 ^ k), (1 : ℝ) / ((2 : ℝ) ^ k + 2 ^ k) ≤ (1 : ℝ) / (((2 ^ k + x : ℕ) : ℝ) + 1) := by
      intro x hx
      rw [Finset.mem_range] at hx
      apply one_div_le_one_div_of_le (by positivity)
      have hx1 : x + 1 ≤ 2 ^ k := hx
      have hx2 : ((x : ℝ) + 1) ≤ (2 : ℝ) ^ k := by exact_mod_cast hx1
      push_cast
      linarith
    have h3 := Finset.sum_le_sum h2
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
    have hp : (0 : ℝ) < 2 ^ k := by positivity
    have h4 : ((2 ^ k : ℕ) : ℝ) * ((1 : ℝ) / ((2 : ℝ) ^ k + 2 ^ k)) = 1 / 2 := by
      push_cast
      field_simp
      <;> ring
    push_cast at *
    linarith
