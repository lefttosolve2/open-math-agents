import OMAStatements.S_mse_1024420
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1024420.main := by
  intro k hk hev x hS
  have hodd : Odd (k + 1) := hev.add_one
  have h1 : x ^ (k + 1) = 1 := by
    have h2 := geom_sum_mul x (k + 1)
    rw [hS, zero_mul] at h2
    linarith
  have hx : x = 1 := by
    rcases le_or_gt 0 x with h0 | h0
    · exact (pow_eq_one_iff_of_nonneg h0 (by omega)).mp h1
    · have h3 := hodd.pow_neg h0
      linarith
  subst hx
  simp at hS
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
