import OMAStatements.S_mse_4758958
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4758958.main := by
  intro n hn x hx
  have h1 := geom_sum_mul x (n + 1)
  rw [hx, zero_mul] at h1
  have h2 : x ^ (n + 1) = 1 ^ (n + 1) := by
    rw [one_pow]
    linarith
  have hx1 : x = 1 := (hn.add_one.strictMono_pow (R := ℝ)).injective h2
  rw [hx1] at hx
  simp at hx
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith
