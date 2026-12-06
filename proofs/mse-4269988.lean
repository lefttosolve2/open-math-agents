import OMAStatements.S_mse_4269988
import Mathlib

/-!
# Proof of MSE 4269988: The factor gap in the intermediate cases

1. Any integer `m` strictly between `min (2^r) t` and `max (2^r) t` forces `2 ≤ |2^r - t|`.
2. `(p, k, m, r, t) = (5, 1, 7, 2, 11)` gives an explicit witness to all arithmetic
   conditions (`7^2 = 5^1 + 2^2 * 11`).
-/

theorem OMA.solution : type_of% @OMA.S_mse_4269988.main := by
  constructor
  · intro m t r hmin hmax
    rcases le_total ((2 : ℤ) ^ r) t with h | h
    · rw [min_eq_left h] at hmin
      rw [max_eq_right h] at hmax
      rw [abs_sub_comm, abs_of_nonneg (by omega)]
      omega
    · rw [min_eq_right h] at hmin
      rw [max_eq_left h] at hmax
      rw [abs_of_nonneg (by omega)]
      omega
  · refine ⟨5, 1, 7, 2, 11, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
