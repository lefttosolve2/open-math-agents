import OMAStatements.S_mse_4263930
import Mathlib.Tactic

/-!
# Proof for MSE 4263930 (Quadratic factor-gap bound in intermediate cases)

We prove `OMA.S_mse_4263930.main` by splitting on `2^r ≤ t` vs `t ≤ 2^r` and using
nonnegativity of `(m - (min + 1)) * ((max - 1) - m)`.
-/

/-- Proves `OMA.S_mse_4263930.main`. -/
theorem OMA.solution : type_of% @OMA.S_mse_4263930.main := by
  intro m t r ht ⟨hmin, hmax⟩
  rcases le_total ((2 : ℤ) ^ r) t with hle | hle
  · rw [min_eq_left hle] at hmin
    rw [max_eq_right hle] at hmax
    rw [min_eq_left hle, abs_of_nonpos (by omega)]
    have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ r := by positivity
    have h1 : 0 ≤ m + (2 : ℤ) ^ r := by omega
    have h2 : 0 ≤ t - 1 - m := by omega
    nlinarith
  · rw [min_eq_right hle] at hmin
    rw [max_eq_left hle] at hmax
    rw [min_eq_right hle, abs_of_nonneg (by omega)]
    have h1 : 0 ≤ m + t := by omega
    have h2 : 0 ≤ (2 : ℤ) ^ r - 1 - m := by omega
    nlinarith
