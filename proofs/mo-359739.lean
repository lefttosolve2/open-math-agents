import OMAStatements.S_mo_359739
import Mathlib

/-!
# The iterates of `x ↦ e^x - 1` from `1` grow at least linearly

`e^x ≥ 1 + x + x²/2` for `x ≥ 0`, so `u (n+1) ≥ u n + (u n)²/2 ≥ u n + 1/2` once `u n ≥ 1`.
-/

open OMA.S_mo_359739 in
theorem OMA.solution : type_of% @OMA.S_mo_359739.main := by
  intro n
  induction n with
  | zero => simp [u]
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : 1 ≤ u k := by linarith
    have h2 := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ u k)
    have h3 : u (k + 1) = Real.exp (u k) - 1 := rfl
    rw [h3]
    push_cast
    nlinarith
