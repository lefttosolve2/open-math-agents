import OMAStatements.S_mse_1575258
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1575258.main := by
  intro s h0 hs
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero =>
    rw [hs 0, h0]
    apply Real.sqrt_le_sqrt
    have := Real.sqrt_nonneg (Real.sqrt 2)
    linarith
  | succ n ih =>
    calc s (n + 1) = Real.sqrt (2 + Real.sqrt (s n)) := hs n
      _ ≤ Real.sqrt (2 + Real.sqrt (s (n + 1))) :=
        Real.sqrt_le_sqrt (by linarith [Real.sqrt_le_sqrt ih])
      _ = s (n + 1 + 1) := (hs (n + 1)).symm
