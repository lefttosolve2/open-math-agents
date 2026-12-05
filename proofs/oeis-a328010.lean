import OMAStatements.S_oeis_a328010
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a328010.main := by
  have step : ∀ m, OMA.S_oeis_a328010.a328010 (m+1) = if OMA.S_oeis_a328010.a328010 m % 2 = 0 then OMA.S_oeis_a328010.a328010 m / 2 else 5 * OMA.S_oeis_a328010.a328010 m + 1 := fun m => rfl
  intro n
  induction n with
  | zero => decide
  | succ n ih => rw [show n + 1 + 10 = (n + 10) + 1 by omega, step (n+10), step n, ih]
