import OMAStatements.S_mse_757702
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_757702.main := by
  intro n
  induction n with
  | zero => exact ⟨1, by ring⟩
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨(Polynomial.X + 1) ^ (2 * k + 1) + Polynomial.X * q, by linear_combination Polynomial.X * hq⟩
