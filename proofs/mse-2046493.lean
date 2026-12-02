import OMAStatements.S_mse_2046493
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2046493.main := by
  intro x hx
  have h1 : x + 3 ≠ 0 := fun h => hx (by linarith)
  have e : 5 / (x + 3) + 2 / (2 * x + 6) = 6 / (x + 3) := by
    have h2 : 2 * x + 6 = 2 * (x + 3) := by ring
    rw [h2]
    field_simp
    ring
  rw [e]
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    subst h
    norm_num
