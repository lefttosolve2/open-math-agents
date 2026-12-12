import OMAStatements.S_mse_2103534
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2103534.main := by
  intro x y hx hy
  rw [abs_lt] at hx hy ⊢
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  constructor <;> linarith
