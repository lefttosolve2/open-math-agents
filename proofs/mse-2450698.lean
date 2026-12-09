import OMAStatements.S_mse_2450698
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2450698.main := by
  rintro ⟨τ, h⟩
  have h1 := congrArg Equiv.Perm.sign h
  rw [map_pow, sign_finRotate, Int.units_sq] at h1
  exact absurd h1 (by decide)
