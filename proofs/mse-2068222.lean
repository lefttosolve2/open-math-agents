import OMAStatements.S_mse_2068222
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2068222.main := by
  rintro ⟨x, y, z, h⟩
  have hall : ∀ a b c : ZMod 8, a ^ 2 + b ^ 2 + c ^ 2 ≠ 2015 := by decide +kernel
  have h2 := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at h2
  exact hall _ _ _ h2
