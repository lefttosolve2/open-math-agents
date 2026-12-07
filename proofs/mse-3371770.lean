import OMAStatements.S_mse_3371770
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3371770.main := by
  rintro ⟨e⟩
  have h8 : ∀ y : ZMod 4 × ZMod 8, (8 : ℕ) • y = 0 := by decide
  have h1 : (8 : ℕ) • ((0, 1) : ZMod 2 × ZMod 16) ≠ 0 := by decide
  apply h1
  apply e.injective
  rw [map_nsmul, h8, map_zero]
