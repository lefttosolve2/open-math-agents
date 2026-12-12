import OMAStatements.S_mse_1090536
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1090536.main := by
  intro f hf
  obtain ⟨⟨a, b⟩, hp⟩ := hf 1
  have h3 : ∀ a : ZMod 3, (3 : ℕ) • a = 0 := by decide
  have h4 : (3 : ℕ) • ((a, b) : ZMod 3 × ZMod 3) = 0 := Prod.ext (h3 a) (h3 b)
  have e := map_nsmul f 3 (a, b)
  rw [h4, map_zero, hp] at e
  revert e
  decide
