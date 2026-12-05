import OMAStatements.S_mse_1470031
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1470031.main := by
  rintro ⟨e⟩
  generalize hx : e.symm 1 = x
  obtain ⟨a, b⟩ := x
  have e1 : e (a, b) = 1 := by rw [← hx]; simp
  have h3 : ∀ a : ZMod 3, (3 : ℕ) • a = 0 := by decide
  have h4 : (3 : ℕ) • ((a, b) : ZMod 3 × ZMod 3) = 0 := Prod.ext (h3 a) (h3 b)
  have h5 := map_nsmul e 3 (a, b)
  rw [h4, map_zero, e1] at h5
  revert h5
  decide
