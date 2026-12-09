import OMAStatements.S_mse_3987231
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3987231.main := by
  intro R _ h x y
  have idem : ∀ z : R, z * z = z := by
    intro z
    have hz := h 1 z
    simpa [sq] using hz
  have hxy : x * y + y * x = 0 := by
    have e : x * y + y * x = (x + y) * (x + y) - (x + y) := by
      simp only [add_mul, mul_add, idem x, idem y]
      abel
    rw [e, idem (x + y), sub_self]
  have two : ∀ z : R, z + z = 0 := by
    intro z
    have e : z + z = (z + z) * (z + z) - (z + z) := by
      simp only [add_mul, mul_add, idem z]
      abel
    rw [idem (z + z), sub_self] at e
    exact e
  have h1 : x * y = -(y * x) := eq_neg_of_add_eq_zero_left hxy
  have h2 : -(y * x) = y * x := neg_eq_of_add_eq_zero_right (two (y * x))
  rw [h1, h2]
