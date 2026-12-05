import OMAStatements.S_mo_217402
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_217402.main := by
  intro R _ q n m f hq hn h
  obtain ⟨a, b, hab⟩ := IsCoprime.mul_left hq hn
  rw [h] at hab
  exact IsUnit.of_mul_eq_one (a * m + b) (by linear_combination hab)
