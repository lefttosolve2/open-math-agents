import OMAStatements.S_mse_972339
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_972339.main := by
  intro n A hd i j
  have hu : IsUnit A.det := by
    rcases hd with h | h
    · rw [h]
      exact isUnit_one
    · rw [h]
      exact isUnit_one.neg
  have h1 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hu
  have h2 : (Int.castRingHom ℚ).mapMatrix A * (Int.castRingHom ℚ).mapMatrix A⁻¹ = 1 := by
    rw [← map_mul, h1, map_one]
  have h3 : (A.map (Int.cast : ℤ → ℚ))⁻¹ = A⁻¹.map (Int.cast : ℤ → ℚ) := Matrix.inv_eq_right_inv h2
  rw [h3]
  exact ⟨A⁻¹ i j, rfl⟩
