import OMAStatements.S_mse_1241280
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1241280.main := by
  intro R S _ _ φ hφ
  obtain ⟨r, hr⟩ := hφ 1
  calc φ 1 = φ 1 * φ r := by rw [hr, mul_one]
    _ = φ (1 * r) := (map_mul φ 1 r).symm
    _ = 1 := by rw [one_mul, hr]
