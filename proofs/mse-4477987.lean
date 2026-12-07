import OMAStatements.S_mse_4477987
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4477987.main := by
  intro G _ A B hA hB hAB z hz
  rw [Subgroup.mem_center_iff]
  intro g
  obtain ⟨a, ha, b, hb, rfl⟩ := hAB g
  have hzA : z ∈ A := (Subgroup.mem_inf.mp hz).1
  have hzB : z ∈ B := (Subgroup.mem_inf.mp hz).2
  have h1 := hA a ha z hzA
  have h2 := hB b hb z hzB
  calc a * b * z = a * (b * z) := mul_assoc _ _ _
    _ = a * (z * b) := by rw [h2]
    _ = (a * z) * b := (mul_assoc _ _ _).symm
    _ = (z * a) * b := by rw [h1]
    _ = z * (a * b) := mul_assoc _ _ _
