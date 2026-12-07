import OMAStatements.S_mse_2149371
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2149371.main := by
  intro M _ a b h1 h2
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  have key : ∀ x y z : M, y * x = 1 → x * z = 1 → IsUnit x := by
    intro x y z hyx hxz
    have hyz : y = z := by
      calc y = y * (x * z) := by rw [hxz, mul_one]
        _ = y * x * z := (mul_assoc _ _ _).symm
        _ = z := by rw [hyx, one_mul]
    exact ⟨⟨x, y, by rw [hyz]; exact hxz, hyx⟩, rfl⟩
  refine ⟨key a (↑v⁻¹ * b) (b * ↑u⁻¹) ?_ ?_, key b (↑u⁻¹ * a) (a * ↑v⁻¹) ?_ ?_⟩
  · rw [mul_assoc, ← hv, Units.inv_mul]
  · rw [← mul_assoc, ← hu, Units.mul_inv]
  · rw [mul_assoc, ← hu, Units.inv_mul]
  · rw [← mul_assoc, ← hv, Units.mul_inv]
