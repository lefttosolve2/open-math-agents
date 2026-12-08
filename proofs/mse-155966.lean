import OMAStatements.S_mse_155966
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_155966.main := by
  intro R _ u h
  obtain ⟨v, hv, huniq⟩ := h
  have h2 : v * u - 1 + v = v := by
    apply huniq
    show u * (v * u - 1 + v) = 1
    rw [mul_add, mul_sub, ← mul_assoc, hv, one_mul, mul_one, sub_self, zero_add]
  have hvu : v * u = 1 := by
    calc v * u = (v * u - 1 + v) - v + 1 := by abel
      _ = 1 := by rw [h2]; abel
  exact ⟨⟨u, v, hv, hvu⟩, rfl⟩
