import OMAStatements.S_mse_4328348
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4328348.main := by
  intro R _ a b h1 h2
  have hsq : b * b = a := by rw [← sq, h2]
  have hba : b * a = b := by
    calc b * a = b * (b * b) := by rw [hsq]
      _ = (b * b) * b := by rw [mul_assoc]
      _ = a * b := by rw [hsq]
      _ = b := h1
  have haa : a * a = a := by
    calc a * a = a * (b * b) := by rw [hsq]
      _ = (a * b) * b := by rw [mul_assoc]
      _ = a := by rw [h1, hsq]
  have hu : (b + 1 - a) * (b + 1 - a) = 1 := by
    have e : (b + 1 - a) * (b + 1 - a) = b * b + b - b * a + b + 1 - a - a * b - a + a * a := by noncomm_ring
    rw [e, hsq, hba, h1, haa]
    abel
  refine ⟨⟨b + 1 - a, b + 1 - a, hu, hu⟩, ?_, ?_⟩
  · show (b + 1 - a) * b = a
    have e : (b + 1 - a) * b = b * b + b - a * b := by noncomm_ring
    rw [e, hsq, h1]
    abel
  · show b * (b + 1 - a) = a
    have e : b * (b + 1 - a) = b * b + b - b * a := by noncomm_ring
    rw [e, hsq, hba]
    abel
