import OMAStatements.S_mse_1081020
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1081020.main := by
  intro R _ a b h
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair] at h ⊢
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u ^ 3 * a + 3 * u ^ 2 * v * b, 3 * u * v ^ 2 * a + v ^ 3 * b, ?_⟩
  calc (u ^ 3 * a + 3 * u ^ 2 * v * b) * a ^ 2 + (3 * u * v ^ 2 * a + v ^ 3 * b) * b ^ 2
      = (u * a + v * b) ^ 3 := by ring
    _ = 1 := by rw [huv, one_pow]
