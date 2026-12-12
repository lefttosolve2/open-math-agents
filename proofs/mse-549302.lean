import OMAStatements.S_mse_549302
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_549302.main := by
  refine ⟨⟨fun p q h => ?_, fun p => ⟨(2 * p.1 - 3 * p.2, -p.1 + 2 * p.2), ?_⟩⟩, fun p => ⟨?_, ?_⟩⟩
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext (by linarith [h.1, h.2]) (by linarith [h.1, h.2])
  · exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  · exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  · exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)
