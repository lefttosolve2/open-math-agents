import OMAStatements.S_mse_123994
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_123994.main := by
  refine ⟨fun p hp => ⟨?_, ?_⟩, fun a => ⟨by ring, ⟨a ^ 2, by ring⟩, ⟨3 * a ^ 2, by ring⟩, ⟨8575 * a ^ 7, by ring⟩⟩⟩
  · rw [hp.neg_one_pow]; norm_num
  · unfold OMA.S_mse_123994.primitive
    decide
