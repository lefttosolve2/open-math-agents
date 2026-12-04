import OMAStatements.S_mse_733288
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_733288.main := by
  intro M _ h s
  obtain ⟨n, hn, hs⟩ := h s
  refine ⟨⟨s, s ^ (n - 1), ?_, ?_⟩, rfl⟩
  · rw [← pow_succ', Nat.sub_add_cancel (by omega), hs]
  · rw [← pow_succ, Nat.sub_add_cancel (by omega), hs]
