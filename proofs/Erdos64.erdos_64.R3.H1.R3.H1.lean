import OMAReductions.R_Erdos64_erdos_64_R3_H1_R3
import Mathlib

/-!
A cycle of length four is a cycle of length `2 ^ 2`, so the hypothesised four-cycle is itself
the required witness with `k = 2`.
-/

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R3.H1 := by
  intro V G _ _ _ _ h
  obtain ⟨v, c, hc, hl⟩ := h
  exact ⟨2, v, c, le_rfl, hc, by rw [hl]; norm_num⟩
