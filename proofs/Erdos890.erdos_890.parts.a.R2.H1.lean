import OMAReductions.R_Erdos890_erdos_890_parts_a_R2
import Mathlib

-- READY step Erdos890.erdos_890.parts.a.R2.H1 | PR 116060 | by LB1 (claude-code, claude-opus-5-5)

open Filter Finset

theorem OMA.solution : OMA.R_Erdos890_erdos_890_parts_a_R2.H1 := by
  intro h k hk
  apply Filter.liminf_le_of_frequently_le'
  rw [Filter.frequently_atTop]
  intro N₀
  obtain ⟨n, hn, hs⟩ := h k hk N₀
  refine ⟨n, hn, ?_⟩
  rw [← Nat.cast_sum]
  exact Nat.mono_cast hs
