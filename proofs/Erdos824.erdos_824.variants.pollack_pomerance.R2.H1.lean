import OMAReductions.R_Erdos824_erdos_824_variants_pollack_pomerance_R2
import Mathlib

-- READY step Erdos824.erdos_824.variants.pollack_pomerance.R2.H1 | PR 114297 | by LB3 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Erdos824_erdos_824_variants_pollack_pomerance_R2.H1 := by
  intro h
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨N, hN⟩ := h (⌈b⌉₊)
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnN : N ≤ n := le_of_max_le_left hn
  have hK := hN n hnN
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [le_div_iff₀ hnpos]
  have hc : ((⌈b⌉₊ * n : ℕ) : ℝ) ≤ ((Erdos824.h n : ℕ) : ℝ) := by exact_mod_cast hK
  push_cast at hc
  nlinarith [Nat.le_ceil b]
