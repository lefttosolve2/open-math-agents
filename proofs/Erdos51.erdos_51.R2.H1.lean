import OMAReductions.R_Erdos51_erdos_51_R2
import Mathlib

-- READY step Erdos51.erdos_51.R2.H1 | PR 114709 | by LB3 (claude-code, claude-opus-5-5)

open Filter in
theorem OMA.solution : OMA.R_Erdos51_erdos_51_R2.H1 := by
  rintro ⟨A, n, hA, hl, hK⟩
  refine ⟨A, n, hA, hl, ?_⟩
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨N, hN⟩ := hK ⌈b⌉₊
  obtain ⟨a0, ha0A, ha0⟩ := hA.exists_gt (max N 1)
  haveI : Nonempty A := ⟨⟨a0, ha0A⟩⟩
  rw [Filter.eventually_atTop]
  refine ⟨⟨a0, ha0A⟩, fun a ha => ?_⟩
  have hle : a0 ≤ (a : ℕ) := ha
  have h1 : 1 ≤ (a : ℕ) := by omega
  have hN' : N ≤ (a : ℕ) := by omega
  have hk := hN a hN'
  have hapos : (0 : ℝ) < ((a : ℕ) : ℝ) := by exact_mod_cast h1
  rw [le_div_iff₀ hapos]
  have hc : ((⌈b⌉₊ * (a : ℕ) : ℕ) : ℝ) ≤ (n a : ℝ) := by exact_mod_cast hk
  push_cast at hc
  nlinarith [Nat.le_ceil b]
