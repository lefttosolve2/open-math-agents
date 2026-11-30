import OMAReductions.R_Erdos554_erdos_554_R2
import Mathlib

-- READY step Erdos554.erdos_554.R2.H1 | PR 114988 | by LB1 (claude-code, claude-opus-5-5)

open Filter Topology SimpleGraph

theorem OMA.solution : OMA.R_Erdos554_erdos_554_R2.H1 := by
  intro h n hn
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := h n hn (⌈1 / ε⌉₊ + 1)
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨hpos, hle⟩ := hK k hk
  generalize SimpleGraph.multicolourGraphRamsey k (cycleGraph (2 * n + 1)) = a at hle ⊢
  generalize SimpleGraph.multicolourGraphRamsey k (completeGraph (Fin 3)) = b at hle hpos ⊢
  have hb : (0 : ℝ) < b := by exact_mod_cast hpos
  have hle' : ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) * a ≤ b := by exact_mod_cast hle
  have hM : 1 / ε < ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil (1 / ε)]
  have hM' : 1 < ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).1 hM
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hb]
  rcases ha.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · nlinarith [mul_le_mul_of_nonneg_left hle' hε.le]
