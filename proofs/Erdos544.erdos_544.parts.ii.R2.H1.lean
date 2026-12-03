import OMAReductions.R_Erdos544_erdos_544_parts_ii_R2
import Mathlib

-- READY step Erdos544.erdos_544.parts.ii.R2.H1 | PR 117221 | by LB3 (claude-code, claude-opus-5-5)

open Filter in
theorem OMA.solution : OMA.R_Erdos544_erdos_544_parts_ii_R2.H1 := by
  intro h
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := h (⌈1 / c⌉₊ + 1)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun k hk => ?_⟩
  have hm := hN k hk
  set d : ℤ := (SimpleGraph.classicalRamsey 3 (k + 1) : ℤ) - (SimpleGraph.classicalRamsey 3 k : ℤ)
  have hdR : ((SimpleGraph.classicalRamsey 3 (k + 1) : ℝ) - (SimpleGraph.classicalRamsey 3 k : ℝ))
      = ((d : ℤ) : ℝ) := by simp [d]
  rw [hdR, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  have hmR : (((⌈1 / c⌉₊ + 1 : ℕ) : ℤ) : ℝ) * |((d : ℤ) : ℝ)| ≤ (k : ℝ) := by
    rw [← Int.cast_abs]; exact_mod_cast hm
  push_cast at hmR
  have h1 : 1 / c ≤ (⌈1 / c⌉₊ : ℝ) := Nat.le_ceil _
  have hcm : 1 ≤ c * ((⌈1 / c⌉₊ : ℝ) + 1) := by
    rw [div_le_iff₀ hc] at h1; nlinarith
  have hf0 : (0 : ℝ) ≤ |((d : ℤ) : ℝ)| := abs_nonneg _
  nlinarith
