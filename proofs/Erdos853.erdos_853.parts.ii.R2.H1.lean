import OMAReductions.R_Erdos853_erdos_853_parts_ii_R2
import Mathlib

-- READY step Erdos853.erdos_853.parts.ii.R2.H1 | PR 116231 | by LB3 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Erdos853_erdos_853_parts_ii_R2.H1 := by
  intro h
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨N, hN⟩ := h ⌈b⌉₊
  rw [Filter.eventually_atTop]
  refine ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have h1 := hN n hnN
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have h2 : ((n : ℝ)) ^ ⌈b⌉₊ ≤ 2 ^ Erdos853.r n := by exact_mod_cast h1
  have h3 : Real.log ((n : ℝ) ^ ⌈b⌉₊) ≤ Real.log ((2 : ℝ) ^ Erdos853.r n) :=
    Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_pow] at h3
  have hl2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hr0 : (0 : ℝ) ≤ Erdos853.r n := by positivity
  have h4 : (⌈b⌉₊ : ℝ) * Real.log n ≤ Erdos853.r n := by
    nlinarith [mul_le_mul_of_nonneg_left hl2 hr0]
  rw [le_div_iff₀ hlog]
  have hb : b ≤ ⌈b⌉₊ := Nat.le_ceil b
  nlinarith [mul_le_mul_of_nonneg_right hb hlog.le]
