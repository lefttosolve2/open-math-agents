import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R2
import Mathlib

-- READY step Erdos126.erdos_126.variants.isLittleO.R2.H1 | PR 114987 | by LB3 (claude-code, claude-opus-5-5)

open Filter Asymptotics in
theorem OMA.solution : OMA.R_Erdos126_erdos_126_variants_isLittleO_R2.H1 := by
  intro h f hf
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := h f hf (⌈1 / c⌉₊ + 1) (by omega)
  rw [Filter.eventually_atTop]
  refine ⟨max N 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hb := hN n (le_of_max_le_left hn)
  set C := ⌈1 / c⌉₊
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hlogpos : 0 < Real.log n := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hbR : (n : ℝ) ^ ((C + 1) * f n) ≤ (2 : ℝ) ^ n := by exact_mod_cast hb
  have hlog : (((C + 1) * f n : ℕ) : ℝ) * Real.log n ≤ (n : ℝ) * Real.log 2 := by
    rw [← Real.log_pow, ← Real.log_pow]; exact Real.log_le_log (by positivity) hbR
  push_cast at hlog
  rw [mul_div_assoc', le_div_iff₀ hlogpos]
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl20 : 0 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h1 : 1 / c ≤ (C : ℝ) := Nat.le_ceil _
  have hcm : 1 ≤ c * ((C : ℝ) + 1) := by rw [div_le_iff₀ hc] at h1; nlinarith
  have hX : 0 ≤ (f n : ℝ) * Real.log n := by positivity
  have e1 : (f n : ℝ) * Real.log n ≤ c * ((C : ℝ) + 1) * ((f n : ℝ) * Real.log n) :=
    le_mul_of_one_le_left hX hcm
  have e2 : c * (((C : ℝ) + 1) * (f n : ℝ) * Real.log n) ≤ c * ((n : ℝ) * Real.log 2) :=
    mul_le_mul_of_nonneg_left hlog hc.le
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have e3 : c * ((n : ℝ) * Real.log 2) ≤ c * n := by
    apply mul_le_mul_of_nonneg_left _ hc.le; nlinarith
  nlinarith
