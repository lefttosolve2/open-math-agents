import OMAReductions.R_Erdos238_erdos_238_R2
import Mathlib

-- READY step Erdos238.erdos_238.R2.H1 | PR 116637 | by LB3 (claude-code, claude-opus-5-5)

open Filter Real in
theorem OMA.solution : OMA.R_Erdos238_erdos_238_R2.H1 := by
  intro h c₁ hc₁ c₂ hc₂
  obtain ⟨N, hN⟩ := h (2 * ⌈c₁⌉₊ + 1) ⌈c₂⌉₊
  rw [Filter.eventually_atTop]
  refine ⟨max (N : ℝ) 2, fun x hx => ?_⟩
  have hx2 : (2 : ℝ) ≤ x := le_of_max_le_right hx
  have hxN : (N : ℝ) ≤ x := le_of_max_le_left hx
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hX : N ≤ ⌊x⌋₊ := Nat.le_floor hxN
  have hX2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx2)
  obtain ⟨k, hk, f, m, hf, hg⟩ := hN ⌊x⌋₊ hX
  refine ⟨k, ?_, f, m, fun i => ⟨le_trans (by exact_mod_cast (hf i).1) (Nat.floor_le hx0),
    (hf i).2⟩, fun i => lt_of_le_of_lt (Nat.le_ceil c₂) (by exact_mod_cast hg i)⟩
  set X := ⌊x⌋₊ with hXd
  set L := Nat.log 2 X with hLd
  have hL1 : 1 ≤ L := Nat.le_log_of_pow_le one_lt_two (by simpa using hX2)
  have hXlt : X < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self one_lt_two X
  have hxlt : x < (2 : ℝ) ^ (L + 1) := by
    have h1 : x < (X : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : ((X + 1 : ℕ) : ℝ) ≤ ((2 ^ (L + 1) : ℕ) : ℝ) := by exact_mod_cast hXlt
    push_cast at h2; linarith
  have hlogx : Real.log x < ((L : ℝ) + 1) * Real.log 2 := by
    have := Real.log_lt_log (by linarith) hxlt
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl20 : 0 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hlog2L : Real.log x < 2 * L := by nlinarith
  have hkR : ((2 * ⌈c₁⌉₊ + 1 : ℕ) : ℝ) * (L : ℝ) < (k : ℝ) := by exact_mod_cast hk
  push_cast at hkR
  have hc : c₁ ≤ (⌈c₁⌉₊ : ℝ) := Nat.le_ceil _
  have e1 : c₁ * Real.log x < c₁ * (2 * L) := mul_lt_mul_of_pos_left hlog2L hc₁
  have e2 : c₁ * (2 * L) ≤ (⌈c₁⌉₊ : ℝ) * (2 * L) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  nlinarith
