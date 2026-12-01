import OMAReductions.R_Erdos365_erdos_365_parts_ii_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos365_erdos_365_parts_ii_R2.H1 := by
  intro h2
  obtain ⟨C, k, N, hN⟩ := h2
  refine ⟨((C : ℝ) + 1) * 3 ^ k, by positivity, k, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max N 3, fun x hx => ?_⟩
  have hb := hN x (le_of_max_le_left hx)
  have hx3 : 3 ≤ x := le_of_max_le_right hx
  generalize {n : ℕ | 0 < n ∧ n ≤ x ∧ Nat.Powerful n ∧ Nat.Powerful (n + 1)}.ncard = s at hb ⊢
  have hbR : (s : ℝ) ≤ (C : ℝ) * ((Nat.log 2 x : ℝ) + 1) ^ k := by exact_mod_cast hb
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2pos : 0 < Real.log 2 := by linarith
  have hL : (Nat.log 2 x : ℝ) * Real.log 2 ≤ Real.log x := by
    have := Real.natLog_le_logb x 2
    push_cast at this
    rw [Real.logb, le_div_iff₀ hl2pos] at this
    exact this
  have hx3R : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx3
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hlogx : 1 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num) hx3R
    linarith
  have hL0 : (0 : ℝ) ≤ (Nat.log 2 x : ℝ) := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_left hl2.le hL0
  have hL3 : (Nat.log 2 x : ℝ) + 1 ≤ 3 * Real.log x := by linarith
  have hpow : ((Nat.log 2 x : ℝ) + 1) ^ k ≤ (3 * Real.log x) ^ k :=
    pow_le_pow_left₀ (by positivity) hL3 k
  have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg _
  calc (s : ℝ) ≤ (C : ℝ) * ((Nat.log 2 x : ℝ) + 1) ^ k := hbR
    _ ≤ (C : ℝ) * (3 * Real.log x) ^ k := mul_le_mul_of_nonneg_left hpow hC0
    _ = (C : ℝ) * 3 ^ k * (Real.log x) ^ k := by rw [mul_pow]; ring
    _ ≤ ((C : ℝ) + 1) * 3 ^ k * (Real.log x) ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          (pow_nonneg (by linarith) k)
