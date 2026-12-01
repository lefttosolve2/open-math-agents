import OMAReductions.R_OeisA34693_a_isBigO_R1
import Mathlib

open Filter

theorem OMA.solution : OMA.R_OeisA34693_a_isBigO_R1.H1 := by
  intro h2
  obtain ⟨C, N, hN⟩ := h2
  refine Asymptotics.IsBigO.of_bound (6 * (C : ℝ)) ?_
  rw [eventually_atTop]
  refine ⟨max N 16, fun n hn => ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  have hn16 : 16 ≤ n := le_of_max_le_right hn
  have hb := hN n hnN
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2pos : 0 < Real.log 2 := by linarith
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have hlogn : 4 * Real.log 2 ≤ Real.log n := by
    rw [← hlog16]
    exact Real.log_le_log (by norm_num) hnR
  have hlogn_pos : 0 < Real.log n := by linarith
  have hlln : 1 < Real.log (Real.log n) := by
    rw [Real.lt_log_iff_exp_lt hlogn_pos]
    linarith
  have hL1 : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hLR1 : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hL1
  have hL : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have := Real.natLog_le_logb n 2
    push_cast at this
    rw [Real.logb, le_div_iff₀ hl2pos] at this
    exact this
  have hLL : (Nat.log 2 (Nat.log 2 n) : ℝ) * Real.log 2 ≤ Real.log (Nat.log 2 n : ℝ) := by
    have := Real.natLog_le_logb (Nat.log 2 n) 2
    push_cast at this
    rw [Real.logb, le_div_iff₀ hl2pos] at this
    exact this
  have hlogL : Real.log (Nat.log 2 n : ℝ) ≤ Real.log (Real.log n) - Real.log (Real.log 2) := by
    rw [← Real.log_div hlogn_pos.ne' hl2pos.ne']
    exact Real.log_le_log (by linarith) (by rw [le_div_iff₀ hl2pos]; exact hL)
  have hll2 : -Real.log (Real.log 2) ≤ 1 := by
    rw [← Real.log_inv]
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hl2pos)
    have h2 : (Real.log 2)⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ hl2pos]
      linarith
    linarith
  have hLL0 : (0 : ℝ) ≤ (Nat.log 2 (Nat.log 2 n) : ℝ) := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
  have hm1 := mul_le_mul_of_nonneg_left hl2.le hLL0
  have hm2 := mul_le_mul_of_nonneg_left hl2.le hL0
  have hLL' : (Nat.log 2 (Nat.log 2 n) : ℝ) ≤ 3 * Real.log (Real.log n) := by linarith
  have hL' : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by linarith
  have hprod : (Nat.log 2 n : ℝ) * (Nat.log 2 (Nat.log 2 n) : ℝ) ≤
      (2 * Real.log n) * (3 * Real.log (Real.log n)) :=
    mul_le_mul hL' hLL' hLL0 (by linarith)
  have hbR : (OeisA34693.a n : ℝ) ≤ (C : ℝ) * (Nat.log 2 n : ℝ) * (Nat.log 2 (Nat.log 2 n) : ℝ) := by
    exact_mod_cast hb
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_pos hlogn_pos (by linarith)).le]
  calc (OeisA34693.a n : ℝ) ≤ (C : ℝ) * (Nat.log 2 n : ℝ) * (Nat.log 2 (Nat.log 2 n) : ℝ) := hbR
    _ = (C : ℝ) * ((Nat.log 2 n : ℝ) * (Nat.log 2 (Nat.log 2 n) : ℝ)) := by ring
    _ ≤ (C : ℝ) * ((2 * Real.log n) * (3 * Real.log (Real.log n))) :=
        mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
    _ = 6 * (C : ℝ) * (Real.log n * Real.log (Real.log n)) := by ring
