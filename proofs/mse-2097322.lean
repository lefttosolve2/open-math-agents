import OMAStatements.S_mse_2097322
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2097322.main := by
  have hS : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (k : ℝ) = (n : ℝ) * (n + 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      ring
  have hz : Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds 0) := tendsto_const_div_atTop_nhds_zero_nat 1
  have hhi : Filter.Tendsto (fun n : ℕ => 1 / 4 + 1 / 4 * (1 / (n : ℝ))) Filter.atTop (nhds (1 / 4)) := by
    have h := (tendsto_const_nhds (x := (1 / 4 : ℝ))).add (hz.const_mul (1 / 4))
    rw [mul_zero, add_zero] at h
    exact h
  have hlo : Filter.Tendsto (fun n : ℕ => 1 / 4 + 1 / 4 * (1 / (n : ℝ)) - 1 / 16 * (1 / (n : ℝ)) - 1 / 16 * (1 / (n : ℝ)) ^ 2) Filter.atTop (nhds (1 / 4)) := by
    have h := (((tendsto_const_nhds (x := (1 / 4 : ℝ))).add (hz.const_mul (1 / 4))).sub (hz.const_mul (1 / 16))).sub
      ((hz.pow 2).const_mul (1 / 16))
    rw [show (1 / 4 : ℝ) + 1 / 4 * 0 - 1 / 16 * 0 - 1 / 16 * 0 ^ 2 = 1 / 4 by norm_num] at h
    exact h
  have hterm : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t / 2 - t ^ 2 / 8 ≤ Real.sqrt (1 + t) - 1 ∧ Real.sqrt (1 + t) - 1 ≤ t / 2 := by
    intro t h0 h1
    constructor
    · have h : 1 + t / 2 - t ^ 2 / 8 ≤ Real.sqrt (1 + t) :=
        (Real.le_sqrt (by nlinarith) (by linarith)).mpr
          (by nlinarith [pow_nonneg h0 3, mul_nonneg (pow_nonneg h0 3) (by linarith : (0 : ℝ) ≤ 8 - t)])
      linarith
    · have h : Real.sqrt (1 + t) ≤ 1 + t / 2 := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
      linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
    calc 1 / 4 + 1 / 4 * (1 / (n : ℝ)) - 1 / 16 * (1 / (n : ℝ)) - 1 / 16 * (1 / (n : ℝ)) ^ 2
        = ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) / (2 * (n : ℝ) ^ 2) - (k : ℝ) / (8 * (n : ℝ) ^ 3)) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, hS]
          first
          | (field_simp; ring)
          | (field_simp; done)
      _ ≤ ∑ k ∈ Finset.Icc 1 n, (Real.sqrt (1 + (k : ℝ) / (n : ℝ) ^ 2) - 1) := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          have hkn : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hk).2
          have ht0 : 0 ≤ (k : ℝ) / (n : ℝ) ^ 2 := by positivity
          have ht1 : (k : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
            rw [div_le_one (by positivity)]
            nlinarith
          have e1 : ((k : ℝ) / (n : ℝ) ^ 2) / 2 = (k : ℝ) / (2 * (n : ℝ) ^ 2) := by ring
          have hq : (k : ℝ) / n ≤ 1 := (div_le_one hn0).mpr hkn
          have e2 : ((k : ℝ) / (n : ℝ) ^ 2) ^ 2 / 8 = (k : ℝ) / (8 * (n : ℝ) ^ 3) * ((k : ℝ) / n) := by
            first
            | (field_simp; ring)
            | (field_simp; done)
          have e3 : (k : ℝ) / (8 * (n : ℝ) ^ 3) * ((k : ℝ) / n) ≤ (k : ℝ) / (8 * (n : ℝ) ^ 3) :=
            mul_le_of_le_one_right (by positivity) hq
          linarith [(hterm _ ht0 ht1).1]
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
    calc ∑ k ∈ Finset.Icc 1 n, (Real.sqrt (1 + (k : ℝ) / (n : ℝ) ^ 2) - 1)
        ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / (2 * (n : ℝ) ^ 2) := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hkn : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hk).2
          have ht0 : 0 ≤ (k : ℝ) / (n : ℝ) ^ 2 := by positivity
          have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [(by exact_mod_cast hn : (1 : ℝ) ≤ n)]
          have ht1 : (k : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
            rw [div_le_one (by positivity)]
            linarith
          have e1 : ((k : ℝ) / (n : ℝ) ^ 2) / 2 = (k : ℝ) / (2 * (n : ℝ) ^ 2) := by ring
          linarith [(hterm _ ht0 ht1).2]
      _ = 1 / 4 + 1 / 4 * (1 / (n : ℝ)) := by
          rw [← Finset.sum_div, hS]
          first
          | (field_simp; ring)
          | (field_simp; done)
