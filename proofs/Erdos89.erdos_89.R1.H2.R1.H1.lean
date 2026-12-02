import OMAReductions.R_Erdos89_erdos_89_R1_H2_R1

open Filter EuclideanGeometry

open OMA.R_Erdos89_erdos_89_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos89_erdos_89_R1_H2_R1.H1 := by
  rintro d ⟨C, N, h⟩
  let K : ℝ := (C : ℝ) * (2 / Real.log 2)
  have hl : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hK : 0 ≤ K := mul_nonneg (by positivity) (by positivity)
  refine Asymptotics.IsBigO.of_bound (Real.sqrt K) ?_
  filter_upwards [eventually_ge_atTop (max N 2)] with n hn
  have hn₂ : 2 ≤ n := (le_max_right N 2).trans hn
  have hn₀ : 0 < n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
  have hln : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hnR
  have hld : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hn₀)
  have hdlog : (Nat.log 2 n : ℝ) + 1 ≤ 2 / Real.log 2 * Real.log (n : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    linarith
  have hc : (n : ℝ) ^ 2 ≤ (C : ℝ) * ((Nat.log 2 n : ℝ) + 1) * (d n : ℝ)^2 := by
    exact_mod_cast h n ((le_max_left N 2).trans hn)
  have hc' : (n : ℝ) ^ 2 ≤ K * Real.log (n : ℝ) * (d n : ℝ)^2 := calc
    _ ≤ _ := hc
    _ ≤ (C : ℝ) * (2 / Real.log 2 * Real.log (n : ℝ)) * (d n : ℝ)^2 := by gcongr
    _ = _ := by dsimp [K]; ring
  have hL : 0 < Real.log (n : ℝ) := hl.trans_le hln
  have hs : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.2 hL
  have hp : (n : ℝ) ≤ (Real.sqrt K * (d n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    calc
      _ ≤ K * Real.log (n : ℝ) * (d n : ℝ)^2 := hc'
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hK, Real.sq_sqrt hL.le]; ring
  change ‖(n : ℝ) / Real.sqrt (Real.log (n : ℝ))‖ ≤ Real.sqrt K * ‖(d n : ℝ)‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  exact (div_le_iff₀ hs).2 hp

