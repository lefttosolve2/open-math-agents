import OMAReductions.R_Erdos962_erdos_962_R1_H2_R1

open Filter

theorem OMA.solution : OMA.R_Erdos962_erdos_962_R1_H2_R1.H1 := by
  intro P hP h d hd
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hlo : (1/2 : ℝ) ≤ Real.log 2 := le_trans (by norm_num) Real.log_two_gt_d9.le
  have hhi : Real.log (2 : ℝ) ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (h d hd)
  filter_upwards [eventually_ge_atTop (max (2^J) 2)] with n hn r hr
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hn0 : n ≠ 0 := by omega
  let k := Nat.log 2 n
  have hJk : J ≤ k := (Nat.le_log_iff_pow_le (by decide) hn0).2 ((le_max_left _ _).trans hn)
  have hk1 : 1 ≤ k := (Nat.le_log_iff_pow_le (by decide) hn0).2 (by simpa using hn2)
  have hdn : (k : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hn0)
  let j := k+1
  have hjn : n ≤ 2^j := (Nat.lt_pow_succ_log_self (by decide) n).le
  have hjL : (j : ℝ) / 4 ≤ Real.log (n : ℝ) := by
    have ht := mul_le_mul_of_nonneg_left hlo (show (0 : ℝ) ≤ k by positivity)
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    dsimp [j]
    push_cast
    linarith
  have hL : 0 ≤ Real.log (n : ℝ) := by linarith [show (0 : ℝ) ≤ (j : ℝ)/4 by positivity]
  let t := Nat.log 2 r + 1
  have htr : Real.log (r : ℝ) ≤ t := by
    by_cases hr0 : r = 0
    · simp [hr0, t]
    have hrpos : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr0
    have hlog := Real.log_le_log hrpos
      (show (r : ℝ) ≤ ((2 : ℝ) ^ t) by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide) r).le)
    rw [Real.log_pow] at hlog
    exact hlog.trans (by simpa using mul_le_mul_of_nonneg_left hhi (show 0 ≤ (t : ℝ) by positivity))
  have hx : (4:ℝ)^(d+2) * (t:ℝ)^(2*d) ≤ (j:ℝ)^(d+2) := by
    exact_mod_cast hJ j (by dsimp [j]; omega) r (hP r hjn hr)
  have hy : (t:ℝ)^(2*d) ≤ ((j:ℝ)/4)^(d+2) := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    simpa [mul_comm] using hx
  have hz : (t:ℝ)^(2*d) ≤ Real.log (n : ℝ)^(d+2) := by
    refine hy.trans ?_
    gcongr
  apply htr.trans
  apply le_of_pow_le_pow_left₀ (n := 2*d) (by omega) (Real.rpow_nonneg hL _)
  rw [← Real.rpow_mul_natCast hL]
  have he : ((1 : ℝ)/2 + 1/(d:ℝ)) * (↑(2*d) : ℝ) = (↑(d+2) : ℝ) := by
    push_cast
    field_simp
    <;> ring
  rw [he, Real.rpow_natCast]
  exact hz
