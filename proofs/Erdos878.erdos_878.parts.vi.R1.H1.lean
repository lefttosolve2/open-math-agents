import OMAReductions.R_Erdos878_erdos_878_parts_vi_R1

/- H is a sum of nonnegative terms, so monotone. For large x take k = clog₂ x: x ≤ 2^k < 2x and k ≤ 2 log x, which gives log log log k ≤ 2 log log log log x. So H x ≤ H (2^k) ≤ C 2^k log log log k ≤ 4C x log log log log x. -/

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos878_erdos_878_parts_vi_R1.H1 := by
  rintro ⟨C, hC, hev⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  have t0 : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have t1 := Real.tendsto_log_atTop.comp t0
  have t2 := Real.tendsto_log_atTop.comp t1
  have t3 := Real.tendsto_log_atTop.comp t2
  have t4 := Real.tendsto_log_atTop.comp t3
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hmono : ∀ a b : ℕ, a ≤ b → Erdos878.H a ≤ Erdos878.H b := by
    intro a b hab
    unfold Erdos878.H
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hab)
    intro i _ _
    positivity
  apply IsBigO.of_bound (4 * C)
  filter_upwards [t1.eventually_ge_atTop 2, t2.eventually_ge_atTop 1, t3.eventually_ge_atTop 1,
    t4.eventually_ge_atTop 1, eventually_ge_atTop (2 ^ (max K 16))] with x h1 h2 h3 h4 hx
  simp only [Function.comp_apply] at h1 h2 h3 h4
  set k := Nat.clog 2 x with hk
  have hx2 : 1 < x := lt_of_lt_of_le (by
    have : 1 ≤ 2 ^ (max K 16) := Nat.one_le_two_pow; have : 8 ≤ 2 ^ (max K 16) :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (le_max_right K 16))
    omega) hx
  have hxk : x ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) x
  have hkK : max K 16 ≤ k := (Nat.pow_le_pow_iff_right (by norm_num)).mp (hx.trans hxk)
  have hpred : 2 ^ (k - 1) < x := by
    have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hx2
    rwa [Nat.pred_eq_sub_one] at this
  have hk1 : 1 ≤ k := by omega
  have h2k : (2 : ℝ) ^ k ≤ 2 * x := by
    have e : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk1]
    have : 2 ^ k ≤ 2 * x := by rw [e]; omega
    exact_mod_cast this
  -- k ≤ 2 log x
  have hkL : (k : ℝ) ≤ 2 * Real.log x := by
    have hp : ((2 : ℝ) ^ (k - 1)) < x := by exact_mod_cast hpred
    have hlog := Real.log_lt_log (by positivity) hp
    rw [Real.log_pow] at hlog
    have hkp : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1]; simp
    rw [hkp] at hlog
    nlinarith
  have hk3 : (16 : ℝ) ≤ k := by exact_mod_cast (le_max_right K 16).trans hkK
  have hlk16 : 4 * Real.log 2 ≤ Real.log k := by
    have : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    rw [← this]; exact Real.log_le_log (by norm_num) hk3
  have hlk : 1 < Real.log k := by linarith
  have hllk1 : 1 < Real.log (Real.log k) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hL3k : 0 ≤ Real.log (Real.log (Real.log k)) := Real.log_nonneg hllk1.le
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have L1 : Real.log k ≤ Real.log 2 + Real.log (Real.log x) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) hkL
  have L2 : Real.log (Real.log k) ≤ Real.log 2 + Real.log (Real.log (Real.log x)) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hllk : 0 < Real.log (Real.log k) := Real.log_pos hlk
  have L3 : Real.log (Real.log (Real.log k)) ≤
      Real.log 2 + Real.log (Real.log (Real.log (Real.log x))) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log hllk (by linarith)
  have hL3 : Real.log (Real.log (Real.log k)) ≤ 2 * Real.log (Real.log (Real.log (Real.log x))) := by
    linarith
  have hHk := hK k ((le_max_left K 16).trans hkK)
  have hH0 : 0 ≤ Erdos878.H x := by unfold Erdos878.H; positivity
  rw [Real.norm_of_nonneg hH0, Real.norm_of_nonneg (by positivity)]
  calc Erdos878.H x ≤ Erdos878.H (2 ^ k) := hmono _ _ hxk
    _ ≤ C * (2 ^ k : ℝ) * Real.log (Real.log (Real.log (k : ℝ))) := by exact_mod_cast hHk
    _ ≤ C * (2 * x) * (2 * Real.log (Real.log (Real.log (Real.log x)))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h2k hC.le) hL3 hL3k (by positivity)
    _ = 4 * C * ((x : ℝ) * Real.log (Real.log (Real.log (Real.log x)))) := by ring
