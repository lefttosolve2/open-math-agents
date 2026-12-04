import OMAStatements.S_mo_224713

theorem OMA.solution : type_of% @OMA.S_mo_224713.main := by
  intro a ha s hs
  let r := Real.exp (-a)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  let f (n : ℕ) : ℂ := (Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s)
  have hterm (n : ℕ) : ‖f n‖ ≤ r ^ n := by
    have hh : ‖((n : ℂ) + 1) ^ (-s)‖ ≤ 1 := by
      rw [← Nat.cast_succ, Complex.norm_natCast_cpow_of_pos n.succ_pos, Complex.neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (Nat.succ_pos n)) (by linarith)
    have hexp : Real.exp (-a * n) = r ^ n := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    dsimp [f]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hexp]
    exact mul_le_of_le_one_right (by positivity) hh
  have sg : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr.le hr1
  have sf : Summable f := sg.of_norm_bounded hterm
  have sf0 : f 0 = 1 := by simp [f]
  have st : Summable (fun n : ℕ => r ^ (n + 1)) := by
    simpa only [pow_succ] using sg.mul_right r
  have sn : Summable (fun n : ℕ => ‖f (n + 1)‖) :=
    st.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hterm (n + 1))
  have tailsum : (∑' n : ℕ, r ^ (n + 1)) = r / (1 - r) := by
    simp only [pow_succ, tsum_mul_right, tsum_geometric_of_lt_one hr.le hr1]
    ring
  have hbound : ‖(∑' n : ℕ, f n) - 1‖ ≤ r / (1 - r) := by
    rw [sf.tsum_eq_zero_add, sf0, add_sub_cancel_left]
    exact (norm_tsum_le_tsum_norm sn).trans
      ((sn.tsum_le_tsum (fun n => hterm (n + 1)) st).trans_eq tailsum)
  refine ⟨sf, hbound, fun hA he => ?_⟩
  have h2 : Real.exp (Real.log 2) < Real.exp a := Real.exp_lt_exp.mpr hA
  rw [Real.exp_log (by norm_num)] at h2
  have hr2 : r < 1 / 2 := by
    dsimp [r]
    rw [Real.exp_neg]
    simpa [one_div] using (inv_lt_inv₀ (Real.exp_pos a) (by norm_num : 0 < (2 : ℝ))).2 h2
  have hlt : r / (1 - r) < 1 := (div_lt_iff₀ (sub_pos.mpr hr1)).2 (by linarith)
  change (∑' n : ℕ, f n) = 0 at he
  rw [he] at hbound
  norm_num at hbound
  linarith
