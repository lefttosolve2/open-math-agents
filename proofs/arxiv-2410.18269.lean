import OMAStatements.S_arxiv_2410_18269

namespace OMA.X_arxiv_2410_18269

open Filter Set Real Asymptotics OMA.S_arxiv_2410_18269

private theorem power_gap {γ u v : ℝ} (hv : 0 < v) (hvu : v < u) :
    ∃ t ∈ Ioo v u, v^(-γ) - u^(-γ) = γ*t^(-(γ+1))*(u-v) := by
  let f : ℝ → ℝ := fun x => x^(-γ)
  have hd {x : ℝ} (hx : 0 < x) : HasDerivAt f ((-γ)*x^(-(γ+1))) x := by
    simpa only [f, show -γ-1 = -(γ+1) by ring] using
      (Real.hasDerivAt_rpow_const (p := -γ) (Or.inl hx.ne'))
  obtain ⟨t, ht, hs⟩ := exists_hasDerivAt_eq_slope f (fun x => (-γ)*x^(-(γ+1))) hvu
    (fun x hx => (hd (hv.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hd (hv.trans hx.1))
  refine ⟨t, ht, ?_⟩
  have he := (eq_div_iff (sub_ne_zero.mpr hvu.ne')).mp hs
  dsimp [f] at he
  linear_combination he

private theorem fix_ratio (γ u v : ℝ) :
    cFix γ u / cFix γ v = exp (u^(-γ) - v^(-γ)) := by
  rw [cFix, cFix, ← exp_sub]

private theorem run_ratio (n : ℕ) (α u v : ℝ) :
    cRun n α u / cRun n α v = exp (-((n : ℝ)^α)*(u-v)) := by
  rw [cRun, cRun, ← exp_sub]
  congr 1
  ring

private theorem eventual_bound {γ α : ℝ} (hγ : 0 < γ) (hγα : α < γ+1) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧
      (n : ℝ)^α ≤ γ * (2*log (n : ℝ)/(n : ℝ))^(-(γ+1)) := by
  let r := γ+1
  have hr : 0 < r := by dsimp [r]; linarith
  have hC : 0 < γ / (2:ℝ)^r := by positivity
  have hO := (isLittleO_log_rpow_rpow_atTop (s := r-α) r (sub_pos.mpr hγα)).bound hC
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ), hn.eventually hO] with n hn2 h
  have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0:ℝ) < n := zero_lt_one.trans hn1
  have hl := log_pos hn1
  have hw : 0 < 2*log (n:ℝ) := by positivity
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at h
  refine ⟨hn2, ?_⟩
  change (n:ℝ)^α ≤ γ*(2*log (n:ℝ)/(n:ℝ))^(-r)
  rw [rpow_neg (div_nonneg hw.le hn0.le), div_rpow hw.le hn0.le,
    inv_div, ← mul_div_assoc]
  apply (le_div_iff₀ (rpow_pos_of_pos hw r)).mpr
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hl.le]
  have h2 := (le_div_iff₀ (rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) r)).mp
    (by convert h using 1; ring : log (n:ℝ)^r ≤ γ*(n:ℝ)^(r-α)/(2:ℝ)^r)
  rw [rpow_sub hn0] at h2
  have h3 : log (n:ℝ)^r * (2:ℝ)^r * (n:ℝ)^α ≤ γ*(n:ℝ)^r := by
    apply (le_div_iff₀ (rpow_pos_of_pos hn0 α)).mp
    simpa only [mul_div_assoc] using h2
  simpa only [mul_left_comm, mul_comm, mul_assoc] using h3

theorem result : type_of% @OMA.S_arxiv_2410_18269.main := by
  constructor
  · intro γ α hα hγα
    have hγ : 0 < γ := hα.trans hγα
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventual_bound hγ (by linarith : α < γ+1))
    refine ⟨N, fun n hn u v hv hvu hu => ?_⟩
    rw [fix_ratio, run_ratio]
    refine ⟨(exp_pos _).le, exp_le_exp.mpr ?_, exp_le_one_iff.mpr ?_⟩
    · by_cases heq : v = u
      · simp [heq]
      obtain ⟨t, ht, hgap⟩ := power_gap (γ := γ) hv (lt_of_le_of_ne hvu heq)
      have hb : (n:ℝ)^α ≤ γ*t^(-(γ+1)) := by
        refine (hN n hn).2.trans (mul_le_mul_of_nonneg_left ?_ hγ.le)
        exact rpow_le_rpow_of_nonpos (hv.trans ht.1) (ht.2.le.trans hu) (by linarith)
      have hmul := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hvu)
      nlinarith only [hgap, hmul]
    · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (rpow_nonneg (by positivity) _))
        (sub_nonneg.mpr hvu)
  · intro γ hγ
    let c := γ/(2:ℝ)^(γ+1)
    have hc : 0 < c := by dsimp [c]; positivity
    refine ⟨c, hc, fun n hn u v hv hvu hu => ?_⟩
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hv0 : 0 < v := (div_pos (by norm_num : (0:ℝ) < 2) hn0).trans_le hv
    rw [fix_ratio, run_ratio, ← exp_mul]
    refine ⟨(exp_pos _).le, exp_le_exp.mpr ?_, exp_le_one_iff.mpr ?_⟩
    · by_cases heq : v = u
      · simp [heq]
      obtain ⟨t, ht, hgap⟩ := power_gap (γ := γ) hv0 (lt_of_le_of_ne hvu heq)
      have hb : γ*t^(-(γ+1)) ≤ c*(n:ℝ)^(γ+1) := by
        calc
          _ ≤ γ*(2/(n:ℝ))^(-(γ+1)) := mul_le_mul_of_nonneg_left
            (rpow_le_rpow_of_nonpos (div_pos (by norm_num) hn0) (hv.trans ht.1.le)
              (by linarith)) hγ.le
          _ = _ := by
            rw [rpow_neg (by positivity), div_rpow (by norm_num) hn0.le, inv_div]
            unfold c
            ring
      have hmul := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hvu)
      nlinarith only [hgap, hmul]
    · exact sub_nonpos.mpr (rpow_le_rpow_of_nonpos hv0 hvu (by linarith))

end OMA.X_arxiv_2410_18269

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_18269.main := OMA.X_arxiv_2410_18269.result
