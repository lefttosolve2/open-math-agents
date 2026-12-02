import OMAStatements.S_mo_275775
import Mathlib

open OMA.S_mo_275775

theorem OMA.pow275775 (m : ℕ) :
    power m = 4 * Real.exp (-(Real.log 4 * (6 / ((m : ℝ) * ((m : ℝ) + 1))))) := by
  unfold power charge
  rw [Real.rpow_def_of_pos (by norm_num), mul_sub, mul_one, Real.exp_sub,
    Real.exp_log (by norm_num), Real.exp_neg, div_eq_mul_inv]

theorem OMA.log275775 : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

theorem OMA.two275775 : berahaNext 2 = 1 ∧ power 2 = 1 := by
  constructor
  · unfold berahaNext
    rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num, Real.cos_pi_div_three]
    norm_num
  · rw [OMA.pow275775,
      show (6 : ℝ) / (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + 1)) = 1 by norm_num, mul_one,
      Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num

theorem OMA.three275775 : berahaNext 3 = 2 ∧ power 3 = 2 := by
  constructor
  · unfold berahaNext
    rw [show ((3 : ℕ) : ℝ) + 1 = 4 by norm_num, Real.cos_pi_div_four, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [OMA.pow275775,
      show (6 : ℝ) / (((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) + 1)) = 1 / 2 by norm_num,
      OMA.log275775, show 2 * Real.log 2 * (1 / 2) = Real.log 2 by ring,
      Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num

theorem OMA.five275775 : berahaNext 5 < power 5 := by
  have hb : berahaNext 5 = 3 := by
    unfold berahaNext
    rw [show ((5 : ℕ) : ℝ) + 1 = 6 by norm_num, Real.sq_cos_pi_div_six]
    norm_num
  rw [hb, OMA.pow275775,
    show (6 : ℝ) / (((5 : ℕ) : ℝ) * (((5 : ℕ) : ℝ) + 1)) = 1 / 5 by norm_num]
  have hy0 : 0 ≤ 4 * Real.exp (-(Real.log 4 * (1 / 5))) := by positivity
  have hy5 : (4 * Real.exp (-(Real.log 4 * (1 / 5)))) ^ 5 = 256 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have e : ((5 : ℕ) : ℝ) * -(Real.log 4 * (1 / 5)) = -Real.log 4 := by
      push_cast
      ring
    rw [e, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  apply lt_of_pow_lt_pow_left₀ 5 hy0
  rw [hy5]
  norm_num

theorem OMA.four275775 : berahaNext 4 < power 4 := by
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have hx0 : 0 < Real.pi / 5 := by positivity
  have hx1 : Real.pi / 5 ≤ 1 := by linarith
  have hcb := Real.cos_bound (x := Real.pi / 5) (by rw [abs_of_pos hx0]; exact hx1)
  rw [abs_of_pos hx0] at hcb
  have hcu : Real.cos (Real.pi / 5) ≤ 0.8111 := by
    have h1 := (abs_le.1 hcb).2
    have hlo : (0.628 : ℝ) ≤ Real.pi / 5 := by linarith
    have hhi : Real.pi / 5 ≤ 0.63 := by linarith
    have h2 : (0.628 : ℝ) ^ 2 ≤ (Real.pi / 5) ^ 2 := pow_le_pow_left₀ (by norm_num) hlo 2
    have h4 : (Real.pi / 5) ^ 4 ≤ (0.63 : ℝ) ^ 4 := pow_le_pow_left₀ hx0.le hhi 4
    norm_num at h2 h4
    linarith
  have hc0 : 0 ≤ Real.cos (Real.pi / 5) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> linarith
  have hb : berahaNext 4 ≤ 2.6316 := by
    unfold berahaNext
    rw [show ((4 : ℕ) : ℝ) + 1 = 5 by norm_num]
    have h2 : Real.cos (Real.pi / 5) ^ 2 ≤ (0.8111 : ℝ) ^ 2 := pow_le_pow_left₀ hc0 hcu 2
    have h3 : (0.8111 : ℝ) ^ 2 ≤ 0.6579 := by norm_num
    linarith
  have hb0 : 0 ≤ berahaNext 4 := by
    unfold berahaNext
    positivity
  rw [OMA.pow275775,
    show (6 : ℝ) / (((4 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) + 1)) = 3 / 10 by norm_num]
  have hy0 : 0 ≤ 4 * Real.exp (-(Real.log 4 * (3 / 10))) := by positivity
  have hy10 : (4 * Real.exp (-(Real.log 4 * (3 / 10)))) ^ 10 = 16384 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have e : ((10 : ℕ) : ℝ) * -(Real.log 4 * (3 / 10)) = -(((3 : ℕ) : ℝ) * Real.log 4) := by
      push_cast
      ring
    rw [e, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    norm_num
  apply lt_of_pow_lt_pow_left₀ 10 hy0
  rw [hy10]
  calc berahaNext 4 ^ 10 ≤ (2.6316 : ℝ) ^ 10 := pow_le_pow_left₀ hb0 hb 10
    _ < 16384 := by norm_num

theorem OMA.poly275775 (z : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1 / 49) :
    (1 - (9.8596 * z) / 2 + (9.8596 * z) ^ 2 * (5 / 96)) ^ 2
      < 1 - (9.7041 * z) + (9.7041 * z) ^ 2 / 2 - (9.7041 * z) ^ 3 * (2 / 9) := by
  have h1 : 0 < z * z := mul_pos hz0 hz0
  have h2 : 0 ≤ z * z * (1 / 49 - z) := mul_nonneg h1.le (sub_nonneg.2 hz1)
  have h3 : 0 ≤ z * z * z * (1 / 49 - z) :=
    mul_nonneg (mul_nonneg h1.le hz0.le) (sub_nonneg.2 hz1)
  nlinarith [h1, h2, h3]

theorem OMA.expb275775 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - t + t ^ 2 / 2 - t ^ 3 * (2 / 9) ≤ Real.exp (-t) := by
  have h := Real.exp_bound (x := -t) (by rw [abs_neg, abs_of_nonneg ht0]; exact ht1)
    (n := 3) (by norm_num)
  have h1 := (abs_le.1 h).1
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonneg ht0] at h1
  linarith

theorem OMA.monoV275775 (t d : ℝ) (ht0 : 0 ≤ t) (htd : t ≤ d) (hd : d ≤ 1) :
    1 - d + d ^ 2 / 2 - d ^ 3 * (2 / 9) ≤ 1 - t + t ^ 2 / 2 - t ^ 3 * (2 / 9) := by
  have hfac : (0 : ℝ) ≤ 1 - (t + d) / 2 + (2 / 9) * (t ^ 2 + t * d + d ^ 2) := by
    nlinarith [sq_nonneg t, sq_nonneg d, mul_nonneg ht0 (ht0.trans htd)]
  nlinarith [mul_nonneg (sub_nonneg.2 htd) hfac]

theorem OMA.monoU275775 (a b : ℝ) (hb : b ≤ a) (ha : a ≤ 1) (hb1 : b ≤ 1) :
    1 - a / 2 + a ^ 2 * (5 / 96) ≤ 1 - b / 2 + b ^ 2 * (5 / 96) := by
  have hfac : (0 : ℝ) ≤ 1 / 2 - (a + b) * (5 / 96) := by linarith
  nlinarith [mul_nonneg (sub_nonneg.2 hb) hfac]

theorem OMA.cosb275775 (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + (x ^ 2) ^ 2 * (5 / 96) := by
  have hcb := Real.cos_bound (x := x) (by rw [abs_of_pos hx0]; exact hx1)
  rw [abs_of_pos hx0] at hcb
  have h1 := (abs_le.1 hcb).2
  have hx4 : x ^ 4 = (x ^ 2) ^ 2 := by ring
  rw [hx4] at h1
  linarith

theorem OMA.zt275775 (M : ℝ) (hM : 6 ≤ M) :
    Real.log 4 * (6 / (M * (M + 1))) ≤ 9.7041 * (1 / (M + 1) ^ 2) := by
  have hl2 := Real.log_two_lt_d9
  have hl4 := OMA.log275775
  have hM0 : 0 < M := by linarith
  have hM1 : 0 < M + 1 := by linarith
  have hMne : M ≠ 0 := hM0.ne'
  have hM1ne : M + 1 ≠ 0 := hM1.ne'
  have h6 : 6 / (M * (M + 1)) ≤ 7 * (1 / (M + 1) ^ 2) := by
    have e : 7 * (1 / (M + 1) ^ 2) - 6 / (M * (M + 1)) = (M - 6) / (M * (M + 1) ^ 2) := by
      field_simp
      ring
    have h0 : 0 ≤ (M - 6) / (M * (M + 1) ^ 2) := div_nonneg (by linarith) (by positivity)
    linarith
  have hl : Real.log 4 ≤ 1.3863 := by
    rw [hl4]
    linarith
  calc Real.log 4 * (6 / (M * (M + 1))) ≤ 1.3863 * (7 * (1 / (M + 1) ^ 2)) :=
        mul_le_mul hl h6 (by positivity) (by norm_num)
    _ = 9.7041 * (1 / (M + 1) ^ 2) := by ring

theorem OMA.gen275775 (m : ℕ) (hm : 6 ≤ m) : berahaNext m < power m := by
  rw [OMA.pow275775]
  unfold berahaNext
  have hM : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  generalize (m : ℝ) = M at hM ⊢
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have hl0 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hM0 : 0 < M := by linarith
  have hM1 : 0 < M + 1 := by linarith
  have hM1ne : M + 1 ≠ 0 := hM1.ne'
  have ht1 := OMA.zt275775 M hM
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = 1 / (M + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hz] at ht1
  have hz0 : 0 < z := by
    rw [hz]
    exact one_div_pos.2 (pow_pos hM1 2)
  have hz1 : z ≤ 1 / 49 := by
    rw [hz]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have ht0 : 0 ≤ Real.log 4 * (6 / (M * (M + 1))) := by positivity
  have hxsq : (Real.pi / (M + 1)) ^ 2 = Real.pi ^ 2 * z := by
    rw [hz]
    field_simp
  generalize Real.log 4 * (6 / (M * (M + 1))) = t at ht0 ht1 ⊢
  have hx0 : 0 < Real.pi / (M + 1) := div_pos Real.pi_pos hM1
  have hx1 : Real.pi / (M + 1) ≤ 1 := by
    rw [div_le_one hM1]
    linarith
  generalize Real.pi / (M + 1) = x at hx0 hx1 hxsq ⊢
  have hcu := OMA.cosb275775 x hx0 hx1
  have hc0 : 0 ≤ Real.cos x := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> linarith
  have hp2 : (9.8596 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
  have ha1 : 9.8596 * z ≤ x ^ 2 := by
    rw [hxsq]
    exact mul_le_mul_of_nonneg_right hp2 hz0.le
  have ha2 : x ^ 2 ≤ 1 := by nlinarith
  have hU := OMA.monoU275775 (x ^ 2) (9.8596 * z) ha1 ha2 (by linarith)
  have hdz : 9.7041 * z ≤ 1 := by linarith
  have hel := OMA.expb275775 t ht0 (by linarith)
  have hV := OMA.monoV275775 t (9.7041 * z) ht0 ht1 hdz
  have hpoly := OMA.poly275775 z hz0 hz1
  have hcos2 : Real.cos x ^ 2
      ≤ (1 - (9.8596 * z) / 2 + (9.8596 * z) ^ 2 * (5 / 96)) ^ 2 :=
    pow_le_pow_left₀ hc0 (hcu.trans hU) 2
  linarith

theorem OMA.partA275775 (m : ℕ) (hm : 2 ≤ m) :
    berahaNext m ≤ power m ∧ (berahaNext m = power m ↔ m = 2 ∨ m = 3) := by
  rcases Nat.lt_or_ge m 6 with h | h
  · interval_cases m
    · exact ⟨le_of_eq (by rw [OMA.two275775.1, OMA.two275775.2]),
        fun _ => Or.inl rfl, fun _ => by rw [OMA.two275775.1, OMA.two275775.2]⟩
    · exact ⟨le_of_eq (by rw [OMA.three275775.1, OMA.three275775.2]),
        fun _ => Or.inr rfl, fun _ => by rw [OMA.three275775.1, OMA.three275775.2]⟩
    · have h4 := OMA.four275775
      exact ⟨h4.le, fun h' => absurd h' h4.ne, fun h' => by omega⟩
    · have h5 := OMA.five275775
      exact ⟨h5.le, fun h' => absurd h' h5.ne, fun h' => by omega⟩
  · have hg := OMA.gen275775 m h
    exact ⟨hg.le, fun h' => absurd h' hg.ne, fun h' => by omega⟩

theorem OMA.partB275775 :
    Filter.Tendsto (fun m : ℕ => (m : ℝ) * ((m : ℝ) + 1) * (power m - berahaNext m))
      Filter.atTop (nhds (4 * (Real.pi ^ 2 - 6 * Real.log 4))) := by
  have hL0 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hE : Filter.Tendsto (fun s : ℝ => s⁻¹ * (Real.exp s - 1)) (nhdsWithin 0 {0}ᶜ)
      (nhds 1) := by
    have h := (Real.hasDerivAt_exp 0).tendsto_slope_zero
    simpa using h
  have hS : Filter.Tendsto (fun x : ℝ => x⁻¹ * Real.sin x) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simpa using h
  have hM1 : Filter.Tendsto (fun m : ℕ => (m : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hMM : Filter.Tendsto (fun m : ℕ => (m : ℝ) * ((m : ℝ) + 1)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hM1
  have hs : Filter.Tendsto (fun m : ℕ => -(Real.log 4 * (6 / ((m : ℝ) * ((m : ℝ) + 1)))))
      Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h1 := ((hMM.const_div_atTop 6).const_mul (Real.log 4)).neg
      simpa using h1
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hpos : 0 < Real.log 4 * (6 / ((m : ℝ) * ((m : ℝ) + 1))) :=
        mul_pos hL0 (div_pos (by norm_num) (mul_pos (by linarith) (by linarith)))
      intro h
      rw [Set.mem_singleton_iff] at h
      linarith
  have hx : Filter.Tendsto (fun m : ℕ => Real.pi / ((m : ℝ) + 1))
      Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hM1.const_div_atTop Real.pi, Filter.Eventually.of_forall fun m => ?_⟩
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    intro h
    rw [Set.mem_singleton_iff] at h
    exact (div_pos Real.pi_pos hpos).ne' h
  have hr : Filter.Tendsto (fun m : ℕ => (m : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 1) :=
    tendsto_natCast_div_add_atTop (1 : ℝ)
  have hG := (((hE.comp hs).const_mul (-(6 * Real.log 4))).add
    ((hr.mul_const (Real.pi ^ 2)).mul ((hS.comp hx).pow 2))).const_mul 4
  have hlim : 4 * (-(6 * Real.log 4) * 1 + 1 * Real.pi ^ 2 * 1 ^ 2)
      = 4 * (Real.pi ^ 2 - 6 * Real.log 4) := by ring
  rw [hlim] at hG
  refine hG.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [OMA.pow275775]
  unfold berahaNext
  simp only [Function.comp_apply]
  rw [Real.cos_sq']
  generalize (m : ℝ) = M at hm' ⊢
  have hM0 : M ≠ 0 := by
    intro h
    rw [h] at hm'
    norm_num at hm'
  have hM1' : M + 1 ≠ 0 := by
    intro h
    linarith
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hL : Real.log 4 ≠ 0 := hL0.ne'
  generalize Real.exp (-(Real.log 4 * (6 / (M * (M + 1))))) = e
  generalize Real.sin (Real.pi / (M + 1)) = σ
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_275775.main :=
  ⟨OMA.partA275775, OMA.partB275775⟩
