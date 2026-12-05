import OMAStatements.S_mo_111586
import Mathlib

open MeasureTheory Set OMA.S_mo_111586


lemma g_int (a : ℝ) : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2)) (Ioi a) := by
  have := (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Ioi a)
  simpa using this

lemma half_gauss : ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2) = Real.sqrt Real.pi / 2 := by
  have := integral_gaussian_Ioi 1
  simpa using this

lemma tail (x : ℝ) (hx : 0 < x) :
    ∫ t in Ioi x, Real.exp (-t ^ 2) ≤ Real.exp (-x ^ 2) / (2 * x) := by
  have hb : ∫ t in Ioi x, Real.exp (-(2 * x) * t + x ^ 2) = Real.exp (-x ^ 2) / (2 * x) := by
    have h1 : (fun t => Real.exp (-(2 * x) * t + x ^ 2)) =
        fun t => Real.exp (x ^ 2) * Real.exp (-(2 * x) * t) := by
      funext t; rw [← Real.exp_add]; ring_nf
    rw [h1, integral_const_mul, integral_exp_mul_Ioi (by linarith)]
    rw [show -(2 * x) * x = -x ^ 2 + -x ^ 2 by ring, Real.exp_add]
    field_simp
    rw [← Real.exp_add]; simp
  rw [← hb]
  apply setIntegral_mono_on (g_int x)
  · have h1 : (fun t => Real.exp (-(2 * x) * t + x ^ 2)) =
        fun t => Real.exp (x ^ 2) * Real.exp (-(2 * x) * t) := by
      funext t; rw [← Real.exp_add]; ring_nf
    rw [h1]
    exact (integrableOn_exp_mul_Ioi (a := -(2 * x)) (by linarith) x).const_mul _
  · exact measurableSet_Ioi
  · intro t _
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (t - x)]

lemma erf_eq (x : ℝ) (hx : 0 ≤ x) :
    erf x = 1 - 2 / Real.sqrt Real.pi * ∫ t in Ioi x, Real.exp (-t ^ 2) := by
  have h := intervalIntegral.integral_Ioi_sub_Ioi (g_int 0) hx
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  unfold erf
  rw [← h, half_gauss]
  field_simp

lemma tail_nonneg (x : ℝ) : 0 ≤ ∫ t in Ioi x, Real.exp (-t ^ 2) :=
  setIntegral_nonneg measurableSet_Ioi (fun t _ => (Real.exp_pos _).le)

lemma poly_bound (t : ℝ) (ht : |t| ≤ 1) :
    |Real.exp (-t ^ 2) - (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120)| ≤
      t ^ 12 * (7 / 4320) := by
  have h1 : |(-t ^ 2)| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg (sq_nonneg t)]; nlinarith [abs_nonneg t, sq_abs t]
  have := Real.exp_bound h1 (n := 6) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at this
  have k1 : (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120) =
      (1 + -t ^ 2 + (t ^ 2) ^ 2 / 2 + (-t ^ 2) ^ 3 / 6 + (-t ^ 2) ^ 4 / 24 + (-t ^ 2) ^ 5 / 120) := by ring
  have k2 : t ^ 12 * (7 / 4320) = (t ^ 2) ^ 6 * (7 / (720 * 6)) := by ring
  rw [k1, k2]; exact this

lemma J_bounds : 7466 / 10000 ≤ ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2) ∧
    ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2) ≤ 7469 / 10000 := by
  have hc : Continuous fun t : ℝ => Real.exp (-t ^ 2) := by fun_prop
  have hP : ∫ t in (0 : ℝ)..1,
      (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120 - t ^ 12 * (7 / 4320)) =
      1 - 1 / 3 + 1 / 10 - 1 / 42 + 1 / 216 - 1 / 1320 - 7 / (4320 * 13) := by
    rw [intervalIntegral.integral_deriv_eq_sub' (fun t : ℝ => t - t ^ 3 / 3 + t ^ 5 / 10 - t ^ 7 / 42 +
      t ^ 9 / 216 - t ^ 11 / 1320 - t ^ 13 * (7 / (4320 * 13)))]
    · norm_num
    · funext x
      have h := ((((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 3)).add
        ((hasDerivAt_pow 5 x).div_const 10)).sub ((hasDerivAt_pow 7 x).div_const 42)).add
        ((hasDerivAt_pow 9 x).div_const 216)).sub ((hasDerivAt_pow 11 x).div_const 1320)).sub
        ((hasDerivAt_pow 13 x).mul_const (7 / (4320 * 13)))
      refine h.deriv.trans ?_; push_cast; ring
    · intro x _; fun_prop
    · exact Continuous.continuousOn (by fun_prop)
  have hQ : ∫ t in (0 : ℝ)..1,
      (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120 + t ^ 12 * (7 / 4320)) =
      1 - 1 / 3 + 1 / 10 - 1 / 42 + 1 / 216 - 1 / 1320 + 7 / (4320 * 13) := by
    rw [intervalIntegral.integral_deriv_eq_sub' (fun t : ℝ => t - t ^ 3 / 3 + t ^ 5 / 10 - t ^ 7 / 42 +
      t ^ 9 / 216 - t ^ 11 / 1320 + t ^ 13 * (7 / (4320 * 13)))]
    · norm_num
    · funext x
      have h := ((((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 3)).add
        ((hasDerivAt_pow 5 x).div_const 10)).sub ((hasDerivAt_pow 7 x).div_const 42)).add
        ((hasDerivAt_pow 9 x).div_const 216)).sub ((hasDerivAt_pow 11 x).div_const 1320)).add
        ((hasDerivAt_pow 13 x).mul_const (7 / (4320 * 13)))
      refine h.deriv.trans ?_; push_cast; ring
    · intro x _; fun_prop
    · exact Continuous.continuousOn (by fun_prop)
  constructor
  · have := intervalIntegral.integral_mono_on (a := 0) (b := 1) (μ := volume) zero_le_one
      (f := fun t => 1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120 - t ^ 12 * (7 / 4320))
      (g := fun t => Real.exp (-t ^ 2)) (by apply Continuous.intervalIntegrable; fun_prop)
      (hc.intervalIntegrable _ _) (fun t ht => by
        have hb := poly_bound t (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
        rw [abs_le] at hb; linarith [hb.1])
    rw [hP] at this; linarith
  · have := intervalIntegral.integral_mono_on (a := 0) (b := 1) (μ := volume) zero_le_one
      (g := fun t => 1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120 + t ^ 12 * (7 / 4320))
      (f := fun t => Real.exp (-t ^ 2)) (hc.intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable; fun_prop) (fun t ht => by
        have hb := poly_bound t (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
        rw [abs_le] at hb; linarith [hb.2])
    rw [hQ] at this; linarith

lemma sqrtpi : 17724 / 10000 < Real.sqrt Real.pi ∧ Real.sqrt Real.pi < 17725 / 10000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; nlinarith [Real.pi_gt_d6]
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith [Real.pi_lt_d6]

lemma eps_bound (m : ℝ) (hm : 1 ≤ m) :
    0 ≤ 1 - erf m ∧ 1 - erf m ≤ Real.exp (-m ^ 2) / Real.sqrt Real.pi := by
  have hp := sqrtpi
  have hsp : 0 < Real.sqrt Real.pi := by linarith [hp.1]
  rw [erf_eq m (by linarith)]
  have ht := tail m (by linarith)
  have h0 := tail_nonneg m
  have he := Real.exp_pos (-m ^ 2)
  constructor
  · have : 0 ≤ 2 / Real.sqrt Real.pi * ∫ t in Ioi m, Real.exp (-t ^ 2) := by positivity
    linarith
  · have h2 : ∫ t in Ioi m, Real.exp (-t ^ 2) ≤ Real.exp (-m ^ 2) / 2 := by
      refine ht.trans ?_
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    have : 2 / Real.sqrt Real.pi * ∫ t in Ioi m, Real.exp (-t ^ 2) ≤
        2 / Real.sqrt Real.pi * (Real.exp (-m ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have e : 2 / Real.sqrt Real.pi * (Real.exp (-m ^ 2) / 2) = Real.exp (-m ^ 2) / Real.sqrt Real.pi := by
      field_simp
    linarith

lemma erf1 : 8424 / 10000 ≤ erf 1 ∧ erf 1 ≤ 8429 / 10000 := by
  have hp := sqrtpi
  have hJ := J_bounds
  unfold erf
  have hsp : 0 < Real.sqrt Real.pi := by linarith [hp.1]
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ hsp]; nlinarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ hsp]; nlinarith

lemma em4 : Real.exp (-4) ≤ 184 / 10000 := by
  have h := Real.exp_neg_one_lt_d9
  have e : Real.exp (-4) = Real.exp (-1) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  have h0 := (Real.exp_pos (-1)).le
  nlinarith [pow_le_pow_left₀ h0 h.le 4]

theorem final : Multipliable (fun n : ℕ => erf (n + 1)) ∧
    83 / 100 < ∏' n : ℕ, erf (n + 1) ∧ ∏' n : ℕ, erf (n + 1) < 85 / 100 := by
  have hp := sqrtpi
  have hsp : 0 < Real.sqrt Real.pi := by linarith [hp.1]
  set f : ℕ → ℝ := fun n => erf (n + 1) with hf
  have hm : ∀ n : ℕ, (1 : ℝ) ≤ (n : ℝ) + 1 := fun n => by
    have := n.cast_nonneg (α := ℝ); linarith
  -- each epsilon is at most exp(-(n+1)) / sqrt pi, at most 0.21
  have hexp : ∀ n : ℕ, Real.exp (-((n : ℝ) + 1) ^ 2) ≤ Real.exp (-1) ^ (n + 1) := by
    intro n
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith [hm n]
  have hpos : ∀ n, 0 < f n := by
    intro n
    have hb := eps_bound _ (hm n)
    have h1 := hexp n
    have h2 : Real.exp (-1) ^ (n + 1) ≤ Real.exp (-1) := by
      apply pow_le_of_le_one (Real.exp_pos _).le
      · exact Real.exp_le_one_iff.mpr (by norm_num)
      · omega
    have h3 := Real.exp_neg_one_lt_d9
    have h4 : Real.exp (-((n : ℝ) + 1) ^ 2) / Real.sqrt Real.pi ≤ 1 / 2 := by
      rw [div_le_iff₀ hsp]; nlinarith
    simp only [hf]; linarith [hb.2]
  have hle1 : ∀ n, f n ≤ 1 := fun n => by
    have := (eps_bound _ (hm n)).1; simp only [hf]; linarith
  have hloglo : ∀ n, -(2 * (1 - f n)) ≤ Real.log (f n) := by
    intro n
    have h := Real.one_sub_inv_le_log_of_pos (hpos n)
    have hb := eps_bound _ (hm n)
    have h1 := hexp n
    have h2 : Real.exp (-1) ^ (n + 1) ≤ Real.exp (-1) := by
      apply pow_le_of_le_one (Real.exp_pos _).le
      · exact Real.exp_le_one_iff.mpr (by norm_num)
      · omega
    have h3 := Real.exp_neg_one_lt_d9
    have h4 : Real.exp (-((n : ℝ) + 1) ^ 2) / Real.sqrt Real.pi ≤ 1 / 2 := by
      rw [div_le_iff₀ hsp]; nlinarith
    have hfn : 1 / 2 ≤ f n := by simp only [hf]; linarith [hb.2]
    have : -(2 * (1 - f n)) ≤ 1 - (f n)⁻¹ := by
      rw [show 1 - (f n)⁻¹ = -((1 - f n) / f n) by field_simp; ring]
      rw [neg_le_neg_iff, div_le_iff₀ (hpos n)]
      nlinarith [hle1 n]
    linarith
  have hlogle : ∀ n, Real.log (f n) ≤ 0 := fun n => Real.log_nonpos (hpos n).le (hle1 n)
  have hepsle : ∀ n, 1 - f n ≤ Real.exp (-1) ^ (n + 1) := by
    intro n
    have hb := eps_bound _ (hm n)
    have h1 := hexp n
    have : Real.exp (-((n : ℝ) + 1) ^ 2) / Real.sqrt Real.pi ≤ Real.exp (-((n : ℝ) + 1) ^ 2) := by
      rw [div_le_iff₀ hsp]; nlinarith [Real.exp_pos (-((n : ℝ) + 1) ^ 2)]
    simp only [hf]; linarith [hb.2]
  have hgeo : Summable (fun n : ℕ => 2 * Real.exp (-1) ^ (n + 1)) := by
    apply Summable.mul_left
    apply (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num))).comp_injective
    exact add_left_injective 1
  have hsum : Summable (fun n => Real.log (f n)) := by
    refine Summable.of_norm_bounded hgeo (fun n => ?_)
    rw [Real.norm_eq_abs, abs_of_nonpos (hlogle n)]
    linarith [hloglo n, hepsle n]
  have hprod := Real.rexp_tsum_eq_tprod hpos hsum
  refine ⟨Real.multipliable_of_summable_log hpos hsum, ?_, ?_⟩
  · -- lower bound
    rw [← hprod, hsum.tsum_eq_zero_add]
    have htail : Summable (fun n => Real.log (f (n + 1))) := (summable_nat_add_iff 1).mpr hsum
    have h4 := em4
    have h4p := Real.exp_pos (-4)
    have ha : Real.exp (-4) / Real.sqrt Real.pi ≤ 184 / 10000 / (17724 / 10000) :=
      div_le_div₀ (by norm_num) h4 (by norm_num) hp.1.le
    have hcmp : ∀ n : ℕ, -(11 / 10 * (Real.exp (-4) / Real.sqrt Real.pi) * Real.exp (-4) ^ n) ≤
        Real.log (f (n + 1)) := by
      intro n
      have hb := eps_bound (((n + 1 : ℕ) : ℝ) + 1) (hm (n + 1))
      have hx : Real.exp (-((((n + 1 : ℕ) : ℝ) + 1)) ^ 2) ≤ Real.exp (-4) * Real.exp (-4) ^ n := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith [n.cast_nonneg (α := ℝ)]
      have h5 : Real.exp (-((((n + 1 : ℕ) : ℝ) + 1)) ^ 2) / Real.sqrt Real.pi ≤
          Real.exp (-4) / Real.sqrt Real.pi * Real.exp (-4) ^ n := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hx hsp.le
      have hfe : f (n + 1) = erf (((n + 1 : ℕ) : ℝ) + 1) := rfl
      have heps : 1 - f (n + 1) ≤ Real.exp (-4) / Real.sqrt Real.pi * Real.exp (-4) ^ n := by
        rw [hfe]; linarith [hb.2]
      have hr : Real.exp (-4) ^ n ≤ 1 :=
        pow_le_one₀ h4p.le (Real.exp_le_one_iff.mpr (by norm_num))
      have hr0 : 0 ≤ Real.exp (-4) ^ n := pow_nonneg h4p.le n
      have ha0 : 0 ≤ Real.exp (-4) / Real.sqrt Real.pi := by positivity
      have hsmall : Real.exp (-4) / Real.sqrt Real.pi * Real.exp (-4) ^ n ≤ 1 / 11 := by
        have := mul_le_mul ha hr hr0 (by norm_num)
        linarith
      have hp' := hpos (n + 1)
      have hl' := hle1 (n + 1)
      have hlog := Real.one_sub_inv_le_log_of_pos hp'
      have hk : -(11 / 10 * (1 - f (n + 1))) ≤ 1 - (f (n + 1))⁻¹ := by
        rw [show 1 - (f (n + 1))⁻¹ = -((1 - f (n + 1)) / f (n + 1)) by field_simp; ring]
        rw [neg_le_neg_iff, div_le_iff₀ hp']
        nlinarith
      nlinarith
    have hg2 : Summable (fun n : ℕ => -(11 / 10 * (Real.exp (-4) / Real.sqrt Real.pi) * Real.exp (-4) ^ n)) :=
      ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _).neg
    have hlow := Summable.tsum_le_tsum hcmp hg2 htail
    rw [tsum_neg, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num))] at hlow
    have hc : 11 / 10 * (Real.exp (-4) / Real.sqrt Real.pi) * (1 - Real.exp (-4))⁻¹ ≤ 117 / 10000 := by
      rw [mul_inv_le_iff₀ (by linarith)]
      nlinarith
    have hf0 : f 0 = erf 1 := by simp [hf]
    rw [hf0]
    have hl0 : Real.log (erf 1) + -(117 / 10000) ≤ Real.log (erf 1) +
        ∑' n : ℕ, Real.log (f (n + 1)) := by linarith
    have he := Real.exp_le_exp.mpr hl0
    rw [Real.exp_add, Real.exp_log (by linarith [erf1.1])] at he
    have hq := Real.add_one_le_exp (-(117 / 10000))
    have h1 := erf1.1
    nlinarith [Real.exp_pos (-(117 / 10000))]
  · -- upper bound
    rw [← hprod, hsum.tsum_eq_zero_add]
    have htail : ∑' n : ℕ, Real.log (f (n + 1)) ≤ 0 := tsum_nonpos (fun n => hlogle (n + 1))
    have hf0 : f 0 = erf 1 := by simp [hf]
    rw [hf0]
    have he := Real.exp_le_exp.mpr (show Real.log (erf 1) + ∑' n : ℕ, Real.log (f (n + 1)) ≤
      Real.log (erf 1) by linarith)
    rw [Real.exp_log (by linarith [erf1.1])] at he
    linarith [erf1.2]

theorem OMA.solution : type_of% @OMA.S_mo_111586.main := final
