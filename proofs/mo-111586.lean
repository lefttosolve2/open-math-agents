import OMAStatements.S_mo_111586
import Mathlib

open Real in
theorem OMA.S111_ptw (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |Real.exp (-t ^ 2) - (1 - t^2 + t^4/2 - t^6/6 + t^8/24 - t^10/120)| ≤ t ^ 12 * (7 / 4320) := by
  have h1 : |(-t ^ 2)| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg (by positivity)]; nlinarith
  have := Real.exp_bound h1 (n := 6) (by norm_num)
  have e : |(-t^2)| = t^2 := by rw [abs_neg, abs_of_nonneg (by positivity)]
  rw [e] at this
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
  norm_num at this
  have e2 : (t ^ 2) ^ 6 = t ^ 12 := by ring
  convert this using 2
  · ring_nf
  · rw [e2]

theorem OMA.S111_int :
    |(∫ t in (0:ℝ)..1, Real.exp (-t ^ 2)) - (1 - 1/3 + 1/10 - 1/42 + 1/216 - 1/1320)| ≤ 7 / 4320 / 13 := by
  have hP : (∫ t in (0:ℝ)..1, (1 - t^2 + t^4/2 - t^6/6 + t^8/24 - t^10/120)) =
      1 - 1/3 + 1/10 - 1/42 + 1/216 - 1/1320 := by
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_add, intervalIntegral.integral_sub]
    all_goals try (apply Continuous.intervalIntegrable; fun_prop)
    norm_num [integral_pow, intervalIntegral.integral_div]
  rw [← hP, ← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
  have h13 : (∫ t in (0:ℝ)..1, t ^ 12 * (7 / 4320)) = 7 / 4320 / 13 := by
    rw [intervalIntegral.integral_mul_const]; norm_num [integral_pow]
  rw [← h13]
  apply intervalIntegral.integral_mono_on (by norm_num)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
  intro t ht
  exact OMA.S111_ptw t ht.1 ht.2

open MeasureTheory Set in
theorem OMA.S111_tail (m : ℝ) (hm : 0 < m) :
    0 ≤ 1 - OMA.S_mo_111586.erf m ∧
      1 - OMA.S_mo_111586.erf m ≤ 2 / Real.sqrt Real.pi * (Real.exp (-(m * m)) / m) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hgi : Integrable (fun x : ℝ => Real.exp (-x ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hI : ∫ x in Ioi (0:ℝ), Real.exp (-x ^ 2) = Real.sqrt Real.pi / 2 := by
    simpa using integral_gaussian_Ioi 1
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi (μ := volume) hgi.integrableOn hm.le
  rw [hI] at hsplit
  have hJ0 : 0 ≤ ∫ x in Ioi m, Real.exp (-x ^ 2) :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => (Real.exp_pos _).le
  have hJ1 : ∫ x in Ioi m, Real.exp (-x ^ 2) ≤ Real.exp (-(m * m)) / m := by
    have he := integral_exp_mul_Ioi (a := -m) (by linarith) m
    have e2 : -Real.exp (-m * m) / -m = Real.exp (-(m * m)) / m := by
      rw [neg_div_neg_eq, neg_mul]
    rw [e2] at he
    rw [← he]
    refine setIntegral_mono_on hgi.integrableOn ?_ measurableSet_Ioi ?_
    · exact integrableOn_exp_mul_Ioi (by linarith) m
    · intro x hx
      apply Real.exp_le_exp.mpr
      have : m ≤ x := le_of_lt hx
      nlinarith
  have herf : OMA.S_mo_111586.erf m =
      1 - 2 / Real.sqrt Real.pi * ∫ x in Ioi m, Real.exp (-x ^ 2) := by
    unfold OMA.S_mo_111586.erf
    rw [← hsplit]
    field_simp
  rw [herf]
  constructor
  · have : 0 ≤ 2 / Real.sqrt Real.pi * ∫ x in Ioi m, Real.exp (-x ^ 2) := by positivity
    linarith
  · have : 0 ≤ 2 / Real.sqrt Real.pi := by positivity
    nlinarith

theorem OMA.S111_weier (e : ℕ → ℝ) (h0 : ∀ i, 0 ≤ e i) (h1 : ∀ i, e i ≤ 1) (N : ℕ) :
    1 - ∑ i ∈ Finset.range N, e i ≤ ∏ i ∈ Finset.range N, (1 - e i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range N, e i := Finset.sum_nonneg fun i _ => h0 i
    nlinarith [h0 N, h1 N]

theorem OMA.solution : type_of% @OMA.S_mo_111586.main := by
  set f : ℕ → ℝ := fun n => OMA.S_mo_111586.erf ((n : ℝ) + 1) with hf
  set s := Real.sqrt Real.pi with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr Real.pi_pos
  have hs1 : 1.772 < s := (Real.lt_sqrt (by norm_num)).mpr (by linarith [Real.pi_gt_d4])
  have hs2 : s < 1.7725 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_d4])
  set r := Real.exp (-5) with hr
  set K := 2 / s * (Real.exp (-4) / 2) with hK
  have he1 := Real.exp_one_gt_d9
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 0.01 := by
    have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    have : 100 < Real.exp 5 := by rw [h5]; nlinarith [pow_le_pow_left₀ (by norm_num) he1.le 5]
    rw [hr, Real.exp_neg]
    rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; norm_num; linarith
  have he4 : Real.exp (-4) < 0.0184 := by
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have : 54.4 < Real.exp 4 := by rw [h4]; nlinarith [pow_le_pow_left₀ (by norm_num) he1.le 4]
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; norm_num; linarith
  have hK0 : 0 ≤ K := by positivity
  have hfs : ∀ i : ℕ, 0 ≤ 1 - f (i + 1) ∧ 1 - f (i + 1) ≤ K * r ^ i := by
    intro i
    have hc : ((i + 1 : ℕ) : ℝ) + 1 = (i : ℝ) + 2 := by push_cast; ring
    have hm : (0 : ℝ) < (i : ℝ) + 2 := by positivity
    have ht := OMA.S111_tail ((i : ℝ) + 2) hm
    simp only [hf]
    rw [hc]
    refine ⟨ht.1, ht.2.trans ?_⟩
    rw [hK, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hii : (i : ℝ) ≤ (i : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero i
    have hexp : Real.exp (-(((i : ℝ) + 2) * ((i : ℝ) + 2))) ≤ Real.exp (-4) * r ^ i := by
      rw [hr, ← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hpos : 0 ≤ Real.exp (-4) * r ^ i := by positivity
    rw [div_le_iff₀ hm]
    have : Real.exp (-4) / 2 * r ^ i * 2 ≤ Real.exp (-4) / 2 * r ^ i * ((i : ℝ) + 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
    nlinarith
  have hK1 : K < 1 := by
    have : 2 / s * (Real.exp (-4) / 2) = Real.exp (-4) / s := by field_simp
    rw [hK, this, div_lt_iff₀ hspos]; linarith
  have hfnn : ∀ i : ℕ, 0 ≤ f (i + 1) := fun i => by
    have := pow_le_one₀ hr0.le (by linarith : r ≤ 1) (n := i)
    nlinarith [(hfs i).2, pow_nonneg hr0.le i]
  have hsum : Summable (fun i : ℕ => K * r ^ i) :=
    (summable_geometric_of_lt_one hr0.le (by linarith)).mul_left K
  have hmul : Multipliable f := by
    have h1 : Summable (fun n => f n - 1) := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_norm_bounded hsum (fun i => ?_)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hfs i).1, (hfs i).2]
    have := Real.multipliable_one_add_of_summable h1
    simpa using this
  have htend := (hmul.hasProd.tendsto_prod_nat).comp (Filter.tendsto_add_atTop_nat 1)
  have hP : ∀ N, ∏ i ∈ Finset.range (N + 1), f i = f 0 * ∏ i ∈ Finset.range N, f (i + 1) :=
    fun N => by rw [Finset.prod_range_succ', mul_comm]
  have hf0 : f 0 = OMA.S_mo_111586.erf 1 := by simp [hf]
  -- bounds on erf 1
  have hint := OMA.S111_int
  rw [abs_le] at hint
  have hE : OMA.S_mo_111586.erf 1 * s = 2 * ∫ t in (0:ℝ)..1, Real.exp (-t ^ 2) := by
    unfold OMA.S_mo_111586.erf; rw [← hs]; field_simp
  set I := ∫ t in (0:ℝ)..1, Real.exp (-t ^ 2)
  set E := OMA.S_mo_111586.erf 1
  have hE1 : E < 0.85 := by nlinarith
  have hE2 : 0.8424 ≤ E := by nlinarith
  have hup : ∀ N, ∏ i ∈ Finset.range N, f (i + 1) ≤ 1 := fun N =>
    Finset.prod_le_one (fun i _ => hfnn i)
      (fun i _ => by linarith [(hfs i).1])
  have hgeom : ∀ N, ∑ i ∈ Finset.range N, K * r ^ i ≤ K / (1 - r) := by
    intro N
    rw [div_eq_mul_inv, ← tsum_geometric_of_lt_one hr0.le (by linarith), ← tsum_mul_left]
    exact hsum.sum_le_tsum _ (fun i _ => by positivity)
  have hlow : ∀ N, 1 - K / (1 - r) ≤ ∏ i ∈ Finset.range N, f (i + 1) := by
    intro N
    have hw := OMA.S111_weier (fun i => 1 - f (i + 1)) (fun i => (hfs i).1)
      (fun i => by linarith [hfnn i]) N
    simp only [sub_sub_cancel] at hw
    have : ∑ i ∈ Finset.range N, (1 - f (i + 1)) ≤ ∑ i ∈ Finset.range N, K * r ^ i :=
      Finset.sum_le_sum fun i _ => (hfs i).2
    linarith [hgeom N]
  have hQ : K / (1 - r) ≤ 0.0105 := by
    rw [div_le_iff₀ (by linarith), hK]
    have : 2 / s * (Real.exp (-4) / 2) = Real.exp (-4) / s := by field_simp
    rw [this, div_le_iff₀ hspos]
    nlinarith [Real.exp_pos (-4)]
  have hT1 : ∏' n, f n ≤ E := by
    refine le_of_tendsto' htend (fun N => ?_)
    simp only [Function.comp, hP, hf0]
    nlinarith [hup N]
  have hT2 : E * (1 - K / (1 - r)) ≤ ∏' n, f n := by
    refine ge_of_tendsto' htend (fun N => ?_)
    simp only [Function.comp, hP, hf0]
    nlinarith [hlow N]
  refine ⟨hmul, ?_, ?_⟩
  · show 83 / 100 < ∏' n, f n
    nlinarith
  · show ∏' n, f n < 85 / 100
    norm_num at hE1
    linarith
