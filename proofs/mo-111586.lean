import OMAStatements.S_mo_111586
import Mathlib

open OMA.S_mo_111586
open MeasureTheory Set

lemma hv15_pt (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    1 - t^2 + t^4/2 - t^6/6 + t^8/24 - t^10/120 - 7/4320 * t^12 ≤ Real.exp (-t^2) ∧
    Real.exp (-t^2) ≤ 1 - t^2 + t^4/2 - t^6/6 + t^8/24 - t^10/120 + 7/4320 * t^12 := by
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have hx : |(-t^2)| ≤ 1 := by rw [abs_neg, abs_of_nonneg (by positivity)]; exact ht2
  have h := Real.exp_bound hx (n := 6) (by norm_num)
  rw [abs_le] at h
  rw [abs_neg, abs_of_nonneg (sq_nonneg t)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · ring_nf at h1 ⊢; linarith
  · ring_nf at h2 ⊢; linarith

lemma hv15_G1 : 7466 / 10000 ≤ ∫ t in (0:ℝ)..1, Real.exp (-t^2) ∧
    ∫ t in (0:ℝ)..1, Real.exp (-t^2) ≤ 74686 / 100000 := by
  have hc : Continuous fun t : ℝ => Real.exp (-t^2) := by fun_prop
  have hlo : ∫ t in (0:ℝ)..1, (1 - t^2 + t^4/2 - t^6/6 + t^8/24 - t^10/120 - 7/4320 * t^12)
      ≤ ∫ t in (0:ℝ)..1, Real.exp (-t^2) :=
    intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _)
      (hc.intervalIntegrable _ _) (fun t ht => (hv15_pt t ht.1 ht.2).1)
  have hhi : ∫ t in (0:ℝ)..1, Real.exp (-t^2)
      ≤ ∫ t in (0:ℝ)..1, (1 - t^2 + t^4/2 - t^6/6 + t^8/24 - t^10/120 + 7/4320 * t^12) :=
    intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun t ht => (hv15_pt t ht.1 ht.2).2)
  have e1 : ∫ t in (0:ℝ)..1, (1 - t^2 + t^4/2 - t^6/6 + t^8/24 - t^10/120 - 7/4320 * t^12)
      = 1 - 1/3 + 1/10 - 1/42 + 1/216 - 1/1320 - 7/4320/13 := by
    have hd : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => t - t^3/3 + t^5/10 - t^7/42 + t^9/216
        - t^11/1320 - 7/4320 * (t^13/13))
        (1 - x^2 + x^4/2 - x^6/6 + x^8/24 - x^10/120 - 7/4320 * x^12) x := by
      intro x _
      have := ((((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 3)).add
        ((hasDerivAt_pow 5 x).div_const 10)).sub ((hasDerivAt_pow 7 x).div_const 42)).add
        ((hasDerivAt_pow 9 x).div_const 216)).sub ((hasDerivAt_pow 11 x).div_const 1320)).sub
        (((hasDerivAt_pow 13 x).div_const 13).const_mul (7/4320 : ℝ))
      refine this.congr_deriv ?_
      simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
  have e2 : ∫ t in (0:ℝ)..1, (1 - t^2 + t^4/2 - t^6/6 + t^8/24 - t^10/120 + 7/4320 * t^12)
      = 1 - 1/3 + 1/10 - 1/42 + 1/216 - 1/1320 + 7/4320/13 := by
    have hd : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => t - t^3/3 + t^5/10 - t^7/42 + t^9/216
        - t^11/1320 + 7/4320 * (t^13/13))
        (1 - x^2 + x^4/2 - x^6/6 + x^8/24 - x^10/120 + 7/4320 * x^12) x := by
      intro x _
      have := ((((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 3)).add
        ((hasDerivAt_pow 5 x).div_const 10)).sub ((hasDerivAt_pow 7 x).div_const 42)).add
        ((hasDerivAt_pow 9 x).div_const 216)).sub ((hasDerivAt_pow 11 x).div_const 1320)).add
        (((hasDerivAt_pow 13 x).div_const 13).const_mul (7/4320 : ℝ))
      refine this.congr_deriv ?_
      simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
  rw [e1] at hlo
  rw [e2] at hhi
  constructor <;> norm_num at hlo hhi ⊢ <;> linarith

lemma hv15_int : Integrable (fun t : ℝ => Real.exp (-t^2)) := by
  simpa using integrable_exp_neg_mul_sq (b := 1) one_pos

lemma hv15_split (x : ℝ) (hx : 0 ≤ x) :
    (∫ t in (0:ℝ)..x, Real.exp (-t^2)) + ∫ t in Ioi x, Real.exp (-t^2) = √Real.pi / 2 := by
  have h := integral_gaussian_Ioi 1
  simp only [neg_mul, one_mul, div_one] at h
  rw [← h, ← Ioc_union_Ioi_eq_Ioi hx, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    hv15_int.integrableOn hv15_int.integrableOn, intervalIntegral.integral_of_le hx]

lemma hv15_tail (x : ℝ) (hx : 0 < x) : ∫ t in Ioi x, Real.exp (-t^2) ≤ Real.exp (-x^2) / x := by
  have h := integral_exp_mul_Ioi (a := -x) (by linarith) x
  rw [neg_div_neg_eq, show -x * x = -x^2 by ring] at h
  rw [← h]
  apply setIntegral_mono_on hv15_int.integrableOn (integrableOn_exp_mul_Ioi (by linarith) x)
    measurableSet_Ioi
  intro t ht
  apply Real.exp_le_exp.mpr
  have : x < t := ht
  nlinarith

lemma hv15_erf (x : ℝ) (hx : 0 ≤ x) :
    erf x = 1 - 2 / √Real.pi * ∫ t in Ioi x, Real.exp (-t^2) := by
  have h := hv15_split x hx
  have hp : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  unfold erf
  rw [show (∫ t in (0:ℝ)..x, Real.exp (-t^2)) = √Real.pi / 2 - ∫ t in Ioi x, Real.exp (-t^2) by
    linarith]
  field_simp

lemma hv15_T0 (x : ℝ) : 0 ≤ ∫ t in Ioi x, Real.exp (-t^2) :=
  setIntegral_nonneg measurableSet_Ioi (fun t _ => (Real.exp_pos _).le)

lemma hv15_erf0 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ erf x := by
  unfold erf
  have hp : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hx (fun t _ => (Real.exp_pos _).le))

lemma hv15_weier (N : ℕ) (x : ℕ → ℝ) (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1) :
    1 - ∑ i ∈ Finset.range N, x i ≤ ∏ i ∈ Finset.range N, (1 - x i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range N, x i := Finset.sum_nonneg (fun i _ => h0 i)
    have h2 : 0 ≤ 1 - x N := by linarith [h1 N]
    have := mul_le_mul_of_nonneg_right ih h2
    nlinarith [h0 N]

theorem OMA.solution : type_of% @OMA.S_mo_111586.main := by
  have hp : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hs1 : (177245 / 100000 : ℝ) < √Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]; linarith [Real.pi_gt_d6]
  have hs2 : √Real.pi < 177246 / 100000 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_d6]
  obtain ⟨hG1, hG2⟩ := hv15_G1
  have herf1 : (84244 / 100000 : ℝ) ≤ erf 1 ∧ erf 1 < 85 / 100 := by
    unfold erf
    constructor
    · rw [div_mul_eq_mul_div, le_div_iff₀ hp]; nlinarith
    · rw [div_mul_eq_mul_div, div_lt_iff₀ hp]; nlinarith
  -- a n = 1 - erf (n+1)
  have ha0 : ∀ n : ℕ, 0 ≤ 1 - erf ((n:ℝ) + 1) := fun n => by
    rw [hv15_erf _ (by positivity)]
    have := hv15_T0 ((n:ℝ) + 1)
    have : 0 ≤ 2 / √Real.pi * ∫ t in Ioi ((n:ℝ) + 1), Real.exp (-t^2) := mul_nonneg (by positivity) this
    linarith
  have ha1 : ∀ n : ℕ, 1 - erf ((n:ℝ) + 1) ≤ 1 := fun n => by
    linarith [hv15_erf0 ((n:ℝ) + 1) (by positivity)]
  have haT : ∀ n : ℕ, 1 - erf ((n:ℝ) + 1)
      ≤ 2 / √Real.pi * (Real.exp (-((n:ℝ) + 1)^2) / ((n:ℝ) + 1)) := fun n => by
    rw [hv15_erf _ (by positivity)]
    have := hv15_tail ((n:ℝ) + 1) (by positivity)
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 / √Real.pi by positivity)
    linarith
  -- crude summability bound
  have hcrude : ∀ n : ℕ, 1 - erf ((n:ℝ) + 1) ≤ 2 * Real.exp (-1) * Real.exp (-1) ^ n := fun n => by
    refine (haT n).trans ?_
    have h1 : 2 / √Real.pi ≤ 2 := by rw [div_le_iff₀ hp]; nlinarith
    have h2 : Real.exp (-((n:ℝ) + 1)^2) / ((n:ℝ) + 1) ≤ Real.exp (-1) * Real.exp (-1) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, div_le_iff₀ (by positivity)]
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
      calc Real.exp (-((n:ℝ) + 1)^2) ≤ Real.exp (-1 + n * -1) :=
            Real.exp_le_exp.mpr (by nlinarith)
        _ ≤ Real.exp (-1 + n * -1) * ((n:ℝ) + 1) := by
            have := Real.exp_pos (-1 + n * -1); nlinarith
    calc 2 / √Real.pi * (Real.exp (-((n:ℝ) + 1)^2) / ((n:ℝ) + 1))
        ≤ 2 * (Real.exp (-1) * Real.exp (-1) ^ n) :=
          mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = _ := by ring
  have hsum : Summable (fun n : ℕ => -(1 - erf ((n:ℝ) + 1))) := by
    apply Summable.neg
    refine Summable.of_nonneg_of_le ha0 hcrude ?_
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le
      ((Real.exp_lt_exp.mpr (show (-1:ℝ) < 0 by norm_num)).trans_eq Real.exp_zero)).mul_left _
  have hm : Multipliable (fun n : ℕ => erf ((n:ℝ) + 1)) := by
    have := Real.multipliable_one_add_of_summable hsum
    convert this using 2
    ring
  -- sharp tail bound
  have he4 : Real.exp (-4) < 1832 / 100000 := by
    have h := Real.exp_one_gt_d9
    have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num), this]
    have h4 : (2.7182818283 : ℝ) ^ 4 < Real.exp 1 ^ 4 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    norm_num at h4 ⊢
    linarith
  have he5 : Real.exp (-5) < 1 / 100 := by
    have h := Real.exp_one_gt_d9
    have : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num), this]
    have h4 : (2.7182818283 : ℝ) ^ 5 < Real.exp 1 ^ 5 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    norm_num at h4 ⊢
    linarith
  have hsharp : ∀ k : ℕ, 1 - erf (((k + 1 : ℕ) : ℝ) + 1)
      ≤ (1 / √Real.pi * Real.exp (-4)) * Real.exp (-5) ^ k := fun k => by
    refine (haT (k + 1)).trans ?_
    push_cast
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have h2 : Real.exp (-((k:ℝ) + 1 + 1)^2) ≤ Real.exp (-4) * Real.exp (-5) ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : (k:ℝ) ≤ (k:ℝ)^2 := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp
        · have : (1:ℝ) ≤ k := by exact_mod_cast h
          nlinarith
      nlinarith
    have h3 : Real.exp (-((k:ℝ) + 1 + 1)^2) / ((k:ℝ) + 1 + 1)
        ≤ Real.exp (-4) * Real.exp (-5) ^ k / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have := Real.exp_pos (-((k:ℝ) + 1 + 1)^2)
      nlinarith
    calc 2 / √Real.pi * (Real.exp (-((k:ℝ) + 1 + 1)^2) / ((k:ℝ) + 1 + 1))
        ≤ 2 / √Real.pi * (Real.exp (-4) * Real.exp (-5) ^ k / 2) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by field_simp
  have hS : ∀ M : ℕ, ∑ k ∈ Finset.range M, (1 - erf (((k + 1 : ℕ) : ℝ) + 1)) ≤ 10442 / 1000000 := by
    intro M
    have hr0 : 0 ≤ Real.exp (-5) := (Real.exp_pos _).le
    have hr1 : Real.exp (-5) < 1 := by linarith
    calc ∑ k ∈ Finset.range M, (1 - erf (((k + 1 : ℕ) : ℝ) + 1))
        ≤ ∑ k ∈ Finset.range M, (1 / √Real.pi * Real.exp (-4)) * Real.exp (-5) ^ k :=
          Finset.sum_le_sum (fun k _ => hsharp k)
      _ = (1 / √Real.pi * Real.exp (-4)) * ((1 - Real.exp (-5) ^ M) / (1 - Real.exp (-5))) := by
          rw [← Finset.mul_sum, geom_sum_eq hr1.ne]
          congr 1
          rw [div_eq_div_iff (sub_ne_zero.mpr hr1.ne) (sub_ne_zero.mpr hr1.ne')]
          ring
      _ ≤ (1 / √Real.pi * Real.exp (-4)) * (1 / (1 - Real.exp (-5))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply div_le_div_of_nonneg_right _ (by linarith)
          have := pow_nonneg hr0 M
          linarith
      _ ≤ 10442 / 1000000 := by
          rw [div_mul_eq_mul_div, one_mul, div_mul_div_comm, mul_one,
            div_le_iff₀ (mul_pos hp (by linarith))]
          have : 177245 / 100000 * (1 - 1 / 100) ≤ √Real.pi * (1 - Real.exp (-5)) :=
            mul_le_mul hs1.le (by linarith) (by norm_num) hp.le
          linarith
  have hpart : ∀ M : ℕ, erf 1 * (1 - 10442 / 1000000) ≤ ∏ i ∈ Finset.range (M + 1), erf ((i:ℝ) + 1)
      ∧ ∏ i ∈ Finset.range (M + 1), erf ((i:ℝ) + 1) ≤ erf 1 := by
    intro M
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, zero_add]
    have hW := hv15_weier M (fun k => 1 - erf (((k + 1 : ℕ) : ℝ) + 1)) (fun k => ha0 _) (fun k => ha1 _)
    simp only [sub_sub_cancel] at hW
    have hP1 : ∏ k ∈ Finset.range M, erf (((k + 1 : ℕ) : ℝ) + 1) ≤ 1 :=
      Finset.prod_le_one (fun k _ => hv15_erf0 _ (by positivity))
        (fun k _ => by linarith [ha0 (k + 1)])
    have he0 := hv15_erf0 1 zero_le_one
    have hSM := hS M
    constructor
    · have : 1 - 10442 / 1000000 ≤ ∏ k ∈ Finset.range M, erf (((k + 1 : ℕ) : ℝ) + 1) := by linarith
      calc erf 1 * (1 - 10442 / 1000000) ≤ erf 1 * ∏ k ∈ Finset.range M, erf (((k + 1 : ℕ) : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left this he0
        _ = _ := by push_cast; ring
    · calc (∏ k ∈ Finset.range M, erf (((k + 1 : ℕ) : ℝ) + 1)) * erf 1 ≤ 1 * erf 1 :=
            mul_le_mul_of_nonneg_right hP1 he0
        _ = erf 1 := one_mul _
  have ht := hm.hasProd.tendsto_prod_nat
  refine ⟨hm, ?_, ?_⟩
  · have : erf 1 * (1 - 10442 / 1000000) ≤ ∏' n : ℕ, erf ((n:ℝ) + 1) := by
      apply ge_of_tendsto ht
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      exact (hpart M).1
    nlinarith [herf1.1]
  · have : ∏' n : ℕ, erf ((n:ℝ) + 1) ≤ erf 1 := by
      apply le_of_tendsto ht
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      exact (hpart M).2
    linarith [herf1.2]
