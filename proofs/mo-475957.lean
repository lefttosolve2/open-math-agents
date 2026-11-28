import OMAStatements.S_mo_475957

open MeasureTheory Set
open scoped Interval

namespace Claude475957

open OMA.S_mo_475957

/-! ### The mixing inequality -/

instance probIoc : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ⟨by simp⟩

lemma mixing (q φ : ℝ → ℝ) (hq : ContinuousOn q unitI) (hq0 : ∀ x ∈ unitI, 0 ≤ q x)
    (hint : (∫ x in (0 : ℝ)..1, q x) = 1) (hφ : Continuous φ) (hconv : ConvexOn ℝ (Ici 0) φ)
    (c : ℝ) (hc : c ∈ unitI) : cost φ (mix c (fun _ => 1) q) ≤ cost φ q := by
  have hu : uIcc (0 : ℝ) 1 = unitI := uIcc_of_le zero_le_one
  have hqi : IntervalIntegrable q volume 0 1 := (hu ▸ hq).intervalIntegrable
  have hφq : IntervalIntegrable (fun x => φ (q x)) volume 0 1 :=
    (hφ.comp_continuousOn (hu ▸ hq)).intervalIntegrable
  have hmixc : ContinuousOn (fun x => (1 - c) * (1 : ℝ) + c * q x) (uIcc 0 1) :=
    continuousOn_const.add (continuousOn_const.mul (hu ▸ hq))
  have hφm : IntervalIntegrable (fun x => φ ((1 - c) * (1 : ℝ) + c * q x)) volume 0 1 :=
    (hφ.comp_continuousOn hmixc).intervalIntegrable
  have hpt : ∀ x ∈ Icc (0 : ℝ) 1, φ ((1 - c) * (1 : ℝ) + c * q x) ≤ (1 - c) * φ 1 + c * φ (q x) := by
    intro x hx
    have := hconv.2 (Set.mem_Ici.2 (zero_le_one : (0 : ℝ) ≤ 1)) (Set.mem_Ici.2 (hq0 x hx))
      (sub_nonneg.2 hc.2) hc.1 (by ring)
    simpa [smul_eq_mul] using this
  have hjensen : φ 1 ≤ ∫ x in (0 : ℝ)..1, φ (q x) := by
    have h := hconv.map_integral_le (μ := volume.restrict (Ioc (0 : ℝ) 1)) (f := q)
      hφ.continuousOn isClosed_Ici
      ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx =>
        hq0 x ⟨hx.1.le, hx.2⟩))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hqi)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hφq)
    rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
      hint] at h
    exact h
  have hrhs : IntervalIntegrable (fun x => (1 - c) * φ 1 + c * φ (q x)) volume 0 1 :=
    intervalIntegrable_const.add (hφq.const_mul c)
  have h1 : (∫ x in (0 : ℝ)..1, φ ((1 - c) * (1 : ℝ) + c * q x)) ≤
      ∫ x in (0 : ℝ)..1, ((1 - c) * φ 1 + c * φ (q x)) :=
    intervalIntegral.integral_mono_on zero_le_one hφm hrhs hpt
  have h2 : (∫ x in (0 : ℝ)..1, ((1 - c) * φ 1 + c * φ (q x))) =
      (1 - c) * φ 1 + c * ∫ x in (0 : ℝ)..1, φ (q x) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (hφq.const_mul c),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    simp
  unfold cost mix
  have h3 : 0 ≤ 1 - c := sub_nonneg.2 hc.2
  nlinarith

/-! ### The cosine family -/

noncomputable def q1 (x : ℝ) : ℝ := 1 + Real.cos (2 * Real.pi * x)

lemma cosine_half : cosine (1 / 2) = q1 := by
  funext x
  unfold cosine q1
  have : Real.sqrt (1 / 2 * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 * (1 - 1 / 2) : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [this]; ring

lemma q1_int : (∫ x in (0 : ℝ)..1, q1 x) = 1 := by
  unfold q1
  have hc : (∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x)) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left (fun y => Real.cos y) (by positivity : 2 * Real.pi ≠ 0)]
    simp
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _), hc]
  simp

lemma cosine_mix (c : ℝ) :
    cosine c = mix (2 * Real.sqrt (c * (1 - c))) (fun _ => 1) q1 := by
  funext x
  unfold cosine mix q1
  ring

lemma amp_mem (c : ℝ) (hc : c ∈ unitI) : 2 * Real.sqrt (c * (1 - c)) ∈ unitI := by
  refine ⟨by positivity, ?_⟩
  have : Real.sqrt (c * (1 - c)) ≤ 1 / 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by nlinarith [sq_nonneg (c - 1 / 2)]⟩
  linarith

lemma cosine_le (φ : ℝ → ℝ) (hφ : Continuous φ) (hconv : ConvexOn ℝ (Ici 0) φ) (c : ℝ)
    (hc : c ∈ unitI) : cost φ (cosine c) ≤ cost φ (cosine (1 / 2)) := by
  rw [cosine_mix c, cosine_half]
  refine mixing q1 φ (by unfold q1; fun_prop) (fun x _ => ?_) q1_int hφ hconv _ (amp_mem c hc)
  unfold q1
  linarith [Real.neg_one_le_cos (2 * Real.pi * x)]

/-! ### Two-step densities -/

/-- The function equal to `y` on `(-∞, k]` and to `z` on `(k, ∞)`. -/
noncomputable def st (k y z : ℝ) (x : ℝ) : ℝ := if x ≤ k then y else z

lemma st_meas (k y z : ℝ) : Measurable (st k y z) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

lemma st_integral (φ : ℝ → ℝ) (k y z : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    IntervalIntegrable (fun x => φ (st k y z x)) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, φ (st k y z x)) = k * φ y + (1 - k) * φ z := by
  have e1 : ∀ x ∈ Ι (0 : ℝ) k, φ y = φ (st k y z x) := by
    intro x hx
    rw [uIoc_of_le hk0] at hx
    simp [st, hx.2]
  have e2 : ∀ x ∈ Ι k (1 : ℝ), φ z = φ (st k y z x) := by
    intro x hx
    rw [uIoc_of_le hk1] at hx
    simp [st, not_le.2 hx.1]
  have i1 : IntervalIntegrable (fun x => φ (st k y z x)) volume 0 k :=
    (intervalIntegrable_const (c := φ y)).congr e1
  have i2 : IntervalIntegrable (fun x => φ (st k y z x)) volume k 1 :=
    (intervalIntegrable_const (c := φ z)).congr e2
  refine ⟨i1.trans i2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have v1 : (∫ x in (0 : ℝ)..k, φ (st k y z x)) = k * φ y := by
    rw [← intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall e1),
      intervalIntegral.integral_const]
    simp
  have v2 : (∫ x in k..(1 : ℝ), φ (st k y z x)) = (1 - k) * φ z := by
    rw [← intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall e2),
      intervalIntegral.integral_const]
    simp
  rw [v1, v2]

lemma st_cost (φ : ℝ → ℝ) (k y z : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    cost φ (st k y z) = k * φ y + (1 - k) * φ z := (st_integral φ k y z hk0 hk1).2

/-- `((1 - t) + t y)^m ≤ (1 - t) + t y^m`. -/
lemma pow_mix_le (m : ℕ) {t y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hy : 0 ≤ y) :
    (1 + t * (y - 1)) ^ m ≤ (1 - t) + t * y ^ m := by
  have := (convexOn_pow m).2 (Set.mem_Ici.2 (zero_le_one : (0 : ℝ) ≤ 1)) (Set.mem_Ici.2 hy)
    (sub_nonneg.2 ht1) ht0 (by ring)
  simp only [smul_eq_mul, one_pow, mul_one] at this
  calc (1 + t * (y - 1)) ^ m = ((1 - t) + t * y) ^ m := by ring_nf
    _ ≤ (1 - t) + t * y ^ m := this

/-- Power integral of the mixture of the uniform density with a two-step density. -/
lemma mix_power_le (m : ℕ) {k y z t : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    power m (st k (1 + t * (y - 1)) (1 + t * (z - 1))) ≤
      (1 - t) + t * (k * y ^ m + (1 - k) * z ^ m) := by
  unfold power
  rw [st_cost _ _ _ _ hk0 hk1]
  have h1 := pow_mix_le m ht0 ht1 hy
  have h2 := pow_mix_le m ht0 ht1 hz
  have h3 : 0 ≤ 1 - k := sub_nonneg.2 hk1
  nlinarith [mul_le_mul_of_nonneg_left h1 hk0, mul_le_mul_of_nonneg_left h2 h3]

noncomputable def P0 (m : ℕ) : ℝ := 1 / 10 * (1 / 100) ^ m + (1 - 1 / 10) * (111 / 100) ^ m
noncomputable def P1 (m : ℕ) : ℝ := 1 / 20 * 3 ^ m + (1 - 1 / 20) * (17 / 19) ^ m

lemma big (m : ℕ) (hm : 4 ≤ m) : 20 * (111 / 100 : ℝ) ^ m < 3 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ, pow_succ]
    have : (0 : ℝ) < 3 ^ n := by positivity
    nlinarith

lemma P0_lt_P1 (m : ℕ) (hm : 2 ≤ m) : P0 m < P1 m := by
  rcases Nat.lt_or_ge m 4 with h | h
  · interval_cases m <;> (unfold P0 P1; norm_num)
  · have h1 : (1 / 100 : ℝ) ^ m ≤ (111 / 100) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
    have h2 := big m h
    have h3 : (0 : ℝ) ≤ (17 / 19) ^ m := by positivity
    unfold P0 P1
    nlinarith

lemma P0_le_P1 (m : ℕ) (hm : 1 ≤ m) : P0 m ≤ P1 m := by
  rcases Nat.lt_or_ge m 2 with h | h
  · interval_cases m; unfold P0 P1; norm_num
  · exact (P0_lt_P1 m h).le

lemma one_le_P0 (m : ℕ) : 1 ≤ P0 m := by
  have := (convexOn_pow m).2 (Set.mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 1 / 100))
    (Set.mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 111 / 100))
    (show (0 : ℝ) ≤ 1 / 10 by norm_num) (show (0 : ℝ) ≤ 1 - 1 / 10 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at this
  unfold P0
  have e : (1 / 10 * (1 / 100) + (1 - 1 / 10) * (111 / 100) : ℝ) = 1 := by norm_num
  rw [e, one_pow] at this
  exact this

lemma one_le_P1 (m : ℕ) (hm : 1 ≤ m) : 1 ≤ P1 m := (one_le_P0 m).trans (P0_le_P1 m hm)

lemma one_lt_P1 (m : ℕ) (hm : 2 ≤ m) : 1 < P1 m := lt_of_le_of_lt (one_le_P0 m) (P0_lt_P1 m hm)

/-! ### The family -/

noncomputable def legA (c : ℝ) : ℝ → ℝ :=
  st (1 / 10) (1 + (1 - 4 * c) * (1 / 100 - 1)) (1 + (1 - 4 * c) * (111 / 100 - 1))

noncomputable def legB (t : ℝ) : ℝ → ℝ :=
  st (1 / 20) (1 + t * (3 - 1)) (1 + t * (17 / 19 - 1))

noncomputable def pfam (c : ℝ) (x : ℝ) : ℝ :=
  if c ≤ 1 / 4 then legA c x else if c ≤ 1 / 2 then legB (4 * c - 1) x else legB (2 - 2 * c) x

lemma legA_cont (x : ℝ) : Continuous fun c => legA c x := by
  unfold legA st
  by_cases h : x ≤ 1 / 10
  · simp only [h, if_true]; fun_prop
  · simp only [h, if_false]; fun_prop

lemma legB_cont (x : ℝ) : Continuous fun t => legB t x := by
  unfold legB st
  by_cases h : x ≤ 1 / 20
  · simp only [h, if_true]; fun_prop
  · simp only [h, if_false]; fun_prop

lemma st_one (k x : ℝ) : st k 1 1 x = 1 := by unfold st; split_ifs <;> rfl

lemma pfam_cont (x : ℝ) : Continuous fun c => pfam c x := by
  unfold pfam
  refine Continuous.if_le (legA_cont x) ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le ((legB_cont x).comp (by fun_prop)) ((legB_cont x).comp (by fun_prop))
      continuous_id continuous_const ?_
    intro c hc
    have hc' : c = 1 / 2 := hc
    subst hc'
    norm_num
  · intro c hc
    have hc' : c = 1 / 4 := hc
    subst hc'
    have h2 : (1 / 4 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [h2, if_true]
    unfold legA legB
    norm_num [st_one]

/-- Every member of the family with `c ∈ [0, 1]` is a mixture of the uniform density with one of
the two extreme two-step densities. -/
lemma pfam_shape (c : ℝ) (hc : c ∈ unitI) :
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ pfam c = st (1 / 10) (1 + t * (1 / 100 - 1)) (1 + t * (111 / 100 - 1)))
    ∨ (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (c ≠ 1 / 2 → t < 1) ∧
        pfam c = st (1 / 20) (1 + t * (3 - 1)) (1 + t * (17 / 19 - 1))) := by
  obtain ⟨h0, h1⟩ := hc
  by_cases hA : c ≤ 1 / 4
  · left
    refine ⟨1 - 4 * c, by linarith, by linarith, ?_⟩
    funext x; unfold pfam; rw [if_pos hA]; rfl
  · right
    by_cases hB : c ≤ 1 / 2
    · refine ⟨4 * c - 1, by linarith [not_le.1 hA], by linarith, fun hne => ?_, ?_⟩
      · have : c < 1 / 2 := lt_of_le_of_ne hB hne
        linarith
      · funext x; unfold pfam; rw [if_neg hA, if_pos hB]; rfl
    · refine ⟨2 - 2 * c, by linarith, by linarith [not_le.1 hB], fun _ => by linarith [not_le.1 hB], ?_⟩
      funext x; unfold pfam; rw [if_neg hA, if_neg hB]; rfl

lemma pfam_half : pfam (1 / 2) = st (1 / 20) 3 (17 / 19) := by
  funext x
  have hA : ¬ ((1 / 2 : ℝ) ≤ 1 / 4) := by norm_num
  simp only [pfam, hA, if_false, le_refl, if_true, legB]
  norm_num

lemma pfam_zero : pfam 0 = st (1 / 10) (1 / 100) (111 / 100) := by
  funext x
  have hA : (0 : ℝ) ≤ 1 / 4 := by norm_num
  simp only [pfam, hA, if_true, legA]
  norm_num

lemma power_half (m : ℕ) : power m (pfam (1 / 2)) = P1 m := by
  rw [pfam_half]; unfold power P1
  rw [st_cost _ _ _ _ (by norm_num) (by norm_num)]

lemma mixval_pos {t y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hy : 0 < y) : 0 < 1 + t * (y - 1) := by
  have : 1 + t * (y - 1) = (1 - t) + t * y := by ring
  rw [this]
  rcases eq_or_lt_of_le ht0 with h | h
  · rw [← h]; norm_num
  · have := mul_pos h hy
    linarith

lemma st_pos {k y z : ℝ} (hy : 0 < y) (hz : 0 < z) (x : ℝ) : 0 < st k y z x := by
  unfold st; split_ifs <;> assumption

/-- The regularity and normalization clauses for a mixed two-step density. -/
lemma st_regular {k y z t : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hy : 0 < y) (hz : 0 < z)
    (hmean : k * y + (1 - k) * z = 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let p := st k (1 + t * (y - 1)) (1 + t * (z - 1))
    Measurable p ∧ (∀ x ∈ unitI, 0 < p x) ∧ (∫ x in (0 : ℝ)..1, p x) = 1 ∧
      (∀ m : ℕ, IntervalIntegrable (fun x => p x ^ m) volume 0 1) ∧
      IntervalIntegrable (fun x => p x * Real.log (p x)) volume 0 1 := by
  intro p
  refine ⟨st_meas _ _ _, fun x _ => st_pos (mixval_pos ht0 ht1 hy) (mixval_pos ht0 ht1 hz) x, ?_,
    fun m => (st_integral (fun u => u ^ m) _ _ _ hk0 hk1).1,
    (st_integral (fun u => u * Real.log u) _ _ _ hk0 hk1).1⟩
  have := (st_integral (fun u => u) k (1 + t * (y - 1)) (1 + t * (z - 1)) hk0 hk1).2
  rw [this]
  have e : k * (1 + t * (y - 1)) + (1 - k) * (1 + t * (z - 1)) = 1 + t * (k * y + (1 - k) * z - 1) := by
    ring
  rw [e, hmean]; ring

lemma info_lt : info (pfam (1 / 2)) < info (pfam 0) := by
  rw [pfam_half, pfam_zero]
  unfold info
  rw [st_cost _ _ _ _ (by norm_num) (by norm_num), st_cost _ _ _ _ (by norm_num) (by norm_num)]
  have l3 : Real.log 3 ≤ 0.6931471808 + 1 / 2 := by
    have h1 : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h2 : Real.log (3 / 2) ≤ 3 / 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h3 := Real.log_two_lt_d9
    linarith
  have l17 : Real.log (17 / 19) ≤ 17 / 19 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have l100 : Real.log (1 / 100) ≥ -5 := by
    have h1 : Real.log (1 / 100) = -Real.log 100 := by
      rw [one_div, Real.log_inv]
    have h2 : Real.log 100 ≤ 5 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h3 : Real.exp 5 = Real.exp 1 ^ 5 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h4 := Real.exp_one_gt_d9
      have h5 : (2.7 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
      rw [h3]
      norm_num at h5 ⊢
      linarith
    linarith
  have l111 : 1 - (111 / 100 : ℝ)⁻¹ ≤ Real.log (111 / 100) :=
    Real.one_sub_inv_le_log_of_pos (by norm_num)
  norm_num at l111 ⊢
  nlinarith

end Claude475957

open Claude475957 OMA.S_mo_475957 in
theorem OMA.solution : type_of% @OMA.S_mo_475957.main := by
  refine ⟨⟨pfam, pfam_cont, ?_, ?_, ?_, info_lt⟩, ?_, ?_⟩
  · intro c hc
    rcases pfam_shape c hc with ⟨t, ht0, ht1, hp⟩ | ⟨t, ht0, ht1, -, hp⟩
    · rw [hp]
      exact st_regular (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht0 ht1
    · rw [hp]
      exact st_regular (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht0 ht1
  · intro m hm c hc
    rw [power_half]
    have h1 := one_le_P1 m hm
    have h01 := P0_le_P1 m hm
    rcases pfam_shape c hc with ⟨t, ht0, ht1, hp⟩ | ⟨t, ht0, ht1, -, hp⟩
    · rw [hp]
      have := mix_power_le m (k := 1 / 10) (y := 1 / 100) (z := 111 / 100) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) ht0 ht1
      have e : (1 / 10 * (1 / 100 : ℝ) ^ m + (1 - 1 / 10) * (111 / 100) ^ m) = P0 m := rfl
      rw [e] at this
      nlinarith
    · rw [hp]
      have := mix_power_le m (k := 1 / 20) (y := 3) (z := 17 / 19) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) ht0 ht1
      have e : (1 / 20 * (3 : ℝ) ^ m + (1 - 1 / 20) * (17 / 19) ^ m) = P1 m := rfl
      rw [e] at this
      nlinarith
  · intro m hm c hc hne
    rw [power_half]
    have h1 := one_lt_P1 m hm
    have h01 := P0_lt_P1 m hm
    rcases pfam_shape c hc with ⟨t, ht0, ht1, hp⟩ | ⟨t, ht0, ht1, hlt, hp⟩
    · rw [hp]
      have := mix_power_le m (k := 1 / 10) (y := 1 / 100) (z := 111 / 100) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) ht0 ht1
      have e : (1 / 10 * (1 / 100 : ℝ) ^ m + (1 - 1 / 10) * (111 / 100) ^ m) = P0 m := rfl
      rw [e] at this
      have h0 := one_le_P0 m
      have hmix : (1 - t) + t * P0 m ≤ P0 m := by nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 h0)]
      linarith
    · rw [hp]
      have := mix_power_le m (k := 1 / 20) (y := 3) (z := 17 / 19) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) ht0 ht1
      have e : (1 / 20 * (3 : ℝ) ^ m + (1 - 1 / 20) * (17 / 19) ^ m) = P1 m := rfl
      rw [e] at this
      have hlt' := hlt hne
      have hmix : (1 - t) + t * P1 m < P1 m := by nlinarith [mul_pos (sub_pos.2 hlt') (sub_pos.2 h1)]
      linarith
  · intro q φ hq hq0 hint hφ hconv c hc
    exact mixing q φ hq hq0 hint hφ hconv c hc
  · intro c hc
    refine ⟨cosine_le _ Real.continuous_mul_log Real.convexOn_mul_log c hc, fun m => ?_⟩
    exact cosine_le _ (continuous_pow m) (convexOn_pow m) c hc
