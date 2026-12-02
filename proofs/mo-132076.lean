import OMAStatements.S_mo_132076
import Mathlib

noncomputable def OMA.mo132076_Phi (k : ℕ) (c : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..1, (1 - s) ^ 2 * (1 / s) ^ k * Real.exp (-c / s)

lemma OMA.mo132076_bound (m : ℕ) (a s : ℝ) (ha : 0 < a) (hs : 0 < s) :
    (1 / s) ^ m * Real.exp (-a / s) ≤ m.factorial / a ^ m := by
  have hy : 0 < a / s := div_pos ha hs
  have h := Real.pow_div_factorial_le_exp (a / s) hy.le m
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have e1 : (1 / s) ^ m = (a / s) ^ m / a ^ m := by
    rw [div_pow, div_pow, one_pow]; field_simp
  have e2 : Real.exp (-a / s) = (Real.exp (a / s))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [e1, e2]
  have hE : 0 < Real.exp (a / s) := Real.exp_pos _
  have ham : 0 < a ^ m := pow_pos ha m
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right ham]
  rw [← div_eq_mul_inv, div_le_iff₀ hE]
  have := (div_le_iff₀ hf).mp h
  linarith

lemma OMA.mo132076_meas (k : ℕ) (x : ℝ) : Measurable
    (fun s : ℝ => (1 - s) ^ 2 * (1 / s) ^ k * Real.exp (-x / s)) := by
  fun_prop

lemma OMA.mo132076_le (k : ℕ) (a x s : ℝ) (ha : 0 < a) (hx : a ≤ x) (hs : s ∈ Set.Ioc (0:ℝ) 1) :
    ‖(1 - s) ^ 2 * (1 / s) ^ k * Real.exp (-x / s)‖ ≤ k.factorial / a ^ k := by
  obtain ⟨hs0, hs1⟩ := hs
  have h1 : (1 - s) ^ 2 ≤ 1 := by nlinarith
  have h2 : Real.exp (-x / s) ≤ Real.exp (-a / s) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ hs0.le; linarith
  have hb := OMA.mo132076_bound k a s ha hs0
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (1 - s) ^ 2 * (1 / s) ^ k * Real.exp (-x / s)
      ≤ 1 * ((1 / s) ^ k * Real.exp (-a / s)) := by
        rw [mul_assoc]
        apply mul_le_mul h1 _ (by positivity) (by norm_num)
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ k.factorial / a ^ k := by rw [one_mul]; exact hb

lemma OMA.mo132076_int (k : ℕ) (x : ℝ) (hx : 0 < x) : IntervalIntegrable
    (fun s : ℝ => (1 - s) ^ 2 * (1 / s) ^ k * Real.exp (-x / s)) MeasureTheory.volume 0 1 := by
  refine (intervalIntegrable_const (c := (k.factorial / x ^ k : ℝ))).mono_fun'
    (OMA.mo132076_meas k x).aestronglyMeasurable ?_
  rw [Set.uIoc_of_le zero_le_one]
  refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall ?_)
  intro s hs
  exact OMA.mo132076_le k x x s hx le_rfl hs

lemma OMA.mo132076_deriv (k : ℕ) (c : ℝ) (hc : 0 < c) :
    HasDerivAt (OMA.mo132076_Phi k) (-OMA.mo132076_Phi (k + 1) c) c := by
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := 0) (b := 1)
    (F := fun x s => (1 - s) ^ 2 * (1 / s) ^ k * Real.exp (-x / s))
    (F' := fun x s => -((1 - s) ^ 2 * (1 / s) ^ (k + 1) * Real.exp (-x / s)))
    (x₀ := c) (s := Set.Ioi (c / 2)) (bound := fun _ => (k + 1).factorial / (c / 2) ^ (k + 1))
    (Ioi_mem_nhds (by linarith))
    (Filter.Eventually.of_forall (fun x => (OMA.mo132076_meas k x).aestronglyMeasurable))
    (OMA.mo132076_int k c hc)
    ((OMA.mo132076_meas (k + 1) c).neg.aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun s hs x hx => by
      rw [Set.uIoc_of_le zero_le_one] at hs
      rw [norm_neg]
      exact OMA.mo132076_le (k + 1) (c / 2) x s (by linarith) (le_of_lt hx) hs))
    intervalIntegrable_const
    (Filter.Eventually.of_forall (fun s hs x _ => by
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hs0 : s ≠ 0 := hs.1.ne'
      have h := ((hasDerivAt_neg x).div_const s).exp.const_mul ((1 - s) ^ 2 * (1 / s) ^ k)
      refine h.congr_deriv ?_
      rw [pow_succ]; ring))
  unfold OMA.mo132076_Phi
  have := key.2
  rw [intervalIntegral.integral_neg] at this
  exact this

lemma OMA.mo132076_ode (c : ℝ) (hc : 0 < c) :
    c * (OMA.mo132076_Phi 2 c - OMA.mo132076_Phi 1 c) = 3 * OMA.mo132076_Phi 0 c := by
  set A : ℕ → ℝ → ℝ := fun k s => (1 - s) ^ 2 * (1 / s) ^ k * Real.exp (-c / s) with hA
  have hint : ∀ k, IntervalIntegrable (A k) MeasureTheory.volume 0 1 :=
    fun k => OMA.mo132076_int k c hc
  have hderiv : ∀ s ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (fun s => (1 - s) ^ 3 * Real.exp (-c / s))
      (c * (A 2 s - A 1 s) - 3 * A 0 s) s := by
    intro s hs
    have hs0 : s ≠ 0 := hs.1.ne'
    have h1 : HasDerivAt (fun s : ℝ => (1 - s) ^ 3) (3 * (1 - s) ^ 2 * (-1)) s := by
      refine (((hasDerivAt_id s).const_sub 1).fun_pow 3).congr_deriv ?_
      simp
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-c / s)) (Real.exp (-c / s) * (c / s ^ 2)) s := by
      have := ((hasDerivAt_inv hs0).const_mul (-c)).exp
      refine (this.congr_deriv ?_).congr_of_eventuallyEq ?_
      · field_simp
      · filter_upwards with y; simp [div_eq_mul_inv]
    refine (h1.mul h2).congr_deriv ?_
    simp only [hA]
    field_simp
    ring
  have hlim0 : Filter.Tendsto (fun s : ℝ => (1 - s) ^ 3 * Real.exp (-c / s))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hneg : Filter.Tendsto (fun s : ℝ => -c / s) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
      have := (tendsto_inv_nhdsGT_zero.const_mul_atTop hc)
      have := Filter.tendsto_neg_atTop_atBot.comp this
      refine this.congr (fun s => ?_)
      simp [div_eq_mul_inv]
    have he := Real.tendsto_exp_atBot.comp hneg
    have hp : Filter.Tendsto (fun s : ℝ => (1 - s) ^ 3) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have : Continuous (fun s : ℝ => (1 - s) ^ 3) := by fun_prop
      have := this.tendsto 0
      simp only [sub_zero, one_pow] at this
      exact this.mono_left nhdsWithin_le_nhds
    have := hp.mul he
    simpa using this
  have hlim1 : Filter.Tendsto (fun s : ℝ => (1 - s) ^ 3 * Real.exp (-c / s))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hca : ContinuousAt (fun s : ℝ => (1 - s) ^ 3 * Real.exp (-c / s)) 1 := by
      refine ((continuousAt_const.sub continuousAt_id).pow 3).mul ?_
      exact Real.continuous_exp.continuousAt.comp (f := fun s : ℝ => -c / s)
        (continuousAt_const.div continuousAt_id one_ne_zero)
    have := hca.tendsto
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hint' : IntervalIntegrable (fun s => c * (A 2 s - A 1 s) - 3 * A 0 s)
      MeasureTheory.volume 0 1 :=
    (((hint 2).sub (hint 1)).const_mul c).sub ((hint 0).const_mul 3)
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv
    hint' hlim0 hlim1
  rw [intervalIntegral.integral_sub (((hint 2).sub (hint 1)).const_mul c) ((hint 0).const_mul 3),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hint 2) (hint 1)] at key
  unfold OMA.mo132076_Phi
  simp only [hA] at key
  linarith

lemma OMA.mo132076_cont0 : ContinuousOn (OMA.mo132076_Phi 0) (Set.Ici 0) := by
  have e : OMA.mo132076_Phi 0 = fun c => ∫ s in Set.Ioc (0:ℝ) 1,
      (1 - s) ^ 2 * (1 / s) ^ 0 * Real.exp (-c / s) := by
    funext c; unfold OMA.mo132076_Phi; rw [intervalIntegral.integral_of_le zero_le_one]
  rw [e]
  refine MeasureTheory.continuousOn_of_dominated (bound := fun _ => 1)
    (fun c _ => (OMA.mo132076_meas 0 c).aestronglyMeasurable) (fun c hc => ?_)
    (MeasureTheory.integrable_const _) (Filter.Eventually.of_forall (fun s => ?_))
  · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall (fun s hs => ?_))
    obtain ⟨hs0, hs1⟩ := hs
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_zero, mul_one]
    have h1 : (1 - s) ^ 2 ≤ 1 := by nlinarith
    have h2 : Real.exp (-c / s) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by simp at hc; linarith) hs0.le
    calc (1 - s) ^ 2 * Real.exp (-c / s) ≤ 1 * 1 :=
          mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = 1 := by norm_num
  · exact Continuous.continuousOn (by fun_prop)

lemma OMA.mo132076_le0 (c : ℝ) (hc : 0 ≤ c) : |OMA.mo132076_Phi 0 c| ≤ 1 := by
  unfold OMA.mo132076_Phi
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1) (C := 1)
    (f := fun s => (1 - s) ^ 2 * (1 / s) ^ 0 * Real.exp (-c / s)) (fun s hs => by
      rw [Set.uIoc_of_le zero_le_one] at hs
      obtain ⟨hs0, hs1⟩ := hs
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_zero, mul_one]
      have h1 : (1 - s) ^ 2 ≤ 1 := by nlinarith
      have h2 : Real.exp (-c / s) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hs0.le
      calc (1 - s) ^ 2 * Real.exp (-c / s) ≤ 1 * 1 :=
            mul_le_mul h1 h2 (by positivity) (by norm_num)
        _ = 1 := by norm_num)
  simpa using this

lemma OMA.mo132076_pos : 0 < OMA.mo132076_Phi 0 4 := by
  unfold OMA.mo132076_Phi
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (OMA.mo132076_int 0 4 (by norm_num))
    (fun s hs => ?_) zero_lt_one
  have : 0 < 1 - s := by linarith [hs.2]
  positivity

lemma OMA.mo132076_dx (x t : ℝ) (hx : 0 < x) (hx1 : x < 1) (ht : 0 < t) :
    HasDerivAt (fun x => x + x * t ^ 3 * OMA.mo132076_Phi 0 (2 * (1 - x) / (x * t)))
      (1 + t ^ 3 * OMA.mo132076_Phi 0 (2 * (1 - x) / (x * t)) +
        2 * t ^ 2 / x * OMA.mo132076_Phi 1 (2 * (1 - x) / (x * t))) x := by
  have hc : 0 < 2 * (1 - x) / (x * t) := div_pos (by linarith) (mul_pos hx ht)
  have hcd : HasDerivAt (fun x => 2 * (1 - x) / (x * t)) (-2 / (x ^ 2 * t)) x := by
    have := (((hasDerivAt_id x).const_sub 1).const_mul 2).div ((hasDerivAt_id x).mul_const t)
      (ne_of_gt (mul_pos hx ht))
    refine this.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hΦ := (OMA.mo132076_deriv 0 _ hc).comp x hcd
  have := (hasDerivAt_id x).add (((hasDerivAt_id x).mul_const (t ^ 3)).mul hΦ)
  refine this.congr_deriv ?_
  simp only [id, Function.comp_apply, zero_add, Nat.reduceAdd]
  generalize OMA.mo132076_Phi 0 (2 * (1 - x) / (x * t)) = A
  generalize OMA.mo132076_Phi 1 (2 * (1 - x) / (x * t)) = B
  generalize OMA.mo132076_Phi 2 (2 * (1 - x) / (x * t)) = C
  field_simp
  ring

lemma OMA.mo132076_dxx (x t : ℝ) (hx : 0 < x) (hx1 : x < 1) (ht : 0 < t) :
    HasDerivAt (fun x => 1 + t ^ 3 * OMA.mo132076_Phi 0 (2 * (1 - x) / (x * t)) +
        2 * t ^ 2 / x * OMA.mo132076_Phi 1 (2 * (1 - x) / (x * t)))
      (4 * t / x ^ 3 * OMA.mo132076_Phi 2 (2 * (1 - x) / (x * t))) x := by
  have hc : 0 < 2 * (1 - x) / (x * t) := div_pos (by linarith) (mul_pos hx ht)
  have hcd : HasDerivAt (fun x => 2 * (1 - x) / (x * t)) (-2 / (x ^ 2 * t)) x := by
    have := (((hasDerivAt_id x).const_sub 1).const_mul 2).div ((hasDerivAt_id x).mul_const t)
      (ne_of_gt (mul_pos hx ht))
    refine this.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have h0 := (OMA.mo132076_deriv 0 _ hc).comp x hcd
  have h1 := (OMA.mo132076_deriv 1 _ hc).comp x hcd
  have hinv : HasDerivAt (fun x : ℝ => 2 * t ^ 2 / x) (-(2 * t ^ 2) / x ^ 2) x := by
    have := (hasDerivAt_inv hx.ne').const_mul (2 * t ^ 2)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq ?_
    · field_simp
    · filter_upwards with y; simp [div_eq_mul_inv]
  have := ((hasDerivAt_const x (1 : ℝ)).add (h0.const_mul (t ^ 3))).add (hinv.mul h1)
  refine this.congr_deriv ?_
  simp only [id, Function.comp_apply, zero_add, Nat.reduceAdd]
  generalize OMA.mo132076_Phi 0 (2 * (1 - x) / (x * t)) = A
  generalize OMA.mo132076_Phi 1 (2 * (1 - x) / (x * t)) = B
  generalize OMA.mo132076_Phi 2 (2 * (1 - x) / (x * t)) = C
  field_simp
  ring

lemma OMA.mo132076_dt (x t : ℝ) (hx : 0 < x) (hx1 : x < 1) (ht : 0 < t) :
    HasDerivAt (fun t => x + x * t ^ 3 * OMA.mo132076_Phi 0 (2 * (1 - x) / (x * t)))
      (3 * x * t ^ 2 * OMA.mo132076_Phi 0 (2 * (1 - x) / (x * t)) +
        2 * (1 - x) * t * OMA.mo132076_Phi 1 (2 * (1 - x) / (x * t))) t := by
  have hc : 0 < 2 * (1 - x) / (x * t) := div_pos (by linarith) (mul_pos hx ht)
  have hcd : HasDerivAt (fun t => 2 * (1 - x) / (x * t)) (-(2 * (1 - x)) / (x * t ^ 2)) t := by
    have := ((hasDerivAt_id t).const_mul x).inv (ne_of_gt (mul_pos hx ht))
    have := this.const_mul (2 * (1 - x))
    refine (this.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [id]; field_simp
    · filter_upwards with y; simp [div_eq_mul_inv]
  have hΦ := (OMA.mo132076_deriv 0 _ hc).comp t hcd
  have := (hasDerivAt_const t x).add (((hasDerivAt_pow 3 t).const_mul x).mul hΦ)
  refine (this.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [id, Function.comp_apply, zero_add, Nat.reduceAdd]
    generalize OMA.mo132076_Phi 0 (2 * (1 - x) / (x * t)) = A
    generalize OMA.mo132076_Phi 1 (2 * (1 - x) / (x * t)) = B
    field_simp
    ring
  · filter_upwards with y; simp [mul_assoc]

lemma OMA.mo132076_contc (k : ℕ) : ContinuousOn
    (fun p : ℝ × ℝ => OMA.mo132076_Phi k (2 * (1 - p.1) / (p.1 * p.2)))
    ((Set.Ioo 0 1).prod (Set.Ioo 0 1)) := by
  intro p hp
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  have hc : 0 < 2 * (1 - p.1) / (p.1 * p.2) := div_pos (by linarith) (mul_pos h1 h3)
  have hca : ContinuousAt (fun p : ℝ × ℝ => 2 * (1 - p.1) / (p.1 * p.2)) p := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (mul_pos h1 h3).ne'
  exact ((OMA.mo132076_deriv k _ hc).continuousAt.comp
    (f := fun p : ℝ × ℝ => 2 * (1 - p.1) / (p.1 * p.2)) hca).continuousWithinAt

theorem OMA.solution : type_of% @OMA.S_mo_132076.main := by
  intro Ω
  have hΩ : Ω = (Set.Ioo 0 1).prod (Set.Ioo 0 1) := rfl
  have c0 := OMA.mo132076_contc 0
  have c1 := OMA.mo132076_contc 1
  have c2 := OMA.mo132076_contc 2
  rw [← hΩ] at c0 c1 c2
  have hfst : ∀ p ∈ Ω, p.1 ≠ 0 := fun p hp => hp.1.1.ne'
  refine ⟨fun p => p.1 + p.1 * p.2 ^ 3 * OMA.mo132076_Phi 0 (2 * (1 - p.1) / (p.1 * p.2)),
    fun p => 1 + p.2 ^ 3 * OMA.mo132076_Phi 0 (2 * (1 - p.1) / (p.1 * p.2)) +
        2 * p.2 ^ 2 / p.1 * OMA.mo132076_Phi 1 (2 * (1 - p.1) / (p.1 * p.2)),
    fun p => 4 * p.2 / p.1 ^ 3 * OMA.mo132076_Phi 2 (2 * (1 - p.1) / (p.1 * p.2)),
    fun p => 3 * p.1 * p.2 ^ 2 * OMA.mo132076_Phi 0 (2 * (1 - p.1) / (p.1 * p.2)) +
        2 * (1 - p.1) * p.2 * OMA.mo132076_Phi 1 (2 * (1 - p.1) / (p.1 * p.2)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- continuity on the closed square
    intro p hp
    obtain ⟨⟨hp1, hp1'⟩, hp2, hp2'⟩ := hp
    have hmaps : ∀ q ∈ (Set.Icc (0:ℝ) 1).prod (Set.Icc (0:ℝ) 1),
        0 ≤ 2 * (1 - q.1) / (q.1 * q.2) := by
      rintro q ⟨⟨a, b⟩, c, d⟩
      exact div_nonneg (by linarith) (mul_nonneg a c)
    by_cases h : 0 < p.1 ∧ 0 < p.2
    · have hca : ContinuousAt (fun p : ℝ × ℝ => 2 * (1 - p.1) / (p.1 * p.2)) p := by
        refine ContinuousAt.div (by fun_prop) (by fun_prop) (mul_pos h.1 h.2).ne'
      have hΦ : ContinuousWithinAt
          (fun q : ℝ × ℝ => OMA.mo132076_Phi 0 (2 * (1 - q.1) / (q.1 * q.2)))
          ((Set.Icc (0:ℝ) 1).prod (Set.Icc (0:ℝ) 1)) p :=
        (OMA.mo132076_cont0 _ (hmaps p ⟨⟨hp1, hp1'⟩, hp2, hp2'⟩)).comp
          (f := fun p : ℝ × ℝ => 2 * (1 - p.1) / (p.1 * p.2)) hca.continuousWithinAt hmaps
      exact (continuous_fst.continuousWithinAt).add
        (((continuous_fst.mul (continuous_snd.pow 3)).continuousWithinAt).mul hΦ)
    · have hz : p.1 * p.2 ^ 3 = 0 := by
        rcases not_and_or.mp h with h | h
        · rw [le_antisymm (not_lt.mp h) hp1]; ring
        · rw [le_antisymm (not_lt.mp h) hp2]; ring
      unfold ContinuousWithinAt
      simp only [hz, zero_mul, add_zero]
      have ht0 : Filter.Tendsto (fun q : ℝ × ℝ => q.1 * q.2 ^ 3)
          (nhdsWithin p ((Set.Icc (0:ℝ) 1).prod (Set.Icc (0:ℝ) 1))) (nhds 0) := by
        have : Continuous (fun q : ℝ × ℝ => q.1 * q.2 ^ 3) := by fun_prop
        have := this.tendsto p
        rw [hz] at this
        exact this.mono_left nhdsWithin_le_nhds
      have hb : Filter.Tendsto (fun q : ℝ × ℝ => q.1 * q.2 ^ 3 *
          OMA.mo132076_Phi 0 (2 * (1 - q.1) / (q.1 * q.2)))
          (nhdsWithin p ((Set.Icc (0:ℝ) 1).prod (Set.Icc (0:ℝ) 1))) (nhds 0) := by
        refine squeeze_zero_norm' ?_ (by simpa using ht0.norm)
        filter_upwards [self_mem_nhdsWithin] with q hq
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have := OMA.mo132076_le0 _ (hmaps q hq)
        calc |q.1 * q.2 ^ 3| * |OMA.mo132076_Phi 0 (2 * (1 - q.1) / (q.1 * q.2))|
            ≤ |q.1 * q.2 ^ 3| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
          _ = |q.1| * |q.2| ^ 3 := by rw [mul_one, abs_mul, abs_pow]
      have hf : Filter.Tendsto (fun q : ℝ × ℝ => q.1)
          (nhdsWithin p ((Set.Icc (0:ℝ) 1).prod (Set.Icc (0:ℝ) 1))) (nhds p.1) :=
        (continuous_fst.tendsto p).mono_left nhdsWithin_le_nhds
      have := hf.add hb
      simpa using this
  · intro p hp
    have h1 : ContinuousOn (fun p : ℝ × ℝ => 2 * p.2 ^ 2 / p.1) Ω :=
      ContinuousOn.div (by fun_prop) (by fun_prop) hfst
    exact (continuousOn_const.add ((continuous_snd.pow 3).continuousOn.mul c0)).add
      (h1.mul c1) p hp
  · intro p hp
    have h1 : ContinuousOn (fun p : ℝ × ℝ => 4 * p.2 / p.1 ^ 3) Ω :=
      ContinuousOn.div (by fun_prop) (by fun_prop) (fun p hp => pow_ne_zero 3 (hfst p hp))
    exact (h1.mul c2) p hp
  · intro p hp
    exact ((Continuous.continuousOn (by fun_prop)).mul c0).add
      ((Continuous.continuousOn (by fun_prop)).mul c1) p hp
  · intro p hp
    obtain ⟨⟨hx, hx1⟩, ht, ht1⟩ := hp
    refine ⟨OMA.mo132076_dx p.1 p.2 hx hx1 ht, OMA.mo132076_dxx p.1 p.2 hx hx1 ht,
      OMA.mo132076_dt p.1 p.2 hx hx1 ht, ?_⟩
    have hc : 0 < 2 * (1 - p.1) / (p.1 * p.2) := div_pos (by linarith) (mul_pos hx ht)
    have hode := OMA.mo132076_ode _ hc
    beta_reduce
    generalize OMA.mo132076_Phi 0 (2 * (1 - p.1) / (p.1 * p.2)) = A at hode ⊢
    generalize OMA.mo132076_Phi 1 (2 * (1 - p.1) / (p.1 * p.2)) = B at hode ⊢
    generalize OMA.mo132076_Phi 2 (2 * (1 - p.1) / (p.1 * p.2)) = C at hode ⊢
    field_simp at hode
    rw [show 1 / 2 * p.1 ^ 3 * (1 - p.1) * (4 * p.2 / p.1 ^ 3 * C) = 2 * (1 - p.1) * p.2 * C by
      field_simp; ring]
    linear_combination (-p.2) * hode
  · intro x hx
    simp
  · intro t ht
    simp
  · refine ⟨(1 / 2, 1 / 2), ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, ?_⟩
    have h4 : (2 * (1 - (1 / 2 : ℝ)) / (1 / 2 * (1 / 2))) = 4 := by norm_num
    simp only [h4]
    have := OMA.mo132076_pos
    intro h
    have : (1 / 2 : ℝ) * (1 / 2) ^ 3 * OMA.mo132076_Phi 0 4 = 0 := by linarith
    have : OMA.mo132076_Phi 0 4 = 0 := by
      rcases mul_eq_zero.mp this with h' | h'
      · norm_num at h'
      · exact h'
    linarith
