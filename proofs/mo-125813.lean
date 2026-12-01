import OMAStatements.S_mo_125813

namespace OMA.Mo125813

open Real Filter Topology MeasureTheory Set

/-- The profile `t ↦ sin² t / t^(1+α)`. -/
noncomputable def g (α t : ℝ) : ℝ := Real.sin t ^ 2 * t ^ (-(1 + α))

/-- Its derivative. -/
noncomputable def g' (α t : ℝ) : ℝ :=
  2 * Real.sin t * Real.cos t * t ^ (-(1 + α)) +
    Real.sin t ^ 2 * (-(1 + α) * t ^ (-(1 + α) - 1))

lemma hasDerivAt_g (α : ℝ) {t : ℝ} (ht : 0 < t) : HasDerivAt (g α) (g' α t) t := by
  have h1 : HasDerivAt (fun t => Real.sin t ^ 2) (2 * Real.sin t * Real.cos t) t := by
    have h := (hasDerivAt_pow 2 (Real.sin t)).comp t (Real.hasDerivAt_sin t)
    have h' : ((2 : ℕ) : ℝ) * Real.sin t ^ (2 - 1) * Real.cos t = 2 * Real.sin t * Real.cos t := by
      norm_num
    rw [h'] at h
    exact h
  have h2 : HasDerivAt (fun t => t ^ (-(1 + α))) (-(1 + α) * t ^ (-(1 + α) - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  exact h1.mul h2

lemma g_nonneg (α : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ g α t :=
  mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht _)

lemma sin_sq_le (t : ℝ) (ht : 0 ≤ t) : Real.sin t ^ 2 ≤ t ^ 2 := by
  have := Real.abs_sin_le_abs (x := t)
  rw [abs_of_nonneg ht] at this
  calc Real.sin t ^ 2 = |Real.sin t| ^ 2 := (sq_abs _).symm
    _ ≤ t ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2

lemma g_le_small (α : ℝ) {t : ℝ} (ht : 0 < t) : g α t ≤ t ^ (1 - α) := by
  unfold g
  have h1 : t ^ (1 - α) = t ^ 2 * t ^ (-(1 + α)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht]; congr 1; push_cast; ring
  rw [h1]
  exact mul_le_mul_of_nonneg_right (sin_sq_le t ht.le) (Real.rpow_nonneg ht.le _)

lemma g_le_large (α : ℝ) {t : ℝ} (ht : 0 < t) : g α t ≤ t ^ (-(1 + α)) := by
  unfold g
  have : Real.sin t ^ 2 ≤ 1 := by
    have := Real.sin_sq_add_cos_sq t
    nlinarith [sq_nonneg (Real.cos t)]
  calc Real.sin t ^ 2 * t ^ (-(1 + α)) ≤ 1 * t ^ (-(1 + α)) :=
        mul_le_mul_of_nonneg_right this (Real.rpow_nonneg ht.le _)
    _ = t ^ (-(1 + α)) := one_mul _

lemma abs_g'_le (α : ℝ) (hα : 0 ≤ 1 + α) {t : ℝ} (ht : 0 < t) :
    |g' α t| ≤ (3 + α) * t ^ (-α) := by
  unfold g'
  have hs : |Real.sin t| ≤ t := by
    have := Real.abs_sin_le_abs (x := t); rwa [abs_of_pos ht] at this
  have hc : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
  have e1 : t * t ^ (-(1 + α)) = t ^ (-α) := by
    conv_lhs => arg 1; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht]; congr 1; ring
  have e2 : t ^ 2 * t ^ (-(1 + α) - 1) = t ^ (-α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht]; congr 1; push_cast; ring
  have p1 : 0 ≤ t ^ (-(1 + α)) := Real.rpow_nonneg ht.le _
  have p2 : 0 ≤ t ^ (-(1 + α) - 1) := Real.rpow_nonneg ht.le _
  have p3 : 0 ≤ t ^ (-α) := Real.rpow_nonneg ht.le _
  have b1 : |2 * Real.sin t * Real.cos t * t ^ (-(1 + α))| ≤ 2 * t ^ (-α) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg p1, abs_two, ← e1]
    have := mul_le_mul hs hc (abs_nonneg _) ht.le
    nlinarith [abs_nonneg (Real.sin t), abs_nonneg (Real.cos t)]
  have b2 : |Real.sin t ^ 2 * (-(1 + α) * t ^ (-(1 + α) - 1))| ≤ (1 + α) * t ^ (-α) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hα, abs_of_nonneg p2, abs_of_nonneg (sq_nonneg _),
      ← e2]
    calc Real.sin t ^ 2 * ((1 + α) * t ^ (-(1 + α) - 1))
        ≤ t ^ 2 * ((1 + α) * t ^ (-(1 + α) - 1)) :=
          mul_le_mul_of_nonneg_right (sin_sq_le t ht.le) (mul_nonneg hα p2)
      _ = (1 + α) * (t ^ 2 * t ^ (-(1 + α) - 1)) := by ring
  calc _ ≤ |2 * Real.sin t * Real.cos t * t ^ (-(1 + α))| +
        |Real.sin t ^ 2 * (-(1 + α) * t ^ (-(1 + α) - 1))| := abs_add_le _ _
    _ ≤ 2 * t ^ (-α) + (1 + α) * t ^ (-α) := add_le_add b1 b2
    _ = (3 + α) * t ^ (-α) := by ring

lemma continuousOn_g (α : ℝ) : ContinuousOn (g α) (Ioi 0) := fun _ ht =>
  (hasDerivAt_g α ht).continuousAt.continuousWithinAt

lemma integrableOn_g (α : ℝ) (h1 : 1 < α) (h2 : α < 2) : IntegrableOn (g α) (Ioi 0) := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hint : IntegrableOn (fun t : ℝ => t ^ (1 - α)) (Ioc 0 1) := by
      have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := 1 - α)
        (by linarith)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp this
    have hm : AEStronglyMeasurable (g α) (volume.restrict (Ioc (0 : ℝ) 1)) :=
      ((continuousOn_g α).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
    refine hint.mono' hm ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (g_nonneg α ht.1.le)]
    exact g_le_small α ht.1
  · have hint : IntegrableOn (fun t : ℝ => t ^ (-(1 + α))) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hm : AEStronglyMeasurable (g α) (volume.restrict (Ioi (1 : ℝ))) :=
      ((continuousOn_g α).mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi
    refine hint.mono' hm ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    rw [Real.norm_eq_abs, abs_of_nonneg (g_nonneg α ht0.le)]
    exact g_le_large α ht0

end OMA.Mo125813

namespace OMA.Mo125813

open Real Filter Topology MeasureTheory Set

lemma intervalIntegrable_g (α : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (g α) volume a b := by
  refine ContinuousOn.intervalIntegrable ((continuousOn_g α).mono ?_)
  intro t ht
  rw [uIcc_of_le hab] at ht
  exact lt_of_lt_of_le ha ht.1

/-- One step of the Riemann sum. -/
lemma step_est (α : ℝ) (hα : 1 < α) {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    |(∫ t in a..a + x, g α t) - x * g α a| ≤ (3 + α) * a ^ (-α) * x ^ 2 := by
  set C := (3 + α) * a ^ (-α) with hC
  have hderiv : ∀ t ∈ Icc a (a + x), HasDerivWithinAt (g α) (g' α t) (Icc a (a + x)) t :=
    fun t ht => (hasDerivAt_g α (lt_of_lt_of_le ha ht.1)).hasDerivWithinAt
  have hbound : ∀ t ∈ Ico a (a + x), ‖g' α t‖ ≤ C := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    rw [Real.norm_eq_abs]
    calc |g' α t| ≤ (3 + α) * t ^ (-α) := abs_g'_le α (by linarith) ht0
      _ ≤ (3 + α) * a ^ (-α) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha ht.1 (by linarith))
          (by linarith)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound
  have hint : ‖∫ t in a..a + x, (g α t - g α a)‖ ≤ C * x * |a + x - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [uIoc_of_le (by linarith)] at ht
    have h1 := hmvt t ⟨ht.1.le, ht.2⟩
    have hC0 : 0 ≤ C := mul_nonneg (by linarith) (Real.rpow_nonneg ha.le _)
    calc ‖g α t - g α a‖ ≤ C * (t - a) := h1
      _ ≤ C * x := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hC0
  have hsplit : (∫ t in a..a + x, (g α t - g α a)) = (∫ t in a..a + x, g α t) - x * g α a := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_g α ha (by linarith))
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hsplit, Real.norm_eq_abs] at hint
  calc _ ≤ C * x * |a + x - a| := hint
    _ = C * x ^ 2 := by rw [add_sub_cancel_left, abs_of_pos hx]; ring

lemma partial_est (α : ℝ) (hα : 1 < α) {x : ℝ} (hx : 0 < x) (N : ℕ) :
    |x * (∑ k ∈ Finset.range N, g α ((k + 1) * x)) - ∫ t in x..(N + 1) * x, g α t| ≤
      (3 + α) * x ^ (2 - α) * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-α) := by
  have hadj : (∑ k ∈ Finset.range N, ∫ t in ((k : ℝ) + 1) * x..((k : ℝ) + 1 + 1) * x, g α t) =
      ∫ t in x..(N + 1) * x, g α t := by
    have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := g α)
      (a := fun k : ℕ => ((k : ℝ) + 1) * x) (n := N) (fun k _ => intervalIntegrable_g α
        (by positivity) (by push_cast; nlinarith))
    simpa using this
  rw [← hadj, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hk : (0 : ℝ) < (k + 1) * x := by positivity
  have h := step_est α hα hk hx
  have e1 : ((k : ℝ) + 1 + 1) * x = (k + 1) * x + x := by ring
  rw [e1, abs_sub_comm]
  calc _ ≤ (3 + α) * ((k + 1) * x) ^ (-α) * x ^ 2 := h
    _ = (3 + α) * x ^ (2 - α) * ((k : ℝ) + 1) ^ (-α) := by
      rw [Real.mul_rpow (by positivity) hx.le]
      have : x ^ (2 - α) = x ^ (-α) * x ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hx]; congr 1; push_cast; ring
      rw [this]; ring

end OMA.Mo125813

namespace OMA.Mo125813

open Real Filter Topology MeasureTheory Set

lemma summable_shift_rpow {p : ℝ} (hp : p < -1) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ p) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hp)
  exact h.congr fun k => by push_cast; ring_nf

lemma summable_g (α : ℝ) (hα : 1 < α) {x : ℝ} (hx : 0 < x) :
    Summable (fun k : ℕ => g α ((k + 1) * x)) := by
  have hs : Summable (fun k : ℕ => x ^ (-(1 + α)) * ((k : ℝ) + 1) ^ (-(1 + α))) :=
    (summable_shift_rpow (by linarith)).mul_left _
  refine Summable.of_nonneg_of_le (fun k => g_nonneg α (by positivity)) (fun k => ?_) hs
  calc g α ((k + 1) * x) ≤ ((k + 1) * x) ^ (-(1 + α)) := g_le_large α (by positivity)
    _ = x ^ (-(1 + α)) * ((k : ℝ) + 1) ^ (-(1 + α)) := by
      rw [Real.mul_rpow (by positivity) hx.le]; ring

lemma tail_est (α : ℝ) (hα : 1 < α) (hα2 : α < 2) {x : ℝ} (hx : 0 < x) :
    |x * (∑' k : ℕ, g α ((k + 1) * x)) - ∫ t in Ioi x, g α t| ≤
      (3 + α) * x ^ (2 - α) * ∑' k : ℕ, ((k : ℝ) + 1) ^ (-α) := by
  have hZ : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-α)) := summable_shift_rpow (by linarith)
  have h1 : Tendsto (fun N : ℕ => x * ∑ k ∈ Finset.range N, g α ((k + 1) * x)) atTop
      (𝓝 (x * ∑' k : ℕ, g α ((k + 1) * x))) :=
    ((summable_g α hα hx).hasSum.tendsto_sum_nat).const_mul x
  have hb : Tendsto (fun N : ℕ => ((N : ℝ) + 1) * x) atTop atTop := by
    refine tendsto_atTop_mono (fun N => ?_) (tendsto_natCast_atTop_atTop.atTop_mul_const hx)
    nlinarith
  have h2 : Tendsto (fun N : ℕ => ∫ t in x..((N : ℝ) + 1) * x, g α t) atTop
      (𝓝 (∫ t in Ioi x, g α t)) :=
    intervalIntegral_tendsto_integral_Ioi x
      ((integrableOn_g α hα hα2).mono_set (Ioi_subset_Ioi hx.le)) hb
  have h3 := (h1.sub h2).abs
  refine le_of_tendsto h3 (Eventually.of_forall fun N => (partial_est α hα hx N).trans ?_)
  exact mul_le_mul_of_nonneg_left (hZ.sum_le_tsum _ (fun i _ => by positivity))
    (mul_nonneg (by linarith) (Real.rpow_nonneg hx.le _))

lemma head_est (α : ℝ) (hα : 1 < α) (hα2 : α < 2) {x : ℝ} (hx : 0 < x) :
    |(∫ t in Ioi 0, g α t) - ∫ t in Ioi x, g α t| ≤ x ^ (2 - α) / (2 - α) := by
  have hint := integrableOn_g α hα hα2
  have hunion : Ioi (0 : ℝ) = Ioc 0 x ∪ Ioi x := (Ioc_union_Ioi_eq_Ioi hx.le).symm
  rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hx.le)),
    add_sub_cancel_right]
  have h0 : 0 ≤ ∫ t in Ioc 0 x, g α t :=
    setIntegral_nonneg measurableSet_Ioc (fun t ht => g_nonneg α ht.1.le)
  rw [abs_of_nonneg h0]
  have hpow : IntegrableOn (fun t : ℝ => t ^ (1 - α)) (Ioc 0 x) := by
    have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x) (r := 1 - α)
      (by linarith)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mp this
  calc ∫ t in Ioc 0 x, g α t ≤ ∫ t in Ioc 0 x, t ^ (1 - α) :=
        setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self) hpow measurableSet_Ioc
          (fun t ht => g_le_small α ht.1)
    _ = x ^ (2 - α) / (2 - α) := by
      rw [← intervalIntegral.integral_of_le hx.le, integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow (by linarith)]
      have e : 1 - α + 1 = 2 - α := by ring
      rw [e, sub_zero]

lemma g_pos (α : ℝ) {t : ℝ} (ht : 0 < t) (htπ : t < π) : 0 < g α t :=
  mul_pos (pow_pos (Real.sin_pos_of_pos_of_lt_pi ht htπ) 2) (Real.rpow_pos_of_pos ht _)

lemma integral_g_pos (α : ℝ) (hα : 1 < α) (hα2 : α < 2) : 0 < ∫ t in Ioi 0, g α t := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] g α :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => g_nonneg α (le_of_lt ht))
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn (integrableOn_g α hα hα2)]
  have hsub : Ioo 0 π ⊆ Function.support (g α) ∩ Ioi 0 :=
    fun t ht => ⟨(g_pos α ht.1 ht.2).ne', ht.1⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, sub_zero]
  exact ENNReal.ofReal_pos.mpr Real.pi_pos

lemma S_eq (α : ℝ) {x : ℝ} (hx : 0 < x)
    (hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + α)) * Real.sin ((n : ℝ) * x) ^ 2)) :
    (∑' n : ℕ, (n : ℝ) ^ (-(1 + α)) * Real.sin ((n : ℝ) * x) ^ 2) / x ^ α =
      x * ∑' k : ℕ, g α ((k + 1) * x) := by
  rw [hsum.tsum_eq_zero_add]
  have h0 : ((0 : ℕ) : ℝ) ^ (-(1 + α)) * Real.sin (((0 : ℕ) : ℝ) * x) ^ 2 = 0 := by simp
  rw [h0, zero_add]
  have hterm : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(1 + α)) * Real.sin (((k + 1 : ℕ) : ℝ) * x) ^ 2 =
      x ^ (1 + α) * g α ((k + 1) * x) := by
    intro k
    unfold g
    push_cast
    rw [Real.mul_rpow (by positivity) hx.le]
    have hxx : x ^ (1 + α) * x ^ (-(1 + α)) = 1 := by
      rw [← Real.rpow_add hx]; simp
    calc ((k : ℝ) + 1) ^ (-(1 + α)) * Real.sin (((k : ℝ) + 1) * x) ^ 2
        = (x ^ (1 + α) * x ^ (-(1 + α))) *
            (((k : ℝ) + 1) ^ (-(1 + α)) * Real.sin (((k : ℝ) + 1) * x) ^ 2) := by
          rw [hxx, one_mul]
      _ = _ := by ring
  rw [tsum_congr hterm, tsum_mul_left]
  have hxa : x ^ (1 + α) = x * x ^ α := by rw [Real.rpow_add hx, Real.rpow_one]
  have hpos : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  rw [hxa]
  field_simp

end OMA.Mo125813

open OMA.Mo125813 Real Filter Topology MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_125813.main := by
  intro α hα hα2
  have hsum : ∀ x : ℝ, Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + α)) * Real.sin ((n : ℝ) * x) ^ 2) := by
    intro x
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (sq_nonneg _)) (fun n => ?_) (Real.summable_nat_rpow.mpr (show -(1 + α) < -1 by linarith))
    have hs : Real.sin ((n : ℝ) * x) ^ 2 ≤ 1 := by
      have := Real.sin_sq_add_cos_sq ((n : ℝ) * x)
      nlinarith [sq_nonneg (Real.cos ((n : ℝ) * x))]
    calc (n : ℝ) ^ (-(1 + α)) * Real.sin ((n : ℝ) * x) ^ 2 ≤ (n : ℝ) ^ (-(1 + α)) * 1 :=
          mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ = (n : ℝ) ^ (-(1 + α)) := mul_one _
  refine ⟨fun n => (n : ℝ) ^ (-(1 + α)), fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _,
    hsum, ∫ t in Ioi 0, g α t, (integral_g_pos α hα hα2).ne', ?_⟩
  set C := ∫ t in Ioi 0, g α t
  set K := (3 + α) * (∑' k : ℕ, ((k : ℝ) + 1) ^ (-α)) + 1 / (2 - α)
  have hK : ∀ x : ℝ, 0 < x →
      |(∑' n : ℕ, (n : ℝ) ^ (-(1 + α)) * Real.sin ((n : ℝ) * x) ^ 2) / x ^ α - C| ≤
        K * x ^ (2 - α) := by
    intro x hx
    rw [S_eq α hx (hsum x)]
    have h1 := tail_est α hα hα2 hx
    have h2 := head_est α hα hα2 hx
    have e : |x * (∑' k : ℕ, g α ((k + 1) * x)) - C| ≤
        |x * (∑' k : ℕ, g α ((k + 1) * x)) - ∫ t in Ioi x, g α t| +
          |(∫ t in Ioi x, g α t) - C| := abs_sub_le _ _ _
    rw [abs_sub_comm (∫ t in Ioi x, g α t) C] at e
    have hp : 0 < 2 - α := by linarith
    calc _ ≤ _ := e
      _ ≤ (3 + α) * x ^ (2 - α) * ∑' k : ℕ, ((k : ℝ) + 1) ^ (-α) + x ^ (2 - α) / (2 - α) :=
        add_le_add h1 h2
      _ = K * x ^ (2 - α) := by
        simp only [K]
        field_simp
  have hlim : Tendsto (fun x : ℝ => K * x ^ (2 - α)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun x : ℝ => x ^ (2 - α)) (𝓝 0) (𝓝 0) := by
      have := Real.continuousAt_rpow_const 0 (2 - α) (Or.inr (by linarith))
      have h0 : (0 : ℝ) ^ (2 - α) = 0 := Real.zero_rpow (by linarith)
      simpa [ContinuousAt, h0] using this
    simpa using (hc.mono_left nhdsWithin_le_nhds).const_mul K
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Real.norm_eq_abs]
  exact hK x hx
