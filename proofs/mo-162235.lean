import OMAStatements.S_mo_162235

open MeasureTheory Filter Set Topology
open scoped Interval
namespace ParsevalWork
noncomputable section

-- The sharp cutoff has a nonvanishing boundary term.
def P (s : ℝ) := s⁻¹ ^ 2 + Real.sin (s ^ 2) * s⁻¹ ^ 3
def Q (s : ℝ) := s ^ 2 + (2 * s) * Real.cos (s ^ 2)
def dP (s : ℝ) := -2 * s⁻¹ ^ 3 + 2 * Real.cos (s ^ 2) * s⁻¹ ^ 2 - 3 * Real.sin (s ^ 2) * s⁻¹ ^ 4
def dQ (s : ℝ) := 2 * s + 2 * Real.cos (s ^ 2) - 4 * s ^ 2 * Real.sin (s ^ 2)
def W (s : ℝ) := Real.sin (s ^ 2) * s⁻¹ + Real.sin (2 * s ^ 2) * s⁻¹ ^ 2 / 2
def dW (s : ℝ) := 2 * Real.cos (s ^ 2) - Real.sin (s ^ 2) * s⁻¹ ^ 2 + 2 * Real.cos (2 * s ^ 2) * s⁻¹ - Real.sin (2 * s ^ 2) * s⁻¹ ^ 3

theorem dP_eq {s : ℝ} (hs : s ≠ 0) : HasDerivAt P (dP s) s := by
  have h := (hasDerivAt_id s).inv hs
  have h' := (hasDerivAt_id s).pow 2
  convert (h.pow 2).add (h'.sin.mul (h.pow 3)) using 1 <;> try rfl
  simp only [dP, id_eq, Nat.cast_ofNat, Pi.pow_apply, Pi.inv_apply]
  ring_nf
  field_simp

theorem dQ_eq (s : ℝ) : HasDerivAt Q (dQ s) s := by
  have h := (hasDerivAt_id s).pow 2
  convert h.add (((hasDerivAt_id s).const_mul 2).mul h.cos) using 1 <;> try rfl
  simp [dQ]
  ring

theorem dW_eq {s : ℝ} (hs : s ≠ 0) : HasDerivAt W (dW s) s := by
  have h := (hasDerivAt_id s).inv hs
  have h' := (hasDerivAt_id s).pow 2
  convert (h'.sin.mul h).add (((h'.const_mul 2).sin.mul (h.pow 2)).div_const 2) using 1 <;> try rfl
  simp only [dW, id_eq, Nat.cast_ofNat, Pi.pow_apply, Pi.inv_apply]
  ring_nf
  field_simp
  ring

theorem P_bound {s : ℝ} (hs : 1 ≤ s) : ‖dP s‖ ≤ 7 * s⁻¹ ^ 2 := by
  have hp : 0 ≤ s⁻¹ := by positivity
  have hu : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  have h3 : s⁻¹ ^ 3 ≤ s⁻¹ ^ 2 := pow_le_pow_of_le_one hp hu (by omega)
  have h4 : s⁻¹ ^ 4 ≤ s⁻¹ ^ 2 := pow_le_pow_of_le_one hp hu (by omega)
  simp only [dP, Real.norm_eq_abs]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  simp only [abs_mul, abs_pow, abs_of_nonneg hp, show |(-2:ℝ)| = 2 by norm_num, show |(2:ℝ)| = 2 by norm_num, show |(3:ℝ)| = 3 by norm_num]
  nlinarith [mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (s^2)) (sq_nonneg s⁻¹), mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (s^2)) (pow_nonneg hp 4)]

theorem Q_bound {s : ℝ} (hs : 1 ≤ s) : ‖dQ s‖ ≤ 8 * s ^ 2 := by
  have hp : 0 ≤ s := by linarith
  simp only [dQ, Real.norm_eq_abs]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  simp only [abs_mul, abs_pow, abs_of_nonneg hp]
  norm_num
  nlinarith [Real.abs_cos_le_one (s^2), mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (s^2)) (sq_nonneg s), mul_le_mul_of_nonneg_right hs hp]

theorem osc_lim (n : ℕ) (hn : n ≠ 0) {v : ℝ → ℝ} (hv : ∀ s, ‖v s‖ ≤ 1) :
    Tendsto (fun s : ℝ => v s * s⁻¹ ^ n) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun s : ℝ => s⁻¹ ^ n)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ s⁻¹ ^ n)]
    exact mul_le_of_le_one_left (by positivity) (hv s)
  · simpa [hn] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow n

theorem p_limit : Tendsto P atTop (𝓝 0) := by
  have h := osc_lim 3 (by omega) (fun s => Real.abs_sin_le_one (s^2))
  have hi := (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  unfold P
  simpa using hi.add h

theorem w_limit : Tendsto W atTop (𝓝 0) := by
  have h := osc_lim 1 (by omega) (fun s => Real.abs_sin_le_one (s^2))
  have h' := osc_lim 2 (by omega) (fun s => Real.abs_sin_le_one (2*s^2))
  unfold W
  simpa using h.add (h'.div_const 2)

theorem pq_limit : Tendsto (fun s => P s * (Q s - Q 1)) atTop (𝓝 1) := by
  have h := osc_lim 1 (by omega) (fun s => Real.abs_sin_le_one (s^2))
  have h' := osc_lim 1 (by omega) (fun s => Real.abs_cos_le_one (s^2))
  have h1 : Tendsto (fun s : ℝ => 1 + Real.sin (s^2) * s⁻¹) atTop (𝓝 1) := by simpa using h.const_add 1
  have h2 : Tendsto (fun s : ℝ => 1 + 2 * (Real.cos (s^2) * s⁻¹)) atTop (𝓝 1) := by simpa using (h'.const_mul 2).const_add 1
  have hl := (h1.mul h2).sub (p_limit.mul_const (Q 1))
  simp only [mul_one, zero_mul, sub_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  unfold P Q
  field_simp

theorem inv_sq_int : IntegrableOn (fun s : ℝ => s⁻¹ ^ 2) (Ioi 1) := by
  simpa only [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast, inv_pow] using
    (integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1) (by norm_num) zero_lt_one)

theorem dp_int : IntegrableOn dP (Ioi 1) := by
  refine (inv_sq_int.const_mul 7).mono' (by unfold dP; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact P_bound hs.le

theorem rem_id {s : ℝ} (hs : s ≠ 0) :
    dP s * Q s - dW s =
      -(4 * Real.cos (s ^ 2) + 2 * Real.sin (s ^ 2)) * s⁻¹ ^ 2 +
      (-4 * Real.sin (s ^ 2) * Real.cos (s ^ 2)) * s⁻¹ ^ 3 := by
  unfold dP Q dW
  rw [Real.cos_two_mul, Real.sin_two_mul]
  field_simp
  ring

theorem rem_int : IntegrableOn (fun s => dP s * Q s - dW s) (Ioi 1) := by
  refine (inv_sq_int.const_mul 10).mono' (by unfold dP Q dW; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hi : 0 ≤ s⁻¹ := by positivity
  have hi3 : s⁻¹ ^ 3 ≤ s⁻¹ ^ 2 := pow_le_pow_of_le_one hi (inv_le_one_of_one_le₀ hs.le) (by omega)
  rw [rem_id hs0.ne', Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul, abs_neg, abs_pow, abs_of_nonneg hi]
  refine (add_le_add (mul_le_mul_of_nonneg_right (abs_add_le _ _) (sq_nonneg _)) le_rfl).trans ?_
  simp only [abs_mul, show |(2:ℝ)| = 2 by norm_num, show |(4:ℝ)| = 4 by norm_num]
  have hc := Real.abs_cos_le_one (s ^ 2)
  have ht := Real.abs_sin_le_one (s ^ 2)
  nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg s⁻¹), mul_le_mul_of_nonneg_right ht (sq_nonneg s⁻¹), mul_le_mul_of_nonneg_right (show |Real.sin (s^2)| * |Real.cos (s^2)| ≤ 1 by nlinarith [mul_le_mul_of_nonneg_left hc (abs_nonneg (Real.sin (s^2)))]) (pow_nonneg hi 3)]

theorem p_tail {s : ℝ} (hs : 1 ≤ s) : (∫ t in Ioi s, -dP t) = P s := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t ht => (dP_eq (ne_of_gt (zero_lt_one.trans_le (hs.trans ht)))).neg)
    (dp_int.neg.mono_set (Ioi_subset_Ioi hs)) p_limit.neg
  simpa using h

theorem core : ∃ L : ℝ,
    Tendsto (fun s : ℝ => ∫ t in 1..s, -dP t * (Q t - Q 1)) atTop (𝓝 L) ∧
    Tendsto (fun s : ℝ => ∫ t in 1..s, P t * dQ t) atTop (𝓝 (1+L)) := by
  let R := fun t => dP t * Q t - dW t
  let L := -(∫ t in Ioi 1, R t) - (0-W 1) + Q 1*(0-P 1)
  have hR := intervalIntegral_tendsto_integral_Ioi 1 rem_int tendsto_id
  have hW := w_limit.sub_const (W 1)
  have hP := (p_limit.sub_const (P 1)).const_mul (Q 1)
  have hL : Tendsto (fun s : ℝ => ∫ t in 1..s, -dP t * (Q t - Q 1)) atTop (𝓝 L) := by
    apply ((hR.neg.sub hW).add hP).congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
    have H : ∀ t ∈ uIcc (1:ℝ) s, t ≠ 0 := by rw [uIcc_of_le hs]; exact fun _ ht => (zero_lt_one.trans_le ht.1).ne'
    have iP : IntervalIntegrable dP volume 1 s := ContinuousOn.intervalIntegrable (by intro t ht; have := H t ht; unfold dP; fun_prop)
    have iW : IntervalIntegrable dW volume 1 s := ContinuousOn.intervalIntegrable (by intro t ht; have := H t ht; unfold dW; fun_prop)
    have iR : IntervalIntegrable R volume 1 s := ContinuousOn.intervalIntegrable (by intro t ht; have := H t ht; unfold R dP Q dW; fun_prop)
    have iN : IntervalIntegrable (fun t => -R t) volume 1 s := iR.neg
    have iM : IntervalIntegrable (fun t => Q 1 * dP t) volume 1 s := iP.const_mul _
    change -(∫ t in 1..s, R t) - (W s-W 1) + Q 1*(P s-P 1) = _
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => dW_eq (H t ht)) iW,
        ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => dP_eq (H t ht)) iP]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_sub iN iW,
      ← intervalIntegral.integral_add (iN.sub iW) iM]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp [R]
    ring
  refine ⟨L, hL, (pq_limit.add hL).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
  have H : ∀ t ∈ uIcc (1:ℝ) s, t ≠ 0 := by rw [uIcc_of_le hs]; exact fun _ ht => (zero_lt_one.trans_le ht.1).ne'
  have iD : IntervalIntegrable (fun t => dP t * (Q t - Q 1)) volume 1 s := ContinuousOn.intervalIntegrable (by intro t ht; have := H t ht; unfold dP Q; fun_prop)
  have iE : IntervalIntegrable (fun t => P t * dQ t) volume 1 s := ContinuousOn.intervalIntegrable (by intro t ht; have := H t ht; unfold P dQ; fun_prop)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => (dP_eq (H t ht)).mul ((dQ_eq t).sub_const (Q 1))) (iD.add iE)
  rw [intervalIntegral.integral_add iD iE] at h
  change (∫ t in 1..s, dP t * (Q t-Q 1)) + (∫ t in 1..s, P t * dQ t) = P s * (Q s-Q 1) - P 1*(Q 1-Q 1) at h
  rw [sub_self, mul_zero, sub_zero] at h
  change P s * (Q s-Q 1) + (∫ t in 1..s, -dP t * (Q t-Q 1)) = _
  rw [show (fun t => -dP t * (Q t - Q 1)) = fun t => -(dP t * (Q t - Q 1)) by funext t; ring, intervalIntegral.integral_neg]
  linarith

-- Transfer the two densities to disjoint positive half-intervals.
def x (s : ℝ) := Real.exp (-(s^3))
def y (s : ℝ) := Real.exp (s^3)
def u (t : ℝ) := (-Real.log t) ^ (3⁻¹ : ℝ)
def v (t : ℝ) := (Real.log t) ^ (3⁻¹ : ℝ)
def jac (t s : ℝ) := (3*s^2)*t

theorem dx (s : ℝ) : HasDerivAt x (-jac (x s) s) s := by
  convert (((hasDerivAt_id s).pow 3).neg.exp) using 1 <;> try rfl
  simp [jac, x, mul_comm]

theorem dy (s : ℝ) : HasDerivAt y (jac (y s) s) s := by
  convert (((hasDerivAt_id s).pow 3).exp) using 1 <;> try rfl
  simp [jac, y, mul_comm]

theorem xp (s : ℝ) : 0 < x s := Real.exp_pos _
theorem yp (s : ℝ) : 0 < y s := Real.exp_pos _
theorem x1 : x 1 < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
theorem y1 : 1 < y 1 := Real.one_lt_exp_iff.mpr (by norm_num)
theorem xanti : StrictAntiOn x (Ici 0) := by
  intro a ha b hb hab
  exact Real.exp_lt_exp.mpr (neg_lt_neg (pow_lt_pow_left₀ hab ha (by omega : 3 ≠ 0)))
theorem ymono : StrictMonoOn y (Ici 0) := by
  intro a ha b hb hab
  exact Real.exp_lt_exp.mpr (pow_lt_pow_left₀ hab ha (by omega : 3 ≠ 0))
theorem ux {s : ℝ} (hs : 0 ≤ s) : u (x s) = s := by
  unfold u x
  rw [Real.log_exp, neg_neg]
  exact Real.pow_rpow_inv_natCast hs (by omega : 3 ≠ 0)
theorem vy {s : ℝ} (hs : 0 ≤ s) : v (y s) = s := by
  unfold v y
  rw [Real.log_exp]
  exact Real.pow_rpow_inv_natCast hs (by omega : 3 ≠ 0)
theorem u_lim : Tendsto u (𝓝[>] 0) atTop :=
  (tendsto_rpow_atTop (by norm_num : 0 < (3⁻¹ : ℝ))).comp (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
theorem v_lim : Tendsto v atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : 0 < (3⁻¹ : ℝ))).comp Real.tendsto_log_atTop

theorem x_image {a : ℝ} (ha : 0 ≤ a) : x '' Ioi a = Ioo 0 (x a) := by
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨xp s, xanti ha (ha.trans hs.le) hs⟩
  · intro ht
    have hxa : x a ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pow_nonneg ha 3))
    have hu : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le (ht.2.le.trans hxa))
    have hx : x (u t) = t := by
      have he : ((-Real.log t) ^ (3⁻¹ : ℝ)) ^ (3 : ℕ) = -Real.log t := Real.rpow_inv_natCast_pow hu (by omega : 3 ≠ 0)
      unfold x u
      rw [he, neg_neg, Real.exp_log ht.1]
    refine ⟨u t, ?_, hx⟩
    change a < u t
    by_contra! h
    have hh := xanti.antitoneOn (show u t ∈ Ici 0 from Real.rpow_nonneg hu _) ha h
    rw [hx] at hh
    exact (not_le_of_gt ht.2) hh

theorem y_image {a : ℝ} (ha : 0 ≤ a) : y '' Ioi a = Ioi (y a) := by
  apply ContinuousOn.image_Ioi_of_strictMonoOn (by unfold y; fun_prop) (ymono.mono (Ici_subset_Ici.mpr ha))
  exact Real.tendsto_exp_atTop.comp (tendsto_pow_atTop (by omega : 3 ≠ 0))

theorem x_image' {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : x '' Ioo a b = Ioo (x b) (x a) :=
  ContinuousOn.image_Ioo_of_strictAntiOn hab (by unfold x; fun_prop) (xanti.mono (fun _ h => ha.trans h.1))
theorem y_image' {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : y '' Ioo a b = Ioo (y a) (y b) :=
  ContinuousOn.image_Ioo_of_strictMonoOn hab (by unfold y; fun_prop) (ymono.mono (fun _ h => ha.trans h.1))

theorem xform {S : Set ℝ} (hm : MeasurableSet S) (hS : S ⊆ Ici 0) (A : ℝ → ℝ) :
    (∫ w in x '' S, A w) = ∫ s in S, jac (x s) s * A (x s) := by
  rw [integral_image_eq_integral_abs_deriv_smul hm (fun s _ => (dx s).hasDerivWithinAt) (xanti.injOn.mono hS)]
  apply setIntegral_congr_fun hm
  intro s hs
  dsimp only
  rw [abs_neg, abs_of_nonneg (show 0 ≤ jac (x s) s from mul_nonneg (by positivity) (xp s).le), smul_eq_mul]

theorem yform {S : Set ℝ} (hm : MeasurableSet S) (hS : S ⊆ Ici 0) (A : ℝ → ℝ) :
    (∫ w in y '' S, A w) = ∫ s in S, jac (y s) s * A (y s) := by
  rw [integral_image_eq_integral_abs_deriv_smul hm (fun s _ => (dy s).hasDerivWithinAt) (ymono.injOn.mono hS)]
  apply setIntegral_congr_fun hm
  intro s hs
  dsimp only
  rw [abs_of_nonneg (show 0 ≤ jac (y s) s from mul_nonneg (by positivity) (yp s).le), smul_eq_mul]

def f (t : ℝ) := (Ioo 0 (x 1)).indicator (fun t => -dP (u t) / jac t (u t)) t
def g (t : ℝ) := (Ioi (y 1)).indicator (fun t => dQ (v t) / jac t (v t)) t

theorem fx {s : ℝ} (hs : 1 < s) : jac (x s) s * f (x s) = -dP s := by
  have h : 0 < s := zero_lt_one.trans hs
  unfold f
  rw [indicator_of_mem (show x s ∈ Ioo 0 (x 1) from ⟨xp s, xanti (mem_Ici.mpr zero_le_one) h.le hs⟩), ux h.le, mul_div_cancel₀]
  exact ne_of_gt (mul_pos (by positivity : 0 < 3*s^2) (xp s))

theorem gy {s : ℝ} (hs : 1 < s) : jac (y s) s * g (y s) = dQ s := by
  have h : 0 < s := zero_lt_one.trans hs
  unfold g
  rw [indicator_of_mem (show y s ∈ Ioi (y 1) from ymono (mem_Ici.mpr zero_le_one) h.le hs), vy h.le, mul_div_cancel₀]
  exact ne_of_gt (mul_pos (by positivity : 0 < 3*s^2) (yp s))

theorem fz {t : ℝ} (ht : t ∉ Ioo 0 (x 1)) : f t = 0 := indicator_of_notMem ht _
theorem gz {t : ℝ} (ht : t ≤ y 1) : g t = 0 := indicator_of_notMem (not_lt.mpr ht) _
theorem f0 (t : ℝ) (ht : t ≤ 0) : f t = 0 := fz (fun h => (not_lt.mpr ht) h.1)
theorem g0 (t : ℝ) (ht : t ≤ 0) : g t = 0 := gz (ht.trans (yp 1).le)
theorem fm : Measurable f := by
  unfold f
  apply Measurable.indicator _ measurableSet_Ioo
  unfold dP u jac
  fun_prop
theorem gm : Measurable g := by
  unfold g
  apply Measurable.indicator _ measurableSet_Ioi
  unfold dQ v jac
  fun_prop

theorem fInt : Integrable f := by
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Ioo 0 (x 1)) ?_ (fun _ ht => fz ht)
  rw [← x_image zero_le_one, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi (fun s _ => (dx s).hasDerivWithinAt) (xanti.injOn.mono (Ioi_subset_Ici_iff.mpr zero_le_one))]
  refine dp_int.neg.congr_fun (fun s hs => ?_) measurableSet_Ioi
  rw [abs_neg, abs_of_nonneg (show 0 ≤ jac (x s) s from mul_nonneg (by positivity) (xp s).le), smul_eq_mul, fx hs]
  rfl

theorem gBound {t : ℝ} (ht : 0 < t) : ‖g t‖ ≤ 3 / t := by
  by_cases hh : t ∈ Ioi (y 1)
  · rw [← y_image zero_le_one] at hh
    obtain ⟨s, hs, rfl⟩ := hh
    have h : 0 < s := zero_lt_one.trans hs
    have hj : 0 < jac (y s) s := mul_pos (by positivity) (yp s)
    have he := congrArg norm (gy hs)
    rw [norm_mul, Real.norm_of_nonneg hj.le] at he
    apply (le_div_iff₀ (yp s)).2
    have hl := Q_bound hs.le
    rw [← he, jac] at hl
    nlinarith
  · simp only [g, indicator_of_notMem hh, norm_zero]
    positivity

theorem gBd (t : ℝ) : ‖g t‖ ≤ 3 := by
  by_cases ht : t ≤ y 1
  · simp [gz ht]
  · exact (gBound ((yp 1).trans (lt_of_not_ge ht))).trans ((div_le_iff₀ ((yp 1).trans (lt_of_not_ge ht))).2 (by linarith [y1, lt_of_not_ge ht]))

theorem gLoc : LocallyIntegrable g := by
  rw [locallyIntegrable_iff]
  intro k hk
  exact (integrableOn_const (C := (3:ℝ)) (hs := (hk.measure_lt_top (μ := volume)).ne)).mono' gm.aestronglyMeasurable (ae_of_all _ gBd)

theorem gInterval (a b : ℝ) : IntervalIntegrable g volume a b := by
  apply (intervalIntegrable_iff' (by finiteness)).2
  exact gLoc.integrableOn_isCompact isCompact_uIcc

-- The difference of the two kernels has an absolute Fubini bound.
def cap (z : ℝ) := (Ioo (0:ℝ) 1).indicator (fun _ => (1:ℝ)) z + (Ioi (0:ℝ)).indicator (fun z => Real.exp (-z)) z
def step (z : ℝ) : ℝ := if z < 1 then 1 else 0
def err (z : ℝ) := Real.exp (-z) - step z

theorem cap_int : Integrable cap := by
  apply Integrable.add
  · exact (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (hs := by simp))
  · exact (integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_exp_neg_Ioi 0)

theorem cap_nn (z : ℝ) : 0 ≤ cap z := add_nonneg (indicator_nonneg (by intros; norm_num) _) (indicator_nonneg (fun z _ => (Real.exp_pos _).le) _)

theorem err_meas : Measurable err := by
  have hs : Measurable step := measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const
  unfold err
  fun_prop

theorem err_bd {z : ℝ} (hz : 0 < z) : ‖err z‖ ≤ z * cap z := by
  simp only [err, cap, indicator_of_mem (show z ∈ Ioi 0 from hz), Real.norm_eq_abs]
  by_cases h : z < 1
  · rw [step, if_pos h, indicator_of_mem (show z ∈ Ioo 0 1 from ⟨hz,h⟩), abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
    nlinarith [Real.add_one_le_exp (-z), mul_nonneg hz.le (Real.exp_pos (-z)).le]
  · rw [step, if_neg h, indicator_of_notMem (show z ∉ Ioo 0 1 from fun hz' => h hz'.2), sub_zero, zero_add, abs_of_pos (Real.exp_pos _)]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (le_of_not_gt h)

def E (a b : ℝ) := g b * err (a*b)

theorem E_meas : Measurable (Function.uncurry E) := by
  unfold Function.uncurry E
  have := err_meas
  have := gm
  fun_prop

theorem E_bd {a : ℝ} (ha : 0 < a) (b : ℝ) : ‖E a b‖ ≤ 3 * (a * cap (a*b)) := by
  by_cases hb : 0 < b
  · rw [E, norm_mul]
    calc
      _ ≤ (3/b) * ((a*b)*cap (a*b)) := mul_le_mul (gBound hb) (err_bd (mul_pos ha hb)) (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  · rw [E, g0 b (le_of_not_gt hb), zero_mul, norm_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg ha.le (cap_nn _))

theorem E_row {a : ℝ} (ha : 0 < a) : Integrable (E a) ∧ (∫ b, ‖E a b‖) ≤ 3 * ∫ z, cap z := by
  have hi := (((integrable_comp_mul_left_iff cap ha.ne').2 cap_int).const_mul a).const_mul (3:ℝ)
  have hm : AEStronglyMeasurable (E a) volume := (E_meas.comp (by fun_prop : Measurable (fun b : ℝ => (a,b)))).aestronglyMeasurable
  have hI := hi.mono' hm (ae_of_all _ (E_bd ha))
  refine ⟨hI, (integral_mono hI.norm hi (E_bd ha)).trans_eq ?_⟩
  simp only [integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul, abs_of_pos (inv_pos.mpr ha), ← mul_assoc a a⁻¹, mul_inv_cancel₀ ha.ne', one_mul]

def C (a b : ℝ) := f a * E a b

theorem C_int : Integrable (Function.uncurry C) (volume.prod volume) := by
  have hm : Measurable (Function.uncurry C) := (fm.comp measurable_fst).mul E_meas
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  refine ⟨ae_of_all _ (fun a => ?_), ?_⟩
  · change Integrable (fun b => f a * E a b)
    by_cases ha : 0 < a
    · exact (E_row ha).1.const_mul _
    · simp [f0 a (le_of_not_gt ha)]
  · have hM : AEStronglyMeasurable (fun a => ∫ b, ‖C a b‖) volume := hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    refine (fInt.norm.mul_const (3 * ∫ z, cap z)).mono' hM (ae_of_all _ (fun a => ?_))
    change ‖∫ b, ‖C a b‖‖ ≤ ‖f a‖ * _
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    by_cases ha : 0 < a
    · simp only [C, norm_mul, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (E_row ha).2 (norm_nonneg _)
    · simp [C, f0 a (le_of_not_gt ha)]

def CF (a : ℝ) := ∫ b, C a b
def CG (b : ℝ) := ∫ a, C a b

theorem xy (s : ℝ) : x s * y s = 1 := by rw [x, y, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem row_eq (s : ℝ) : (fun b => g b * step (x s*b)) = (Ioo (y 1) (y s)).indicator g := by
  funext b
  have ht : x s*b < 1 ↔ b < y s := by rw [← xy s, mul_lt_mul_iff_of_pos_left (xp s)]
  by_cases hb : y 1 < b
  · by_cases h : b < y s
    · simp [step, ht, h, indicator_of_mem (show b ∈ Ioo (y 1) (y s) from ⟨hb,h⟩)]
    · simp [step, ht, h]
  · simp [gz (le_of_not_gt hb), indicator_of_notMem (show b ∉ Ioo (y 1) (y s) from fun h => hb h.1)]

theorem col_eq (s : ℝ) : (fun a => f a * step (a*y s)) = (Ioo 0 (x s)).indicator f := by
  funext a
  have ht : a*y s < 1 ↔ a < x s := by rw [← xy s, mul_lt_mul_iff_of_pos_right (yp s)]
  by_cases ha : 0 < a
  · by_cases h : a < x s
    · simp [step, ht, h, indicator_of_mem (show a ∈ Ioo 0 (x s) from ⟨ha,h⟩)]
    · simp [step, ht, h]
  · simp [f0 a (le_of_not_gt ha), indicator_of_notMem (show a ∉ Ioo 0 (x s) from fun h => ha h.1)]

theorem row_eval {s : ℝ} (hs : 1 < s) : (∫ b, g b * step (x s*b)) = Q s - Q 1 := by
  rw [row_eq, integral_indicator measurableSet_Ioo, ← y_image' zero_le_one hs.le,
    yform measurableSet_Ioo (fun _ ht => mem_Ici.mpr (zero_le_one.trans ht.1.le))]
  calc
    _ = ∫ t in Ioo 1 s, dQ t := setIntegral_congr_fun measurableSet_Ioo (fun _ ht => gy ht.1)
    _ = Q s - Q 1 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dQ_eq t) ((show Continuous dQ by unfold dQ; fun_prop).intervalIntegrable _ _)

theorem col_eval {s : ℝ} (hs : 1 < s) : (∫ a, f a * step (a*y s)) = P s := by
  rw [col_eq, integral_indicator measurableSet_Ioo, ← x_image (zero_lt_one.trans hs).le,
    xform measurableSet_Ioi (fun _ ht => mem_Ici.mpr ((zero_lt_one.trans hs).le.trans ht.le)), ← p_tail hs.le]
  exact setIntegral_congr_fun measurableSet_Ioi (fun _ ht => fx (hs.trans ht))

def SF (a : ℝ) := f a * (Q (u a) - Q 1)
def SG (b : ℝ) := g b * P (max 1 (v b))

theorem sF_int (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable SF volume a b := by
  apply fInt.intervalIntegrable.mul_continuousOn
  rw [uIcc_of_le hab]
  intro t ht
  have h0 : t ≠ 0 := (ha.trans_le ht.1).ne'
  have h : -Real.log t ≠ 0 ∨ 0 ≤ (3⁻¹ : ℝ) := Or.inr (by norm_num)
  unfold Q u
  fun_prop

theorem sG_int (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable SG volume a b := by
  apply (gInterval a b).mul_continuousOn
  rw [uIcc_of_le hab]
  intro t ht
  have h0 : t ≠ 0 := (ha.trans_le ht.1).ne'
  have h : Real.log t ≠ 0 ∨ 0 ≤ (3⁻¹ : ℝ) := Or.inr (by norm_num)
  have hm : max 1 (v t) ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
  unfold P v at *
  fun_prop

theorem interval_x {s : ℝ} (hs : 1 < s) :
    (∫ a in x s..1, SF a) = ∫ t in 1..s, -dP t * (Q t - Q 1) := by
  have hx : x s < x 1 := xanti (mem_Ici.mpr zero_le_one) (mem_Ici.mpr (zero_lt_one.trans hs).le) hs
  rw [intervalIntegral.integral_of_le (hx.trans x1).le, integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hs.le, integral_Ioc_eq_integral_Ioo]
  calc
    _ = ∫ a in Ioo (x s) (x 1), SF a := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo (Ioo_subset_Ioo_right x1.le)
      intro a ha
      simp only [SF, fz (fun h => ha.2 ⟨ha.1.1,h.2⟩), zero_mul]
    _ = _ := by
      rw [← x_image' zero_le_one hs.le, xform measurableSet_Ioo (fun _ ht => mem_Ici.mpr (zero_le_one.trans ht.1.le))]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      have h : 1 < t := ht.1
      dsimp only [SF]
      rw [ux (zero_lt_one.trans h).le, ← mul_assoc, fx h]

theorem interval_y {s : ℝ} (hs : 1 < s) :
    (∫ b in 1..y s, SG b) = ∫ t in 1..s, P t * dQ t := by
  have hy : y 1 < y s := ymono (mem_Ici.mpr zero_le_one) (mem_Ici.mpr (zero_lt_one.trans hs).le) hs
  rw [intervalIntegral.integral_of_le (y1.trans hy).le, integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hs.le, integral_Ioc_eq_integral_Ioo]
  calc
    _ = ∫ b in Ioo (y 1) (y s), SG b := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo (Ioo_subset_Ioo_left y1.le)
      intro b hb
      have hb' : b ≤ y 1 := le_of_not_gt (fun hh => hb.2 ⟨hh,hb.1.2⟩)
      simp [SG, gz hb']
    _ = _ := by
      rw [← y_image' zero_le_one hs.le, yform measurableSet_Ioo (fun _ ht => mem_Ici.mpr (zero_le_one.trans ht.1.le))]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      have h : 1 < t := ht.1
      dsimp only [SG]
      rw [vy (zero_lt_one.trans h).le, max_eq_right h.le, ← mul_assoc, gy h, mul_comm]

theorem sharp_lim {L : ℝ}
    (hl : Tendsto (fun s : ℝ => ∫ t in 1..s, -dP t * (Q t-Q 1)) atTop (𝓝 L))
    (hr : Tendsto (fun s : ℝ => ∫ t in 1..s, P t * dQ t) atTop (𝓝 (1+L))) :
    Tendsto (fun a : ℝ => ∫ t in a..1, SF t) (𝓝[>] 0) (𝓝 L) ∧
    Tendsto (fun b : ℝ => ∫ t in 1..b, SG t) atTop (𝓝 (1+L)) := by
  constructor
  · apply (hl.comp u_lim).congr'
    have hh : ∀ᶠ a in 𝓝[>] (0:ℝ), a < x 1 := eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (xp 1))
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0), hh] with a ha ha'
    have ha'' : a ∈ x '' Ioi 1 := by rw [x_image zero_le_one]; exact ⟨ha,ha'⟩
    obtain ⟨s, hs, rfl⟩ := ha''
    change (∫ t in 1..u (x s), -dP t * (Q t-Q 1)) = _
    rw [ux (zero_lt_one.trans hs).le, interval_x hs]
  · apply (hr.comp v_lim).congr'
    filter_upwards [eventually_gt_atTop (y 1)] with b hb
    have hb' : b ∈ y '' Ioi 1 := by rw [y_image zero_le_one]; exact hb
    obtain ⟨s, hs, rfl⟩ := hb'
    change (∫ t in 1..v (y s), P t * dQ t) = _
    rw [vy (zero_lt_one.trans hs).le, interval_y hs]

open OMA.S_mo_162235

abbrev cuts : Filter (ℝ × ℝ) := (𝓝[>] (0 : ℝ)) ×ˢ atTop

theorem cuts_left : Tendsto Prod.fst cuts (𝓝[>] (0 : ℝ)) := tendsto_fst
theorem cuts_right : Tendsto Prod.snd cuts atTop := tendsto_snd

theorem ends : ∀ᶠ ab in cuts, 0 < ab.1 ∧ ab.1 < 1 ∧ 1 < ab.2 := by
  have hl : Tendsto Prod.fst cuts (𝓝 (0 : ℝ)) := cuts_left.mono_right nhdsWithin_le_nhds
  filter_upwards [cuts_left.eventually self_mem_nhdsWithin, hl.eventually_lt_const zero_lt_one,
    cuts_right.eventually (eventually_gt_atTop (1 : ℝ))] with ab ha hb hc
  exact ⟨ha,hb,hc⟩

theorem cut_limit {k : ℝ → ℝ} {A B : ℝ}
    (hi : ∀ a b, 0 < a → a ≤ b → IntervalIntegrable k volume a b)
    (ha : Tendsto (fun a : ℝ => ∫ t in a..1, k t) (𝓝[>] 0) (𝓝 A))
    (hb : Tendsto (fun b : ℝ => ∫ t in 1..b, k t) atTop (𝓝 B)) :
    Tendsto (fun ab : ℝ × ℝ => ∫ t in ab.1..ab.2, k t) cuts (𝓝 (A+B)) := by
  apply ((ha.comp cuts_left).add (hb.comp cuts_right)).congr'
  filter_upwards [ends] with ab hab
  exact intervalIntegral.integral_add_adjacent_intervals (hi _ _ hab.1 hab.2.1.le) (hi _ _ zero_lt_one hab.2.2.le)

theorem integrable_cut {k : ℝ → ℝ} (hi : Integrable k) (h0 : ∀ t ≤ 0, k t = 0) :
    Tendsto (fun ab : ℝ × ℝ => ∫ t in ab.1..ab.2, k t) cuts (𝓝 (∫ t, k t)) := by
  have h := intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn cuts_right
  have he : (∫ t in Ioi (0 : ℝ), k t) = ∫ t, k t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => h0 t (le_of_not_gt ht))
  rw [he] at h
  have hc := (intervalIntegral.continuous_primitive (fun a b => hi.intervalIntegrable (a := a) (b := b)) 0).continuousAt.tendsto.comp (cuts_left.mono_right nhdsWithin_le_nhds)
  simp only [intervalIntegral.integral_same] at hc
  have hs := h.sub hc
  rw [sub_zero] at hs
  apply hs.congr
  intro ab
  change (∫ t in 0..ab.2, k t) - (∫ t in 0..ab.1, k t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable (a := 0) (b := ab.1)) (hi.intervalIntegrable (b := ab.2))]
  ring

theorem cut_assemble {k c : ℝ → ℝ} {w : ℝ → ℂ} {A : ℝ}
    (hi : ∀ a b, 0 < a → a ≤ b → IntervalIntegrable k volume a b)
    (hk : Tendsto (fun ab : ℝ × ℝ => ∫ t in ab.1..ab.2, k t) cuts (𝓝 A))
    (hc : Integrable c) (h0 : ∀ t ≤ 0, c t = 0)
    (hw : ∀ t > 0, w t = ((k t + c t : ℝ) : ℂ)) :
    HasImproperIntegral w ((A + ∫ t, c t : ℝ) : ℂ) := by
  unfold HasImproperIntegral
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp (hk.add (integrable_cut hc h0))).congr'
  filter_upwards [ends] with ab hab
  change ((↑((∫ t in ab.1..ab.2, k t) + ∫ t in ab.1..ab.2, c t)) : ℂ) = _
  have hl := hab.2.1.le.trans hab.2.2.le
  rw [← intervalIntegral.integral_add (hi _ _ hab.1 hl) hc.intervalIntegrable, ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hl]
  exact fun t ht => (hw t (hab.1.trans_le ht.1)).symm

def lap (f : ℝ → ℝ) (z : ℂ) : ℂ := ∫ t in Ioi 0, (f t : ℂ) * Complex.exp (-(z * t))
def rl (f : ℝ → ℝ) (a : ℝ) : ℝ := ∫ t, f t * Real.exp (-(a*t))

theorem lap_realeq {f : ℝ → ℝ} (hf : ∀ t ≤ 0, f t = 0) (a : ℝ) : lap f a = (rl f a : ℂ) := by
  unfold lap rl
  simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, integral_complex_ofReal]
  congr 1
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by rw [hf t (le_of_not_gt ht), zero_mul])

theorem has_lap {f : ℝ → ℝ} (h : LocallyIntegrable f)
    (hi : ∀ z : ℂ, 0 < z.re → IntegrableOn (fun t : ℝ => (f t : ℂ) * Complex.exp (-(z*t))) (Ioi 0)) :
    HasLaplace (fun t => (f t : ℂ)) (lap f) := by
  refine ⟨?_, fun z hz => ?_⟩
  · apply LocallyIntegrable.locallyIntegrableOn
    rw [locallyIntegrable_iff]
    exact fun k hk => (h.integrableOn_isCompact hk).ofReal
  · simpa only [id_eq, lap, neg_mul] using intervalIntegral_tendsto_integral_Ioi 0 (hi z hz) tendsto_id

theorem exp_f_int (z : ℂ) (hz : 0 < z.re) : IntegrableOn (fun t : ℝ => (f t : ℂ) * Complex.exp (-(z*t))) (Ioi 0) := by
  have := fm
  refine fInt.norm.integrableOn.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with t ht
  rw [norm_mul, Complex.norm_real, Complex.norm_exp]
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply Real.exp_le_one_iff.mpr
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact neg_nonpos.mpr (mul_nonneg hz.le ht.le)

theorem exp_g_int (z : ℂ) (hz : 0 < z.re) : IntegrableOn (fun t : ℝ => (g t : ℂ) * Complex.exp (-(z*t))) (Ioi 0) := by
  have := gm
  have h := (integrableOn_exp_mul_complex_Ioi (a := -z) (by simpa) 0).norm.const_mul (3:ℝ)
  refine h.mono' (by fun_prop) (ae_of_all _ fun t => ?_)
  simp only [norm_mul, Complex.norm_real, neg_mul]
  gcongr
  exact gBd t

theorem rl_int {h : ℝ → ℝ} (h0 : ∀ t ≤ 0, h t = 0) {a : ℝ}
    (hi : IntegrableOn (fun t : ℝ => (h t : ℂ) * Complex.exp (-((a:ℂ)*t))) (Ioi 0)) : Integrable (fun t => h t * Real.exp (-(a*t))) := by
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Ioi (0:ℝ)) ?_ (fun t ht => by rw [h0 t (le_of_not_gt ht), zero_mul])
  simpa only [IntegrableOn, ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Function.comp_apply, Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.integrable_comp hi

theorem row_lap {s : ℝ} (hs : 1 < s) : rl g (x s) = Q s - Q 1 + ∫ b, E (x s) b := by
  have hS : Integrable (fun b => g b * step (x s*b)) := by
    rw [row_eq, integrable_indicator_iff measurableSet_Ioo]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ((ymono.monotoneOn (mem_Ici.mpr zero_le_one) (mem_Ici.mpr (zero_lt_one.trans hs).le)) hs.le)).1 (gInterval _ _)
  rw [← row_eval hs, ← integral_add hS (E_row (xp s)).1]
  apply integral_congr_ae
  exact ae_of_all _ (fun b => by unfold E err; ring)

theorem row_split {a : ℝ} (ha : 0 < a) : f a * rl g a = SF a + CF a := by
  by_cases hh : a ∈ Ioo 0 (x 1)
  · rw [← x_image zero_le_one] at hh
    obtain ⟨s, hs, rfl⟩ := hh
    rw [row_lap hs, SF, ux (zero_lt_one.trans hs).le]
    simp only [CF, C, integral_const_mul, mul_add]
  · simp [SF, CF, C, fz hh]

theorem col_split {b : ℝ} (hb : 0 < b) : g b * rl f b = SG b + CG b := by
  by_cases hh : b ∈ Ioi (y 1)
  · rw [← y_image zero_le_one] at hh
    obtain ⟨s, hs, rfl⟩ := hh
    have hS : Integrable (fun a => f a * step (a*y s)) := by
      rw [col_eq, integrable_indicator_iff measurableSet_Ioo]
      exact fInt.integrableOn
    have hL := rl_int f0 (exp_f_int (y s) (by simpa using yp s))
    have hE : Integrable (fun a => f a * err (a*y s)) := by
      apply (hL.sub hS).congr
      exact ae_of_all _ (fun a => by dsimp [err]; rw [mul_comm (y s) a]; ring)
    have he : rl f (y s) = P s + ∫ a, f a * err (a*y s) := by
      rw [← col_eval hs, ← integral_add hS hE]
      apply integral_congr_ae
      exact ae_of_all _ (fun a => by dsimp [rl, err]; rw [mul_comm (y s) a]; ring)
    rw [he, SG, vy (zero_lt_one.trans hs).le, max_eq_right hs.le, mul_add, CG, ← integral_const_mul]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ (fun a => by unfold C E; ring)
  · simp [SG, CG, C, E, gz (le_of_not_gt hh)]

end
end ParsevalWork

open ParsevalWork in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_162235.main) := by
  intro h
  obtain ⟨L, hL, hR⟩ := core
  obtain ⟨hl,hr⟩ := sharp_lim hL hR
  have hzF : Tendsto (fun b : ℝ => ∫ t in 1..b, SF t) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with b hb
    symm
    calc
      _ = ∫ _ in (1:ℝ)..b, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hb]
        exact fun t ht => by simp [SF, fz (fun hh => (not_lt_of_ge (x1.le.trans ht.1)) hh.2)]
      _ = _ := by simp
  have hzG : Tendsto (fun a : ℝ => ∫ t in a..1, SG t) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ)<1 from zero_lt_one))] with a ha
    symm
    calc
      _ = ∫ _ in a..(1:ℝ), (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le ha.le]
        exact fun t ht => by simp [SG, gz (ht.2.trans y1.le)]
      _ = _ := by simp
  have hf := cut_assemble sF_int (cut_limit sF_int hl hzF) (c := CF) C_int.integral_prod_left
    (fun t ht => by simp [CF,C,f0 t ht]) (w := fun t => (f t : ℂ) * lap g (t : ℂ))
    (fun t ht => by rw [lap_realeq g0, ← Complex.ofReal_mul, row_split ht])
  have hg := cut_assemble sG_int (cut_limit sG_int hzG hr) (c := CG) C_int.integral_prod_right
    (fun t ht => by simp [CG,C,E,g0 t ht]) (w := fun t => (g t : ℂ) * lap f (t : ℂ))
    (fun t ht => by rw [lap_realeq f0, ← Complex.ofReal_mul, col_split ht])
  have he := h (fun t => (f t : ℂ)) (fun t => (g t : ℂ)) (lap f) (lap g)
    (has_lap fInt.locallyIntegrable exp_f_int) (has_lap gLoc exp_g_int) _ _ hf hg
  have hswap : (∫ t, CF t) = ∫ t, CG t := integral_integral_swap C_int
  have hh := congrArg Complex.re he
  simp only [Complex.ofReal_re] at hh
  linarith
