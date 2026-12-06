import OMAStatements.S_mo_313176
import Mathlib

open Filter Topology

namespace P313176

noncomputable def E : ℝ := Real.exp 1
noncomputable def B : ℝ := 3 / (2 * E)
noncomputable def Lf (t : ℝ) : ℝ := 1 + B - B * Real.exp (E - t)
noncomputable def Rf (t : ℝ) : ℝ := Real.log t * Real.sqrt (Real.log t)
noncomputable def f (t : ℝ) : ℝ := if t ≤ E then Lf t else Rf t
noncomputable def d (t : ℝ) : ℝ :=
  if t ≤ E then B * Real.exp (E - t) else 3 / 2 * Real.sqrt (Real.log t) / t

lemma E_pos : 0 < E := Real.exp_pos 1
lemma B_pos : 0 < B := by unfold B; have := E_pos; positivity
lemma log_E : Real.log E = 1 := Real.log_exp 1
lemma one_lt_E : 1 < E := by
  unfold E; have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num); linarith

lemma Lf_deriv (t : ℝ) : HasDerivAt Lf (B * Real.exp (E - t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => E - t) (-1) t := by
    exact (hasDerivAt_id' t).const_sub E
  have h2 := (h1.exp).const_mul B
  have h3 := h2.const_sub (1 + B)
  show HasDerivAt (fun t => 1 + B - B * Real.exp (E - t)) _ t
  exact h3.congr_deriv (by ring)

lemma Rf_deriv (t : ℝ) (ht : 1 < t) :
    HasDerivAt Rf (3 / 2 * Real.sqrt (Real.log t) / t) t := by
  have ht0 : 0 < t := by linarith
  have hl : 0 < Real.log t := Real.log_pos ht
  have hlog := Real.hasDerivAt_log ht0.ne'
  have hs := hlog.sqrt hl.ne'
  have hp := hlog.mul hs
  unfold Rf
  refine hp.congr_deriv ?_
  have hsq : Real.sqrt (Real.log t) * Real.sqrt (Real.log t) = Real.log t :=
    Real.mul_self_sqrt hl.le
  have hspos : 0 < Real.sqrt (Real.log t) := Real.sqrt_pos.2 hl
  field_simp
  nlinarith [hsq]

lemma f_eq_Rf (t : ℝ) (ht : E ≤ t) : f t = Rf t := by
  unfold f
  split_ifs with h
  · have : t = E := le_antisymm h ht
    subst this
    unfold Lf Rf
    rw [log_E, Real.sqrt_one]
    simp
  · rfl

lemma f_eq_Lf (t : ℝ) (ht : t ≤ E) : f t = Lf t := by
  unfold f; rw [if_pos ht]

lemma f_deriv (t : ℝ) : HasDerivAt f (d t) t := by
  rcases lt_trichotomy t E with h | h | h
  · have hd : d t = B * Real.exp (E - t) := by unfold d; rw [if_pos h.le]
    rw [hd]
    refine (Lf_deriv t).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    exact f_eq_Lf y (le_of_lt hy)
  · subst h
    have hd : d E = B * Real.exp (E - E) := by unfold d; rw [if_pos le_rfl]
    rw [hd]
    have hL : HasDerivWithinAt f (B * Real.exp (E - E)) (Set.Iic E) E :=
      (Lf_deriv E).hasDerivWithinAt.congr (fun y hy => f_eq_Lf y hy) (f_eq_Lf E le_rfl)
    have hR0 := Rf_deriv E one_lt_E
    have hval : 3 / 2 * Real.sqrt (Real.log E) / E = B * Real.exp (E - E) := by
      rw [log_E, Real.sqrt_one, sub_self, Real.exp_zero]
      unfold B; ring
    rw [hval] at hR0
    have hR : HasDerivWithinAt f (B * Real.exp (E - E)) (Set.Ici E) E :=
      hR0.hasDerivWithinAt.congr (fun y hy => f_eq_Rf y hy) (f_eq_Rf E le_rfl)
    have := hL.union hR
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
    exact this
  · have hd : d t = 3 / 2 * Real.sqrt (Real.log t) / t := by
      unfold d; rw [if_neg (not_le.2 h)]
    rw [hd]
    refine (Rf_deriv t (lt_trans one_lt_E h)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact f_eq_Rf y (le_of_lt hy)

lemma deriv_f : deriv f = d := funext fun t => (f_deriv t).deriv

lemma f_diff : Differentiable ℝ f := fun t => (f_deriv t).differentiableAt
lemma f_cont : Continuous f := f_diff.continuous

lemma d_pos (t : ℝ) : 0 < d t := by
  unfold d
  split_ifs with h
  · exact mul_pos B_pos (Real.exp_pos _)
  · have ht : 1 < t := lt_trans one_lt_E (not_le.1 h)
    have hl : 0 < Real.log t := Real.log_pos ht
    have := Real.sqrt_pos.2 hl
    have : 0 < t := by linarith
    positivity

lemma g_anti (t1 t2 : ℝ) (h1 : E ≤ t1) (h12 : t1 < t2) :
    Real.sqrt (Real.log t2) / t2 < Real.sqrt (Real.log t1) / t1 := by
  have ht1 : 0 < t1 := lt_of_lt_of_le E_pos h1
  have ht2 : 0 < t2 := by linarith
  have hl1 : 1 ≤ Real.log t1 := by
    rw [← log_E]; exact Real.log_le_log E_pos h1
  set r := t2 / t1 with hr
  have hr1 : 1 < r := by rw [hr, lt_div_iff₀ ht1]; linarith
  have hlogr : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlt2 : Real.log t2 = Real.log t1 + Real.log r := by
    rw [hr, Real.log_div ht2.ne' ht1.ne']; ring
  have hl2 : 0 ≤ Real.log t2 := by
    rw [hlt2]; have := Real.log_nonneg hr1.le; linarith
  have hkey : Real.log t2 * t1 ^ 2 < Real.log t1 * t2 ^ 2 := by
    have ht2e : t2 = r * t1 := by rw [hr]; field_simp
    rw [hlt2, ht2e]
    have : Real.log r < (r ^ 2 - 1) * Real.log t1 := by
      have : r - 1 < r ^ 2 - 1 := by nlinarith
      nlinarith
    have ht1sq : 0 < t1 ^ 2 := by positivity
    nlinarith
  have hsq : (Real.sqrt (Real.log t2) / t2) ^ 2 < (Real.sqrt (Real.log t1) / t1) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith),
      div_lt_div_iff₀ (by positivity) (by positivity)]
    exact hkey
  have hnn : 0 ≤ Real.sqrt (Real.log t1) / t1 := by positivity
  exact lt_of_pow_lt_pow_left₀ 2 hnn hsq

lemma d_anti : StrictAnti d := by
  intro t1 t2 h12
  by_cases h2 : t2 ≤ E
  · have h1 : t1 ≤ E := le_trans h12.le h2
    unfold d
    rw [if_pos h1, if_pos h2]
    apply mul_lt_mul_of_pos_left _ B_pos
    exact Real.exp_lt_exp.2 (by linarith)
  · push Not at h2
    have hd2 : d t2 = 3 / 2 * Real.sqrt (Real.log t2) / t2 := by unfold d; rw [if_neg (not_le.2 h2)]
    by_cases h1 : t1 ≤ E
    · have hd1 : d t1 = B * Real.exp (E - t1) := by unfold d; rw [if_pos h1]
      rw [hd1, hd2]
      have hg := g_anti E t2 le_rfl h2
      rw [log_E, Real.sqrt_one] at hg
      have he : 1 ≤ Real.exp (E - t1) := Real.one_le_exp (by linarith)
      have : 3 / 2 * Real.sqrt (Real.log t2) / t2 < B := by
        unfold B
        have : 3 / 2 * Real.sqrt (Real.log t2) / t2 = 3 / 2 * (Real.sqrt (Real.log t2) / t2) := by ring
        rw [this]
        have : 3 / (2 * E) = 3 / 2 * (1 / E) := by field_simp
        rw [this]
        linarith
      nlinarith [B_pos]
    · push Not at h1
      have hd1 : d t1 = 3 / 2 * Real.sqrt (Real.log t1) / t1 := by unfold d; rw [if_neg (not_le.2 h1)]
      rw [hd1, hd2]
      have hg := g_anti t1 t2 h1.le h12
      have e1 : 3 / 2 * Real.sqrt (Real.log t1) / t1 = 3 / 2 * (Real.sqrt (Real.log t1) / t1) := by ring
      have e2 : 3 / 2 * Real.sqrt (Real.log t2) / t2 = 3 / 2 * (Real.sqrt (Real.log t2) / t2) := by ring
      rw [e1, e2]
      linarith

lemma f_concave : StrictConcaveOn ℝ Set.univ f := by
  apply StrictAntiOn.strictConcaveOn_of_deriv convex_univ f_cont.continuousOn
  rw [interior_univ, deriv_f]
  exact d_anti.strictAntiOn _

lemma f_mono : StrictMono f := strictMono_of_deriv_pos (fun t => by rw [deriv_f]; exact d_pos t)

lemma d_tendsto : Tendsto (deriv f) atTop (𝓝 0) := by
  rw [deriv_f]
  have hlim : Tendsto (fun t : ℝ => 3 / 2 * (Real.sqrt t)⁻¹) atTop (𝓝 (3 / 2 * 0)) :=
    (Real.tendsto_sqrt_atTop.inv_tendsto_atTop).const_mul _
  rw [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun t => (d_pos t).le
  · filter_upwards [eventually_gt_atTop E] with t ht
    have ht0 : 0 < t := lt_trans E_pos ht
    have hd : d t = 3 / 2 * Real.sqrt (Real.log t) / t := by unfold d; rw [if_neg (not_le.2 ht)]
    rw [hd]
    have hlt : Real.log t ≤ t := by
      have := Real.log_le_sub_one_of_pos ht0; linarith
    have hs : Real.sqrt (Real.log t) ≤ Real.sqrt t := Real.sqrt_le_sqrt hlt
    have : Real.sqrt t / t = (Real.sqrt t)⁻¹ := by
      rw [Real.sqrt_div_self', one_div]
    calc 3 / 2 * Real.sqrt (Real.log t) / t ≤ 3 / 2 * Real.sqrt t / t := by
          apply div_le_div_of_nonneg_right _ ht0.le
          exact mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = 3 / 2 * (Real.sqrt t)⁻¹ := by rw [mul_div_assoc, this]

lemma td_tendsto : Tendsto (fun t => t * deriv f t) atTop atTop := by
  rw [deriv_f]
  have h1 : Tendsto (fun t : ℝ => 3 / 2 * Real.sqrt (Real.log t)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop (by norm_num)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop E] with t ht
  have ht0 : 0 < t := lt_trans E_pos ht
  have hd : d t = 3 / 2 * Real.sqrt (Real.log t) / t := by unfold d; rw [if_neg (not_le.2 ht)]
  simp only [hd]
  field_simp

noncomputable def H (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, Real.exp (f s)

lemma ef_cont : Continuous fun s => Real.exp (f s) := Real.continuous_exp.comp f_cont

lemma H_deriv (t : ℝ) : HasDerivAt H (Real.exp (f t)) t :=
  (ef_cont.integral_hasStrictDerivAt 0 t).hasDerivAt

lemma H_mono : StrictMono H :=
  strictMono_of_deriv_pos (fun t => by rw [(H_deriv t).deriv]; exact Real.exp_pos _)

lemma H_cont : Continuous H := continuous_iff_continuousAt.2 fun t => (H_deriv t).continuousAt

lemma H_lower (y : ℝ) (hy : 0 ≤ y) : y * Real.exp (f y) ≤ H (2 * y) := by
  have hsplit : H (2 * y) = (∫ s in (0 : ℝ)..y, Real.exp (f s)) + ∫ s in y..(2 * y), Real.exp (f s) := by
    unfold H
    rw [intervalIntegral.integral_add_adjacent_intervals (ef_cont.intervalIntegrable _ _)
      (ef_cont.intervalIntegrable _ _)]
  have h0 : 0 ≤ ∫ s in (0 : ℝ)..y, Real.exp (f s) :=
    intervalIntegral.integral_nonneg hy (fun s _ => (Real.exp_pos _).le)
  have h1 : (∫ s in y..(2 * y), Real.exp (f y)) ≤ ∫ s in y..(2 * y), Real.exp (f s) := by
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (ef_cont.intervalIntegrable _ _)
    intro s hs
    exact Real.exp_le_exp.2 (f_mono.monotone hs.1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have : 2 * y - y = y := by ring
  rw [this] at h1
  linarith

lemma H_ge (x : ℝ) (hx : 0 ≤ x) : x * Real.exp (f 0) ≤ H x := by
  have h1 : (∫ s in (0 : ℝ)..x, Real.exp (f 0)) ≤ ∫ s in (0 : ℝ)..x, Real.exp (f s) := by
    apply intervalIntegral.integral_mono_on hx intervalIntegrable_const
      (ef_cont.intervalIntegrable _ _)
    intro s hs
    exact Real.exp_le_exp.2 (f_mono.monotone hs.1)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  exact h1

lemma H_zero : H 0 = 0 := by unfold H; simp

/-- the growth inequality: `log y + f y ≥ f (4 y)` for `y ≥ exp 8`. -/
lemma key (y : ℝ) (hy : Real.exp 8 ≤ y) : f (4 * y) ≤ Real.log y + f y := by
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 8) hy
  have hu : 8 ≤ Real.log y := by
    rw [← Real.log_exp 8]; exact Real.log_le_log (Real.exp_pos 8) hy
  have hEy : E ≤ y := by
    unfold E; exact le_trans (Real.exp_le_exp.2 (by norm_num)) hy
  rw [f_eq_Rf y hEy, f_eq_Rf (4 * y) (by linarith)]
  unfold Rf
  have hc : Real.log (4 * y) = Real.log y + Real.log 4 := by
    rw [Real.log_mul (by norm_num) hy0.ne']; ring
  have hc0 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hc1 : Real.log 4 ≤ 1.4 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    rw [h4]; linarith
  rw [hc]
  set u := Real.log y
  set c := Real.log 4
  set a := Real.sqrt (u + c) with ha
  set b := Real.sqrt u with hb
  have ha2 : a ^ 2 = u + c := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = u := Real.sq_sqrt (by linarith)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hab : b ≤ a := Real.sqrt_le_sqrt (by linarith)
  have hb28 : 2.8 ≤ b := by nlinarith
  have ha1 : a ≤ b + 1 := by nlinarith
  have hid : (a ^ 3 - b ^ 3) * (a + b) = c * (a ^ 2 + a * b + b ^ 2) := by
    have : a ^ 2 - b ^ 2 = c := by linarith
    linear_combination (a ^ 2 + b ^ 2 + a * b) * this
  have hle : (a ^ 3 - b ^ 3) * (a + b) ≤ (c * (a + b / 2)) * (a + b) := by
    rw [hid]
    have : a ^ 2 + a * b + b ^ 2 ≤ (a + b / 2) * (a + b) := by nlinarith
    calc c * (a ^ 2 + a * b + b ^ 2) ≤ c * ((a + b / 2) * (a + b)) :=
          mul_le_mul_of_nonneg_left this hc0
      _ = c * (a + b / 2) * (a + b) := by ring
  have hpos : 0 < a + b := by linarith
  have h3 : a ^ 3 - b ^ 3 ≤ c * (a + b / 2) := le_of_mul_le_mul_right hle hpos
  have h4 : c * (a + b / 2) ≤ b ^ 2 := by nlinarith
  have e1 : (u + c) * a = a ^ 3 := by rw [← ha2]; ring
  have e2 : u * b = b ^ 3 := by rw [← hb2]; ring
  rw [e1, e2]
  linarith

end P313176

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313176.main) := by
  intro hmain
  classical
  -- inverse of f
  let Finv : ℝ → ℝ := fun s => if h : ∃ τ, P313176.f τ = Real.log s then h.choose else 0
  let Hinv : ℝ → ℝ := fun s => if h : ∃ T, P313176.H T = s then h.choose else 0
  have hF : ∀ᶠ s in atTop, Real.exp (P313176.f (Finv s)) = s := by
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with s hs
    have hs0 : 0 < s := lt_of_lt_of_le (Real.exp_pos 1) hs
    have hl1 : 1 ≤ Real.log s := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hs
    have hex : ∃ τ, P313176.f τ = Real.log s := by
      have hEs : P313176.E ≤ s := hs
      have hfE : P313176.f P313176.E = 1 := by
        rw [P313176.f_eq_Rf _ le_rfl]; unfold P313176.Rf; rw [P313176.log_E, Real.sqrt_one]; ring
      have hfs : Real.log s ≤ P313176.f s := by
        rw [P313176.f_eq_Rf _ hEs]; unfold P313176.Rf
        have : 1 ≤ Real.sqrt (Real.log s) := by rw [Real.one_le_sqrt]; exact hl1
        nlinarith
      obtain ⟨τ, _, hτ⟩ := intermediate_value_Icc hEs P313176.f_cont.continuousOn
        ⟨by rw [hfE]; exact hl1, hfs⟩
      exact ⟨τ, hτ⟩
    have : P313176.f (Finv s) = Real.log s := by
      simp only [Finv, dif_pos hex]; exact hex.choose_spec
    rw [this, Real.exp_log hs0]
  have hH : ∀ᶠ s in atTop, P313176.H (Hinv s) = s := by
    filter_upwards [eventually_ge_atTop 0] with s hs
    have hex : ∃ T, P313176.H T = s := by
      have hc : 0 < Real.exp (P313176.f 0) := Real.exp_pos _
      have hX : s ≤ P313176.H (s / Real.exp (P313176.f 0)) := by
        have := P313176.H_ge (s / Real.exp (P313176.f 0)) (by positivity)
        rwa [div_mul_cancel₀ _ hc.ne'] at this
      obtain ⟨T, _, hT⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ s / Real.exp (P313176.f 0) by positivity)
        P313176.H_cont.continuousOn ⟨by rw [P313176.H_zero]; exact hs, hX⟩
      exact ⟨T, hT⟩
    simp only [Hinv, dif_pos hex]; exact hex.choose_spec
  have hlim := hmain P313176.f P313176.H P313176.f_concave P313176.f_diff
    (fun t => by rw [P313176.deriv_f]; exact P313176.d_pos t) P313176.d_tendsto
    P313176.td_tendsto P313176.H_deriv Finv Hinv hF hH
  -- eventually the ratio is at most 1/2
  have hev : ∀ᶠ s in atTop, Hinv s / Finv s ≤ 1 / 2 := by
    filter_upwards [hF, hH, eventually_gt_atTop (Real.exp (P313176.f (4 * Real.exp 8)))]
      with s hFs hHs hbig
    set τ := Finv s
    set T := Hinv s
    have hs0 : 0 < s := lt_trans (Real.exp_pos _) hbig
    have hfτ : P313176.f τ = Real.log s := by
      rw [← hFs, Real.log_exp]
    have hτbig : 4 * Real.exp 8 ≤ τ := by
      by_contra hc
      push Not at hc
      have := P313176.f_mono hc
      rw [hfτ] at this
      have := Real.exp_lt_exp.2 this
      rw [Real.exp_log hs0] at this
      linarith
    have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτbig
    set y := τ / 4
    have hy : Real.exp 8 ≤ y := by simp only [y]; linarith
    have hy0 : 0 ≤ y := le_trans (Real.exp_pos 8).le hy
    have hk := P313176.key y hy
    have h4y : 4 * y = τ := by simp only [y]; ring
    rw [h4y, hfτ] at hk
    have hlow := P313176.H_lower y hy0
    have hmono : s ≤ P313176.H (2 * y) := by
      calc s = Real.exp (Real.log s) := (Real.exp_log hs0).symm
        _ ≤ Real.exp (Real.log y + P313176.f y) := Real.exp_le_exp.2 hk
        _ = y * Real.exp (P313176.f y) := by
            rw [Real.exp_add, Real.exp_log (lt_of_lt_of_le (Real.exp_pos 8) hy)]
        _ ≤ P313176.H (2 * y) := hlow
    have hT : T ≤ 2 * y := by
      rw [← hHs] at hmono
      exact P313176.H_mono.le_iff_le.1 hmono
    rw [div_le_iff₀ hτ0]
    have : 2 * y = τ / 2 := by simp only [y]; ring
    linarith
  have := le_of_tendsto hlim hev
  norm_num at this
