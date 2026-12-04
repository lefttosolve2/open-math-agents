import OMAStatements.S_mse_1463216

open OMA.S_mse_1463216 MeasureTheory Set Filter
open scoped Topology

noncomputable def urnPoly (r b : ℕ) (u : ℝ) : ℝ := (1-u)^r * (1+u)^b
noncomputable def urnKernel (r b : ℕ) : ℝ := ((r : ℝ) + b + 1) * ∫ u in (0 : ℝ)..1, urnPoly r b u
noncomputable def urnVal (r b : ℕ) : ℝ := stateValue 0 r b

lemma urn_harm (r b : ℕ) :
    (r:ℝ) * (∫ u in (0:ℝ)..1, urnPoly (r-1) b u) +
    (b:ℝ) * (∫ u in (0:ℝ)..1, urnPoly r (b-1) u) = urnKernel r b - urnPoly r b 1 := by
  let H : ℝ → ℝ := fun u => ((r:ℝ)+b+1)*urnPoly r b u - r*urnPoly (r-1) b u - b*urnPoly r (b-1) u
  have hH : Continuous H := by dsimp [H, urnPoly]; fun_prop
  have hd (u : ℝ) : HasDerivAt (fun x => x * urnPoly r b x) (H u) u := by
    have ha := ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)).pow r
    have hb := ((hasDerivAt_const u (1:ℝ)).add (hasDerivAt_id u)).pow b
    have h := (hasDerivAt_id u).mul (ha.mul hb)
    dsimp [H, urnPoly] at h ⊢
    convert h using 1 <;> try rfl
    have e (n : ℕ) (v : ℝ) : (n:ℝ) * v^n = n * v^(n-1) * v := by
      cases n <;> simp [pow_succ, mul_assoc]
    linear_combination (1+u)^b * e r (1-u) + (1-u)^r * e b (1+u)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hH.intervalIntegrable (0:ℝ) 1)
  change (∫ u in (0:ℝ)..1, ((r:ℝ)+b+1)*urnPoly r b u - r*urnPoly (r-1) b u - b*urnPoly r (b-1) u) = _ at hh
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub] at hh
  · simp only [intervalIntegral.integral_const_mul, one_mul, zero_mul, sub_zero] at hh
    unfold urnKernel
    linarith
  all_goals apply Continuous.intervalIntegrable; unfold urnPoly; fun_prop

lemma urn_harm' (r b : ℕ) (ht : 0 < r+b) :
    (r:ℝ)/((r:ℝ)+b)*urnKernel (r-1) b + b/((r:ℝ)+b)*urnKernel r (b-1) =
    urnKernel r b - urnPoly r b 1 := by
  rw [← urn_harm]
  unfold urnKernel
  have hs : (r:ℝ)+b ≠ 0 := by exact_mod_cast ht.ne'
  cases r <;> cases b <;> push_cast at * <;> simp at * <;> field_simp <;> ring

lemma urn_rec (d : ℤ) (r b : ℕ) (ht : 0 < r+b) :
    stateValue d r b = max ((b:ℝ) - r + d)
      ((r:ℝ)/((r:ℝ)+b)*stateValue d (↑(r-1:ℕ)) b + (b:ℝ)/((r:ℝ)+b)*stateValue d r (↑(b-1:ℕ))) := by
  conv_lhs => rw [stateValue]
  rw [if_neg (by omega : ¬ ((r:ℤ) < 0 ∨ (b:ℤ) < 0)), if_neg (by omega : ¬ ((r:ℤ) = 0 ∧ (b:ℤ) = 0))]
  push_cast
  congr 1 <;> congr 1
  · split_ifs with h
    · rw [Int.ofNat_sub (by omega : 1 ≤ r)]; rfl
    · have : r = 0 := by omega
      simp [this]
  · split_ifs with h
    · rw [Int.ofNat_sub (by omega : 1 ≤ b)]; rfl
    · have : b = 0 := by omega
      simp [this]

lemma urn_step (r b : ℕ) (ht : 0 < r+b) : (r:ℝ)/((r:ℝ)+b) + b/((r:ℝ)+b) = 1 := by
  rw [← add_div, div_self]
  exact_mod_cast ht.ne'

lemma urn_shift (d : ℤ) (r b : ℕ) : stateValue d r b = urnVal r b + d := by
  induction hn : r+b using Nat.strong_induction_on generalizing r b with
  | h n IH =>
    by_cases ht : 0 < r+b
    · rw [urnVal, urn_rec d r b ht, urn_rec 0 r b ht, ← max_add_add_right]
      simp only [Int.cast_zero, add_zero]
      have h₁ : (r:ℝ)/((r:ℝ)+b)*stateValue d (↑(r-1:ℕ)) b = (r:ℝ)/((r:ℝ)+b)*(urnVal (r-1) b + d) := by
        rcases eq_or_ne r 0 with h|h
        · simp [h]
        · rw [IH _ (by omega) _ _ rfl]
      have h₂ : (b:ℝ)/((r:ℝ)+b)*stateValue d r (↑(b-1:ℕ)) = (b:ℝ)/((r:ℝ)+b)*(urnVal r (b-1) + d) := by
        rcases eq_or_ne b 0 with h|h
        · simp [h]
        · rw [IH _ (by omega) _ _ rfl]
      rw [h₁,h₂]
      congr 1
      unfold urnVal
      linear_combination (d:ℝ) * urn_step r b ht
    · have hr : r = 0 := by omega
      have hb : b = 0 := by omega
      subst r; subst b
      simp [urnVal, stateValue]

lemma urn_val_rec (r b : ℕ) (ht : 0 < r+b) :
    urnVal r b = max ((b:ℝ)-r) ((r:ℝ)/((r:ℝ)+b)*urnVal (r-1) b + b/((r:ℝ)+b)*urnVal r (b-1)) := by
  simpa [urnVal] using urn_rec 0 r b ht

lemma urn_upper (c C : ℝ) (hc : 0 ≤ c)
    (h : ∀ r b : ℕ, (b:ℝ)-r ≤ c*urnKernel r b+C) :
    ∀ r b : ℕ, urnVal r b ≤ c*urnKernel r b+C := by
  intro r b
  induction hn : r+b using Nat.strong_induction_on generalizing r b with
  | h n IH =>
    by_cases ht : 0 < r+b
    · rw [urn_val_rec r b ht]
      refine max_le (h r b) ?_
      have hr : 0 ≤ (r:ℝ)/((r:ℝ)+b) := by positivity
      have hb : 0 ≤ (b:ℝ)/((r:ℝ)+b) := by positivity
      calc
        _ ≤ (r:ℝ)/((r:ℝ)+b)*(c*urnKernel (r-1) b+C) + b/((r:ℝ)+b)*(c*urnKernel r (b-1)+C) := by
          apply add_le_add
          · rcases eq_or_ne r 0 with he|he
            · simp [he]
            · exact mul_le_mul_of_nonneg_left (IH _ (by omega) _ _ rfl) hr
          · rcases eq_or_ne b 0 with he|he
            · simp [he]
            · exact mul_le_mul_of_nonneg_left (IH _ (by omega) _ _ rfl) hb
        _ = c*(urnKernel r b-urnPoly r b 1)+C := by
          linear_combination c * urn_harm' r b ht + C * urn_step r b ht
        _ ≤ _ := by
          have hp : 0 ≤ urnPoly r b 1 := by unfold urnPoly; positivity
          nlinarith
    · have hr : r = 0 := by omega
      have hb : b = 0 := by omega
      subst r; subst b
      simpa [urnVal, stateValue] using h 0 0

lemma urn_lower (a c C : ℝ) (ha : 0 < a) (ha' : a < 1)
    (h : ∀ r b : ℕ, a * Real.sqrt ((r:ℝ)+b) ≤ (b:ℝ)-r →
      (b:ℝ)-r ≤ a*Real.sqrt ((r:ℝ)+b)+2 → c*urnKernel r b-C ≤ (b:ℝ)-r) :
    ∀ r b : ℕ, (b:ℝ)-r ≤ a*Real.sqrt ((r:ℝ)+b)+2 → c*urnKernel r b-C ≤ urnVal r b := by
  intro r b
  induction hn : r+b using Nat.strong_induction_on generalizing r b with
  | h n IH =>
    intro hdom
    by_cases ht : 0 < r+b
    · rw [urn_val_rec r b ht]
      by_cases hs : a*Real.sqrt ((r:ℝ)+b) ≤ (b:ℝ)-r
      · exact le_max_of_le_left (h r b hs hdom)
      have hr : 0 < r := by
        by_contra! he
        have he' : r = 0 := by omega
        subst r
        have hB : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
        have hs' : Real.sqrt (b:ℝ) ≤ b := by
          nlinarith [Real.sq_sqrt (show 0 ≤ (b:ℝ) by positivity), Real.sqrt_nonneg (b:ℝ)]
        simp only [Nat.cast_zero, zero_add, sub_zero] at hs
        nlinarith [mul_nonneg (show 0 ≤ 1-a by linarith) (Real.sqrt_nonneg (b:ℝ))]
      have step (t : ℝ) (ht : 0 ≤ t) : a*Real.sqrt (t+1) ≤ a*Real.sqrt t+1 := by
        have hh : Real.sqrt (t+1) ≤ Real.sqrt t+1 := by
          nlinarith [Real.sq_sqrt (show 0 ≤ t+1 by positivity), Real.sq_sqrt ht,
            Real.sqrt_nonneg (t+1), Real.sqrt_nonneg t]
        nlinarith [mul_le_mul_of_nonneg_left hh ha.le]
      have hd₁ : (b:ℝ)-(↑(r-1:ℕ):ℝ) ≤ a*Real.sqrt ((↑(r-1:ℕ):ℝ)+b)+2 := by
        rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
        have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
        have hh := step ((r:ℝ)-1+b) (by linarith [show 0 ≤ (b:ℝ) by positivity])
        rw [show (r:ℝ)-1+b+1 = r+b by ring] at hh
        linarith
      have hp : urnPoly r b 1 = 0 := by simp [urnPoly, zero_pow hr.ne']
      apply le_max_of_le_right
      calc
        _ = (r:ℝ)/((r:ℝ)+b)*(c*urnKernel (r-1) b-C) + b/((r:ℝ)+b)*(c*urnKernel r (b-1)-C) := by
          have hh := urn_harm' r b ht
          rw [hp, sub_zero] at hh
          linear_combination -c * hh + C * urn_step r b ht
        _ ≤ _ := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (IH _ (by omega) _ _ rfl hd₁) (by positivity)
          · rcases eq_or_ne b 0 with he|he
            · simp [he]
            · apply mul_le_mul_of_nonneg_left (IH _ (by omega) _ _ rfl _) (by positivity)
              rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
              have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
              have hh := step ((r:ℝ)+(b:ℝ)-1) (by linarith [show 0 ≤ (r:ℝ) by positivity])
              rw [show (r:ℝ)+b-1+1 = r+b by ring, show (r:ℝ)+b-1 = r+(b-1) by ring] at hh
              linarith
    · have hr : r = 0 := by omega
      have hb : b = 0 := by omega
      subst r; subst b
      simpa [urnVal, stateValue] using h 0 0 (by simp) (by norm_num)

noncomputable def urnG (z v : ℝ) : ℝ := Real.exp (z*v-v^2/2)
noncomputable def urnF (z : ℝ) : ℝ := ∫ v in Ioi (0:ℝ), urnG z v
noncomputable def urnGauss (x : ℝ) : ℝ := Real.exp (-(x^2)/2)
noncomputable def urnE (t z v : ℝ) : ℝ :=
  (t^2-z*t)/2 * Real.log (1-v/t) + (t^2+z*t)/2 * Real.log (1+v/t)
noncomputable def urnW (t z : ℝ) : ℝ → ℝ := (Ioo 0 t).indicator (fun v => Real.exp (urnE t z v))
noncomputable def urnQ (t z : ℝ) : ℝ := ∫ v in Ioi (0:ℝ), urnW t z v
noncomputable def urnT (r b : ℕ) := Real.sqrt ((r:ℝ)+b)
noncomputable def urnZ (r b : ℕ) := ((b:ℝ)-r)/urnT r b

lemma urn_dom_int (M : ℝ) : Integrable (fun v : ℝ => Real.exp (2*M^2-v^2/8)) := by
  convert (integrable_exp_neg_mul_sq (b := 1/8) (by norm_num)).const_mul (Real.exp (2*M^2)) using 1
  funext v
  rw [show 2*M^2-v^2/8 = 2*M^2 + (-(1/8))*v^2 by ring, Real.exp_add]

lemma urn_log_limit : Tendsto (fun w : ℝ => Real.log (1+w)/w) (𝓝[≠] 0) (𝓝 1) := by
  have h := ((hasDerivAt_const (0:ℝ) (1:ℝ)).add (hasDerivAt_id 0)).log (by norm_num)
  simpa [div_eq_mul_inv, mul_comm] using h.tendsto_slope_zero

lemma urn_e_lim {ι : Type*} {l : Filter ι} {t z : ι → ℝ} {Z : ℝ}
    (ht : Tendsto t l atTop) (hz : Tendsto z l (𝓝 Z)) (v : ℝ) (hv : 0 < v) :
    Tendsto (fun i => urnE (t i) (z i) v) l (𝓝 (Z*v-v^2/2)) := by
  have hw : Tendsto (fun s : ℝ => v/s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hneg : Tendsto (fun s : ℝ => -(v/s)) atTop (𝓝 0) := by simpa using hw.neg
  have hsq : Tendsto (fun s : ℝ => -((v/s)^2)) atTop (𝓝 0) := by simpa using (hw.pow 2).neg
  have lift (f : ℝ → ℝ) (hf : Tendsto f atTop (𝓝 0)) (hne : ∀ᶠ s in atTop, f s ≠ 0) : Tendsto f atTop (𝓝[≠] 0) := by
    exact tendsto_inf.2 ⟨hf, tendsto_principal.2 hne⟩
  have h1 := urn_log_limit.comp ((lift _ hw (eventually_gt_atTop 0 |>.mono fun s hs => div_ne_zero hv.ne' hs.ne')).comp ht)
  have h2 := urn_log_limit.comp ((lift _ hneg (eventually_gt_atTop 0 |>.mono fun s hs => neg_ne_zero.2 (div_ne_zero hv.ne' hs.ne'))).comp ht)
  have h3 := urn_log_limit.comp ((lift _ hsq (eventually_gt_atTop 0 |>.mono fun s hs => neg_ne_zero.2 (pow_ne_zero _ (div_ne_zero hv.ne' hs.ne')))).comp ht)
  have h4 := ((tendsto_const_nhds (x := -(v^2)/2)).mul h3).add
    (((hz.mul_const v).div_const 2).mul (h1.add h2))
  convert h4.congr' _ using 1
  · ring
  · filter_upwards [ht.eventually (eventually_gt_atTop (max v 0))] with i hi
    have ht0 : 0 < t i := lt_of_le_of_lt (le_max_right _ _) hi
    have hv' : v/t i < 1 := (div_lt_one ht0).2 (lt_of_le_of_lt (le_max_left _ _) hi)
    have hv0 : 0 < v/t i := div_pos hv ht0
    dsimp [urnE, Function.comp_def]
    rw [show 1 + -(v/t i)^2 = (1-v/t i)*(1+v/t i) by ring, Real.log_mul (by linarith) (by linarith)]
    rw [show 1 + -(v/t i) = 1-v/t i by ring]
    field_simp
    <;> ring

lemma urn_exp_bound {t z v M : ℝ} (hm : v ∈ Ioo 0 t) (hM : |z| ≤ M) (ht : 2*M ≤ t) :
    urnE t z v ≤ 2*M^2-v^2/8 := by
  have ht0 : 0 < t := hm.1.trans hm.2
  have hv0 : 0 < v/t := div_pos hm.1 ht0
  have hv1 : v/t < 1 := (div_lt_one ht0).2 hm.2
  have h₁ := Real.log_le_sub_one_of_pos (show 0 < 1-v/t by linarith)
  have h₂ := Real.log_le_sub_one_of_pos (show 0 < 1+v/t by linarith)
  have h₃ := Real.log_le_sub_one_of_pos (show 0 < (1-v/t)*(1+v/t) by positivity)
  rw [Real.log_mul (by linarith) (by linarith)] at h₃
  have hb : |z| * t ≤ t^2/2 := by nlinarith [mul_le_mul_of_nonneg_right (show 2*|z| ≤ t by linarith) ht0.le]
  have hs : t^2/4 * (v/t)^2 = v^2/4 := by field_simp
  have hz : |z| * t*(v/t) = |z| * v := by field_simp
  have hvM := mul_le_mul_of_nonneg_right hM hm.1.le
  unfold urnE
  by_cases h : 0 ≤ z
  · rw [abs_of_nonneg h] at hb hz hvM
    nlinarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (t^2-z*t)/2 by linarith [sq_nonneg t]),
      mul_le_mul_of_nonneg_left h₂ (mul_nonneg h ht0.le),
      mul_le_mul_of_nonneg_right (show t^2/4 ≤ (t^2-z*t)/2 by linarith) (sq_nonneg (v/t)),
      sq_nonneg (v-4*M)]
  · have hz' : 0 ≤ -z := by linarith
    rw [abs_of_nonpos (le_of_not_ge h)] at hb hz hvM
    nlinarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (t^2+z*t)/2 by linarith [sq_nonneg t]),
      mul_le_mul_of_nonneg_left h₁ (mul_nonneg hz' ht0.le),
      mul_le_mul_of_nonneg_right (show t^2/4 ≤ (t^2+z*t)/2 by linarith) (sq_nonneg (v/t)),
      sq_nonneg (v-4*M), mul_nonneg (mul_nonneg hz' ht0.le) hv0.le]

lemma urn_w_meas (t z : ℝ) : Measurable (urnW t z) := by
  unfold urnW urnE
  exact Measurable.indicator (by fun_prop) measurableSet_Ioo

lemma urn_q_lim {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {t z : ι → ℝ} {Z : ℝ}
    (ht : Tendsto t l atTop) (hz : Tendsto z l (𝓝 Z)) :
    Tendsto (fun i => urnQ (t i) (z i)) l (𝓝 (urnF Z)) := by
  let M := |Z|+1
  apply tendsto_integral_filter_of_dominated_convergence (fun v => Real.exp (2*M^2-v^2/8))
  · exact Eventually.of_forall fun i => (urn_w_meas _ _).aestronglyMeasurable
  · filter_upwards [ht.eventually (eventually_ge_atTop (2*M)), (hz.abs.eventually (gt_mem_nhds (show |Z| < M by dsimp [M]; linarith)))] with i hi hzi
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    by_cases hm : v ∈ Ioo 0 (t i)
    · rw [urnW, indicator_of_mem hm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      exact urn_exp_bound hm hzi.le hi
    · rw [urnW, indicator_of_notMem hm, norm_zero]
      positivity
  · exact (urn_dom_int M).integrableOn
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    apply (Real.continuous_exp.continuousAt.tendsto.comp (urn_e_lim ht hz v hv)).congr'
    filter_upwards [ht.eventually (eventually_gt_atTop v)] with i hi
    exact (indicator_of_mem (show v ∈ Ioo 0 (t i) from ⟨hv,hi⟩) (fun v => Real.exp (urnE (t i) (z i) v))).symm

lemma urn_q_eq (t z : ℝ) : urnQ t z = ∫ v in Ioo 0 t, Real.exp (urnE t z v) := by
  rw [urnQ, urnW, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr (fun x hx => hx.1)]

lemma urn_q_int {t z : ℝ} (hz : z ∈ Icc (-t) t) : IntegrableOn (fun v => Real.exp (urnE t z v)) (Ioo 0 t) := by
  have h : IntegrableOn (fun _ : ℝ => Real.exp (t^2)) (Ioo 0 t) := integrableOn_const (measure_Ioo_lt_top.ne)
  apply h.mono' (by unfold urnE; exact Measurable.aestronglyMeasurable (by fun_prop))
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo 0 t))] with v hv
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have ht : 0 < t := hv.1.trans hv.2
  have h₀ := div_pos hv.1 ht
  have h₁ := (div_lt_one ht).2 hv.2
  have hm := Real.log_le_sub_one_of_pos (show 0 < 1-v/t by linarith)
  have hp := Real.log_le_sub_one_of_pos (show 0 < 1+v/t by linarith)
  have e₁ := mul_le_mul_of_nonneg_right hz.1 ht.le
  have e₂ := mul_le_mul_of_nonneg_right hz.2 ht.le
  have a₀ : 0 ≤ (t^2-z*t)/2 := by linarith [show t*t=t^2 by ring]
  have a₁ : 0 ≤ (t^2+z*t)/2 := by linarith [show t*t=t^2 by ring]
  unfold urnE
  linarith [mul_nonpos_of_nonneg_of_nonpos a₀ (show Real.log (1-v/t) ≤ 0 by linarith),
    mul_le_mul_of_nonneg_left (show Real.log (1+v/t) ≤ 1 by linarith) a₁, show t*t=t^2 by ring]

lemma urn_q_nonneg (t z : ℝ) : 0 ≤ urnQ t z := by
  rw [urn_q_eq]
  exact integral_nonneg fun v => (Real.exp_pos _).le

lemma urn_q_conv (t : ℝ) : ConvexOn ℝ (Icc (-t) t) (urnQ t) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy := (convex_Icc (-t) t) hx hy ha hb hab
  simp only [smul_eq_mul] at hxy ⊢
  simp_rw [urn_q_eq]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((urn_q_int hx).const_mul _) ((urn_q_int hy).const_mul _)]
  apply integral_mono (urn_q_int hxy) (((urn_q_int hx).const_mul _).add ((urn_q_int hy).const_mul _))
  intro v
  change Real.exp (urnE t (a*x+b*y) v) ≤ a*Real.exp (urnE t x v)+b*Real.exp (urnE t y v)
  have he : urnE t (a*x+b*y) v = a*urnE t x v+b*urnE t y v := by
    unfold urnE
    linear_combination -(t^2*(Real.log (1-v/t)+Real.log (1+v/t))/2) * hab
  rw [he]
  exact convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab

lemma urn_z_mem (r b : ℕ) : urnZ r b ∈ Icc (-urnT r b) (urnT r b) := by
  have ht : 0 ≤ urnT r b := Real.sqrt_nonneg _
  have he : (urnT r b)^2 = (r:ℝ)+b := Real.sq_sqrt (by positivity)
  rcases eq_or_lt_of_le ht with h|h
  · simp [urnZ, ← h]
  constructor
  · apply (le_div_iff₀ h).2
    nlinarith [show 0 ≤ (b:ℝ) by positivity]
  · apply (div_le_iff₀ h).2
    nlinarith [show 0 ≤ (r:ℝ) by positivity]

lemma urn_k_q (r b : ℕ) (ht : 0 < urnT r b) :
    urnKernel r b / urnT r b = (1+1/(urnT r b)^2)*urnQ (urnT r b) (urnZ r b) := by
  let t := urnT r b
  have ht' : 0 < t := ht
  have ht0 : t ≠ 0 := ht.ne'
  have hts : t^2 = (r:ℝ)+b := Real.sq_sqrt (by positivity)
  have hz : urnZ r b * t = (b:ℝ)-r := by dsimp [urnZ,t]; exact div_mul_cancel₀ _ ht.ne'
  have he (v : ℝ) (hv : v ∈ Ioo 0 t) : Real.exp (urnE t (urnZ r b) v) = urnPoly r b (v/t) := by
    unfold urnE urnPoly
    rw [show (t^2-urnZ r b*t)/2 = r by linarith, show (t^2+urnZ r b*t)/2 = b by linarith]
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log, Real.exp_log]
    · have := div_pos hv.1 ht'; positivity
    · exact sub_pos.2 ((div_lt_one ht').2 hv.2)
  have hq : urnQ t (urnZ r b) = t * ∫ u in (0:ℝ)..1, urnPoly r b u := by
    rw [urn_q_eq]
    calc
      _ = ∫ v in Ioo 0 t, urnPoly r b (v/t) := setIntegral_congr_fun measurableSet_Ioo he
      _ = ∫ v in (0:ℝ)..t, urnPoly r b (v/t) := by
        rw [intervalIntegral.integral_of_le ht'.le, restrict_Ioo_eq_restrict_Ioc]
      _ = _ := by rw [intervalIntegral.integral_comp_div _ ht0, zero_div, div_self ht0, smul_eq_mul]
  change urnKernel r b / t = (1+1/t^2)*urnQ t (urnZ r b)
  rw [hq, urnKernel, ← hts]
  field_simp
  <;> ring

lemma urn_gauss_int : Integrable urnGauss := by
  convert integrable_exp_neg_mul_sq (b := 1/2) (by norm_num) using 1
  funext v
  unfold urnGauss
  congr 1
  ring

lemma urn_g_int (z : ℝ) : Integrable (urnG z) := by
  have h := (urn_gauss_int.comp_sub_left z).const_mul (Real.exp (z^2/2))
  convert h using 1
  funext v
  unfold urnG urnGauss
  rw [← Real.exp_add]
  congr 1
  ring

lemma urn_f_shift (z : ℝ) : urnF z = Real.exp (z^2/2) * (∫ x in Iic z, urnGauss x) := by
  have h₁ := intervalIntegral_tendsto_integral_Ioi 0 (urn_g_int z).integrableOn tendsto_id
  have hZ : Tendsto (fun t : ℝ => z-t) atTop atBot := by
    apply tendsto_atBot.2
    intro k
    filter_upwards [eventually_ge_atTop (z-k)] with t ht
    linarith
  have h₂ := intervalIntegral_tendsto_integral_Iic z urn_gauss_int.integrableOn hZ
  apply tendsto_nhds_unique h₁
  apply (h₂.const_mul _).congr'
  exact Eventually.of_forall fun t => by
    change Real.exp (z^2/2) * (∫ x in z-t..z, urnGauss x) = _
    rw [← intervalIntegral.integral_const_mul]
    have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := t) (fun x => Real.exp (z^2/2)*urnGauss x) z
    rw [sub_zero] at he
    rw [← he]
    apply intervalIntegral.integral_congr
    intro v _
    change Real.exp (z^2/2)*Real.exp (-(z-v)^2/2) = Real.exp (z*v-v^2/2)
    rw [← Real.exp_add]
    congr 1
    ring

lemma urn_f_deriv (z : ℝ) : HasDerivAt urnF (z*urnF z+1) z := by
  have hcont : Continuous urnGauss := by unfold urnGauss; fun_prop
  have h₀ := (intervalIntegral.integral_hasStrictDerivAt_right (hcont.intervalIntegrable 0 z)
    hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).hasDerivAt
  have he (y : ℝ) : (∫ x in Iic y, urnGauss x) = (∫ x in Iic (0:ℝ), urnGauss x) + (∫ x in (0:ℝ)..y, urnGauss x) := by
    have h := intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := y) urn_gauss_int.integrableOn urn_gauss_int.integrableOn
    linarith
  have h₁ : HasDerivAt (fun y => ∫ x in Iic y, urnGauss x) (urnGauss z) z := by
    rw [funext he]
    exact h₀.const_add _
  have h₂ : HasDerivAt (fun y : ℝ => Real.exp (y^2/2)) (Real.exp (z^2/2)*z) z := by
    have h := (((hasDerivAt_id z).pow 2).div_const 2).exp
    convert h using 1 <;> try rfl
    change _ = Real.exp (z^2/2)*(2*z^1*1/2)
    ring
  have hh := h₂.mul h₁
  have hfun : urnF = fun y => Real.exp (y^2/2) * (∫ x in Iic y, urnGauss x) := funext urn_f_shift
  rw [hfun]
  convert hh using 1 <;> try rfl
  change z*(Real.exp (z^2/2)*(∫ x in Iic z, urnGauss x))+1 = _
  have hz : Real.exp (z^2/2)*urnGauss z = 1 := by
    unfold urnGauss
    rw [← Real.exp_add, show z^2/2 + -(z^2)/2 = 0 by ring, Real.exp_zero]
  linear_combination -hz

lemma urn_f_zero : urnF 0 = Real.sqrt (Real.pi/2) := by
  unfold urnF urnG
  convert integral_gaussian_Ioi (1/2) using 1
  · exact setIntegral_congr_fun measurableSet_Ioi (fun v _ => by congr 1; ring)
  · have h₁ := Real.sq_sqrt (show 0 ≤ Real.pi/2 by positivity)
    have h₂ := Real.sq_sqrt (show 0 ≤ Real.pi/(1/2) by positivity)
    have h₃ : 0 ≤ Real.sqrt (Real.pi/2) := Real.sqrt_nonneg _
    have h₄ : 0 ≤ Real.sqrt (Real.pi/(1/2)) := Real.sqrt_nonneg _
    nlinarith

lemma urn_f_mono : Monotone urnF := by
  intro x y hxy
  apply integral_mono_ae (urn_g_int x).integrableOn (urn_g_int y).integrableOn
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with v hv
  exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hxy hv.le])

lemma urn_f_pos (z : ℝ) (hz : 0 ≤ z) : 0 < urnF z := by
  have hh : 0 < urnF 0 := by rw [urn_f_zero]; positivity
  exact hh.trans_le (urn_f_mono hz)

lemma urn_root : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ a = (1-a^2)*urnF a := by
  let g : ℝ → ℝ := fun x => x-(1-x^2)*urnF x
  have hf : Continuous urnF := continuous_iff_continuousAt.2 fun x => (urn_f_deriv x).continuousAt
  have hg : Continuous g := by dsimp [g]; fun_prop
  have h₀ : g 0 < 0 := by dsimp [g]; rw [urn_f_zero]; simp [Real.pi_pos]
  have h₁ : g 1 > 0 := by norm_num [g]
  have h := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hg.continuousOn
    (show (0:ℝ) ∈ Icc (g 0) (g 1) from ⟨h₀.le,h₁.le⟩)
  rcases h with ⟨a,ha,he⟩
  have hne₀ : a ≠ 0 := fun hh => h₀.ne (hh ▸ he)
  have hne₁ : a ≠ 1 := fun hh => h₁.ne' (hh ▸ he)
  exact ⟨a, lt_of_le_of_ne ha.1 (Ne.symm hne₀), lt_of_le_of_ne ha.2 hne₁, sub_eq_zero.1 he⟩

lemma urn_f_support {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (he : c*urnF a = a) (hd : c*(a*urnF a+1)=1) :
    ∀ z ∈ Icc 0 a, z ≤ c*urnF z := by
  let f : ℝ → ℝ := fun z => c*urnF z-z
  have hf (z : ℝ) : HasDerivAt f (c*(z*urnF z+1)-1) z := ((urn_f_deriv z).const_mul c).sub (hasDerivAt_id z)
  have hm : AntitoneOn f (Icc 0 a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun z _ => (hf z).continuousAt.continuousWithinAt)
      (fun z _ => (hf z).differentiableAt.differentiableWithinAt)
    intro z hz
    rw [(hf z).deriv]
    rw [interior_Icc] at hz
    have hz' : 0 ≤ z := hz.1.le
    have hm := urn_f_mono hz.2.le
    have hp := mul_le_mul hz.2.le hm (urn_f_pos _ hz').le ha.le
    linarith [mul_le_mul_of_nonneg_left hp hc.le]
  intro z hz
  have hh := hm hz (show a ∈ Icc 0 a from ⟨ha.le, le_rfl⟩) hz.2
  dsimp [f] at hh
  linarith

lemma urn_t_sq {ι : Type*} {l : Filter ι} {t : ι → ℝ} (ht : Tendsto t l atTop) : Tendsto (fun n => t n^2) l atTop := by
  apply tendsto_atTop_mono' l _ ht
  filter_upwards [ht.eventually (eventually_ge_atTop (1:ℝ))] with n hn
  nlinarith

lemma urn_bounds {a c cp cm : ℝ} (ha : 0 < a) (hc : 0 < c) (he : c*urnF a = a) (hd : c*(a*urnF a+1)=1)
    (hcp : c < cp) (hcm : cm < c) :
    (∀ᶠ t : ℝ in atTop, ∀ z ∈ Icc (-t) t, z ≤ cp * urnQ t z) ∧
    (∀ᶠ t : ℝ in atTop, ∀ z ∈ Icc a (a+2/t), cm * (1+1/t^2)*urnQ t z ≤ a) := by
  have hc' : 0 < cp := hc.trans hcp
  have hfg (z : ℝ) (hz : z ∈ Icc 0 a) : z < cp*urnF z := by
    linarith [urn_f_support ha hc he hd z hz, mul_pos (sub_pos.2 hcp) (urn_f_pos z hz.1)]
  have ql (z : ℝ) : Tendsto (fun t => urnQ t z) atTop (𝓝 (urnF z)) := urn_q_lim tendsto_id tendsto_const_nhds
  have hcompact : ∀ᶠ t : ℝ in atTop, ∀ z ∈ Icc 0 a, z ≤ cp * urnQ t z := by
    by_contra h
    rw [eventually_atTop] at h
    push Not at h
    choose t ht z hz hbad using fun n : ℕ => h (n:ℝ)
    obtain ⟨Z,hZ,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq hz
    have ht' : Tendsto t atTop atTop := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
    have hlim' := (urn_q_lim (ht'.comp hφ.tendsto_atTop) hlim).const_mul cp
    have he' : cp * urnF Z ≤ Z := le_of_tendsto_of_tendsto hlim' hlim
      (Eventually.of_forall fun n => (hbad (φ n)).le)
    exact (hfg Z hZ).not_ge he'
  have hsec : ∃ y ∈ Ioo 0 a, 1 < cp * ((urnF y-urnF a)/(y-a)) := by
    have hn : 𝓝[<] a ≤ 𝓝[≠] a := nhdsWithin_mono _ (fun y hy => ne_of_lt hy)
    have h : Tendsto (fun y => (urnF y-urnF a)/(y-a)) (𝓝[<] a) (𝓝 (a*urnF a+1)) := by
      simpa only [slope_fun_def_field] using (urn_f_deriv a).tendsto_slope.mono_left hn
    have h' : 1 < cp*(a*urnF a+1) := by
      have hp : 0 < a*urnF a+1 := by linarith [mul_pos ha (urn_f_pos a ha.le)]
      linarith [mul_pos (sub_pos.2 hcp) hp]
    have hh : ∀ᶠ y in 𝓝[<] a, y ∈ Ioo 0 a ∧ 1 < cp * ((urnF y-urnF a)/(y-a)) := by
      filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds ha), self_mem_nhdsWithin,
        (h.const_mul cp).eventually (lt_mem_nhds h')] with y hy hy' hy''
      exact ⟨⟨hy,hy'⟩,hy''⟩
    exact hh.exists
  obtain ⟨y,hy,hsec⟩ := hsec
  have hql := (((ql y).sub (ql a)).div_const (y-a)).const_mul cp
  constructor
  · filter_upwards [hcompact, eventually_gt_atTop a, hql.eventually (lt_mem_nhds hsec)] with t ht ht' hs
    intro z hz
    by_cases h₀ : z ≤ 0
    · exact h₀.trans (mul_nonneg hc'.le (urn_q_nonneg t z))
    by_cases h₁ : z ≤ a
    · exact ht z ⟨le_of_not_ge h₀,h₁⟩
    have hza : a < z := lt_of_not_ge h₁
    have hy' : y ∈ Icc (-t) t := ⟨by linarith [hy.1], hy.2.le.trans ht'.le⟩
    have ha' : a ∈ Icc (-t) t := ⟨by linarith,ht'.le⟩
    have hq := (urn_q_conv t).secant_mono ha' hy' hz hy.2.ne hza.ne' (hy.2.le.trans hza.le)
    have hq' : 1 ≤ cp * ((urnQ t z-urnQ t a)/(z-a)) := hs.le.trans (mul_le_mul_of_nonneg_left hq hc'.le)
    rw [← mul_div_assoc] at hq'
    have hq'' := (le_div_iff₀ (sub_pos.2 hza)).1 hq'
    linarith [ht a ⟨ha.le, le_rfl⟩]
  · by_contra h
    rw [eventually_atTop] at h
    push Not at h
    choose t ht z hz hbad using fun n : ℕ => h ((n:ℝ)+1)
    have ht' : Tendsto t atTop atTop := tendsto_atTop_mono (fun n => by linarith [ht n]) tendsto_natCast_atTop_atTop
    have ht0 : Tendsto (fun n => 2/t n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht'
    have hZ : Tendsto z atTop (𝓝 a) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ht0.const_add a) (fun n => (hz n).1) (fun n => (hz n).2)
    have hscale : Tendsto (fun n => cm * (1+1/(t n)^2)) atTop (𝓝 cm) := by
      have h := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (urn_t_sq ht')
      simpa using (h.const_add 1).const_mul cm
    have hh : a ≤ cm * urnF a := le_of_tendsto_of_tendsto tendsto_const_nhds
      (hscale.mul (urn_q_lim ht' hZ)) (Eventually.of_forall fun n => (hbad n).le)
    linarith [mul_pos (sub_pos.2 hcm) (urn_f_pos a ha.le)]

lemma urn_bounded_small (f : ℕ → ℕ → ℝ) (A : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r b, urnT r b < A → f r b ≤ C := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt (A^2)
  let S := (Finset.range N) ×ˢ (Finset.range N)
  let C := ∑ p ∈ S, |f p.1 p.2|
  refine ⟨C, Finset.sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro r b h
  unfold urnT at h
  have h₁ : (r:ℝ)+b < N := by
    have ht := Real.sqrt_nonneg ((r:ℝ)+b)
    have hts := Real.sq_sqrt (show 0 ≤ (r:ℝ)+b by positivity)
    nlinarith [mul_pos (sub_pos.2 h) (show 0 < A+Real.sqrt ((r:ℝ)+b) by linarith)]
  have h₂ : r+b < N := by exact_mod_cast h₁
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun p : ℕ × ℕ => |f p.1 p.2|)
    (fun _ _ => abs_nonneg _) (show (r,b) ∈ S by simp [S, show r < N by omega, show b < N by omega]))

lemma urn_comparison {a c cp cm : ℝ} (ha : 0 < a) (ha1 : a < 1) (hc : 0 < c)
    (he : c*urnF a = a) (hd : c*(a*urnF a+1)=1) (hcp : c < cp) (hcm : cm < c) :
    ∃ Cm Cp : ℝ, (∀ r b : ℕ, (b:ℝ)-r ≤ a*urnT r b+2 → cm*urnKernel r b-Cm ≤ urnVal r b) ∧
      (∀ r b : ℕ, urnVal r b ≤ cp*urnKernel r b+Cp) := by
  obtain ⟨hp,hm⟩ := urn_bounds ha hc he hd hcp hcm
  have h := hp.and (hm.and (eventually_ge_atTop (1:ℝ)))
  obtain ⟨A,hA⟩ := eventually_atTop.1 h
  obtain ⟨Cp,hCp,hP⟩ := urn_bounded_small (fun r b => (b:ℝ)-r-cp*urnKernel r b) A
  obtain ⟨Cm,hCm,hM⟩ := urn_bounded_small (fun r b => cm*urnKernel r b-((b:ℝ)-r)) A
  refine ⟨Cm,Cp,urn_lower a cm Cm ha ha1 ?_, urn_upper cp Cp (hc.trans hcp).le ?_⟩
  · intro r b h₁ h₂
    change a*urnT r b ≤ (b:ℝ)-r at h₁
    change (b:ℝ)-r ≤ a*urnT r b+2 at h₂
    by_cases ht : A ≤ urnT r b
    · obtain ⟨_,hm',ht'⟩ := hA _ ht
      have hpos : 0 < urnT r b := zero_lt_one.trans_le ht'
      have hz : urnZ r b ∈ Icc a (a+2/urnT r b) := by
        constructor
        · exact (le_div_iff₀ hpos).2 h₁
        · apply (div_le_iff₀ hpos).2
          rw [add_mul, div_mul_cancel₀ _ hpos.ne']
          exact h₂
      have hq := hm' _ hz
      rw [mul_assoc, ← urn_k_q r b hpos, ← mul_div_assoc] at hq
      have hy := (div_le_iff₀ hpos).1 hq
      linarith
    · linarith [hM r b (lt_of_not_ge ht)]
  · intro r b
    by_cases ht : A ≤ urnT r b
    · obtain ⟨hp',_,ht'⟩ := hA _ ht
      have hpos : 0 < urnT r b := zero_lt_one.trans_le ht'
      have hq := hp' _ (urn_z_mem r b)
      have hq' : urnQ (urnT r b) (urnZ r b) ≤ urnKernel r b / urnT r b := by
        rw [urn_k_q r b hpos, add_mul, one_mul]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity) (urn_q_nonneg _ _))
      have h'' := hq.trans (mul_le_mul_of_nonneg_left hq' (hc.trans hcp).le)
      rw [← mul_div_assoc] at h''
      have h''' := (div_le_div_iff_of_pos_right hpos).1 h''
      linarith
    · linarith [hP r b (lt_of_not_ge ht)]

lemma urn_finish {a c : ℝ} (ha : 0 < a) (ha1 : a < 1) (hc : 0 < c)
    (he : c*urnF a = a) (hd : c*(a*urnF a+1)=1) (d : ℤ) :
    Tendsto (fun n : ℕ => gameValue ((n:ℤ)+d) n / Real.sqrt (Real.pi*(n:ℝ))) atTop (𝓝 c) := by
  let r : ℕ → ℕ := fun n => ((n:ℤ)+d).toNat
  let t : ℕ → ℝ := fun n => urnT (r n) n
  let z : ℕ → ℝ := fun n => urnZ (r n) n
  have hr : ∀ᶠ n in atTop, (r n:ℤ) = (n:ℤ)+d := by
    have h : Tendsto (fun n : ℕ => (n:ℤ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [h.eventually (eventually_ge_atTop (-d))] with n hn
    exact Int.toNat_of_nonneg (by omega)
  have hrr : ∀ᶠ n in atTop, (r n:ℝ) = (n:ℝ)+d := hr.mono fun n h => by exact_mod_cast h
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n : ℕ => (r n:ℝ)+n) atTop atTop := by
    exact tendsto_atTop_mono (fun n => le_add_of_nonneg_left (show 0 ≤ (r n:ℝ) by positivity)) hn
  have ht : Tendsto t atTop atTop := Real.tendsto_sqrt_atTop.comp hs
  have hz : Tendsto z atTop (𝓝 0) := by
    apply ((tendsto_const_nhds (x := -(d:ℝ))).div_atTop ht).congr'
    filter_upwards [hrr] with n h
    unfold z urnZ t
    rw [h]
    congr 1
    ring
  have hinv : Tendsto (fun n => 1/(t n)^2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (urn_t_sq ht)
  have hK : Tendsto (fun n => urnKernel (r n) n/t n) atTop (𝓝 (urnF 0)) := by
    have hh := (hinv.const_add 1).mul (urn_q_lim ht hz)
    simp only [add_zero, one_mul] at hh
    apply hh.congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n h
    exact (urn_k_q (r n) n h).symm
  have hV : Tendsto (fun n => urnVal (r n) n/t n) atTop (𝓝 (c*urnF 0)) := by
    have hF : 0 < urnF 0 := urn_f_pos _ le_rfl
    apply Metric.tendsto_nhds.2
    intro ε hε
    let δ := min (c/2) (ε/(2*urnF 0))
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ' : δ ≤ c/2 := min_le_left _ _
    have hδ'' : δ*urnF 0 ≤ ε/2 := by
      have hh : δ ≤ ε/(2*urnF 0) := min_le_right _ _
      have h := (le_div_iff₀ (by positivity : 0 < 2*urnF 0)).1 hh
      linarith
    obtain ⟨Cm,Cp,hm,hp⟩ := urn_comparison ha ha1 hc he hd (cp := c+δ) (cm := c-δ) (by linarith) (by linarith)
    have hml := (hK.const_mul (c-δ)).sub ((tendsto_const_nhds (x := Cm)).div_atTop ht)
    have hpl := (hK.const_mul (c+δ)).add ((tendsto_const_nhds (x := Cp)).div_atTop ht)
    have hml' : c*urnF 0-ε < (c-δ)*urnF 0-0 := by linarith
    have hpl' : (c+δ)*urnF 0+0 < c*urnF 0+ε := by linarith
    filter_upwards [hml.eventually (lt_mem_nhds hml'), hpl.eventually (gt_mem_nhds hpl'),
      hz.eventually (gt_mem_nhds ha), ht.eventually (eventually_gt_atTop 0)] with n hmn hpn hzn htn
    have hzn' := (div_lt_iff₀ htn).1 hzn
    have hm' := hm (r n) n (by linarith : (n:ℝ)-r n ≤ a*urnT (r n) n+2)
    have hp' := hp (r n) n
    have hl := div_le_div_of_nonneg_right hm' htn.le
    have hu := div_le_div_of_nonneg_right hp' htn.le
    rw [sub_div, mul_div_assoc] at hl
    rw [add_div, mul_div_assoc] at hu
    rw [Real.dist_eq, abs_lt]
    change c*urnF 0-ε < (c-δ)*(urnKernel (r n) n/t n)-Cm/t n at hmn
    change (c+δ)*(urnKernel (r n) n/t n)+Cp/t n < c*urnF 0+ε at hpn
    constructor <;> linarith
  have hR : Tendsto (fun n => t n/Real.sqrt (Real.pi*(n:ℝ))) atTop (𝓝 (Real.sqrt (2/Real.pi))) := by
    have h := (((tendsto_const_nhds (x := (d:ℝ))).div_atTop hn).const_add 2).div_const Real.pi
    simp only [add_zero] at h
    apply (Real.continuous_sqrt.continuousAt.tendsto.comp h).congr'
    filter_upwards [hrr, eventually_gt_atTop (0:ℕ)] with n hrn hnn
    have hn' : (0:ℝ)< n := by exact_mod_cast hnn
    change Real.sqrt ((2+(d:ℝ)/n)/Real.pi) = urnT (r n) n/Real.sqrt (Real.pi*n)
    rw [urnT, ← Real.sqrt_div (by positivity : 0 ≤ (r n:ℝ)+n)]
    congr 1
    rw [hrn]
    field_simp [hn'.ne',Real.pi_ne_zero]
    <;> ring
  have hprod := (hV.add ((tendsto_const_nhds (x := (d:ℝ))).div_atTop ht)).mul hR
  have hlim : (c*urnF 0+0)*Real.sqrt (2/Real.pi) = c := by
    rw [urn_f_zero, add_zero, mul_assoc, ← Real.sqrt_mul (by positivity : 0 ≤ Real.pi/2)]
    rw [show Real.pi/2*(2/Real.pi)=1 by field_simp [Real.pi_ne_zero], Real.sqrt_one, mul_one]
  rw [hlim] at hprod
  apply hprod.congr'
  filter_upwards [hr, ht.eventually (eventually_gt_atTop 0)] with n hrn htn
  have hh : (r n:ℤ)-(n:ℤ)=d := by omega
  rw [gameValue, ← hrn, hh, urn_shift]
  change (urnVal (r n) n/t n+(d:ℝ)/t n)*(t n/Real.sqrt (Real.pi*n)) = _
  rw [← add_div]
  field_simp [htn.ne']

theorem OMA.solution : type_of% @OMA.S_mse_1463216.main := by
  obtain ⟨a,ha,ha1,he⟩ := urn_root
  let c := 1-a^2
  have hc : 0 < c := by dsimp [c]; nlinarith
  have hd : c*(a*urnF a+1) = 1 := by
    have he' : c*urnF a = a := he.symm
    dsimp [c] at he' ⊢
    linear_combination a * he'
  refine ⟨a,ha,ha1,?_,?_⟩
  · rw [mul_assoc]
    exact he.trans (congrArg (fun x => (1-a^2)*x) (urn_f_shift a))
  · intro d
    exact (urn_finish ha ha1 hc he.symm hd d).mono_left inf_le_left
