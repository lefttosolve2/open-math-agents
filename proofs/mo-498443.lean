import OMAStatements.S_mo_498443

namespace Saddle
open MeasureTheory Real Set Filter
open scoped Topology FourierTransform ComplexConjugate

noncomputable def amp (u y t : ℝ) := -t^2-t^4+6*y^2*t^2 + u^20*(exp (-t^2)*cos (2*y*t)-1)
noncomputable def phase (u y t : ℝ) := 4*y*t^3 + u^20*(exp (-t^2)*sin (2*y*t)-2*y*t)
noncomputable def scale (y : ℝ) := 1000 * exp (y^2/20)
noncomputable def rate (y : ℝ) := 2*y-4*y^3+2*y*(scale y)^20
noncomputable def large : ℝ := 1000^20

lemma scale_spec (y : ℝ) : 1000 ≤ scale y ∧ |y| ≤ scale y := by
  have h := Real.add_one_le_exp (y^2/20)
  dsimp [scale]; constructor <;> nlinarith [sq_nonneg y, sq_nonneg (|y|-1), sq_abs y]
lemma scale_pow (y : ℝ) : scale y ^ 20 = large * exp (y^2) := by rw [scale, mul_pow, ← Real.exp_nat_mul]; congr 2 <;> norm_num <;> ring
lemma rate_odd (y : ℝ) : rate (-y) = -rate y := by simp [rate, scale]; ring
lemma rate_surj : Function.Surjective rate := by
  intro x
  let M := |x|+1
  have hm : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg x]
  obtain ⟨hu,hy⟩ := scale_spec M
  have h' : 4*M^2 ≤ 2*(scale M)^20 := by
    have := pow_le_pow_left₀ (by positivity : 0 ≤ |M|) hy 2
    rw [sq_abs] at this
    have H : (scale M)^2*(scale M)^1 ≤ (scale M)^20 := by rw [←pow_add]; apply pow_le_pow_right₀ (by linarith); decide
    nlinarith [mul_nonneg (sq_nonneg (scale M)) (show 0 ≤ scale M-2 by linarith)]
  have hM : M ≤ rate M := by unfold rate; nlinarith [mul_le_mul_of_nonneg_left h' (show 0≤M by linarith)]
  have hx : x ∈ Icc (rate (-M)) (rate M) := by rw [rate_odd]; dsimp [M] at hM ⊢; constructor <;> linarith [neg_abs_le x, le_abs_self x]
  exact (intermediate_value_Icc (show -M ≤ M by linarith) (show Continuous rate by unfold rate scale; fun_prop).continuousOn hx).imp fun y h => h.2

lemma phase_small {u y t : ℝ} (hu : 1000 ≤ u) (hy : |y| ≤ u) (ht : |t| ≤ 1/u^8) : |phase u y t| ≤ 1 := by
  have u0 : 0<u := by linarith
  have he : |exp (-t^2)-1| ≤ t^2 := by rw [abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg t))] : exp (-t^2)-1≤0)]; linarith [Real.add_one_le_exp (-t^2)]
  have hs : |exp (-t^2)*sin (2*y*t)-2*y*t| ≤ t^2*|2*y*t|+|2*y*t|^3/6 := by
    calc _ = |(exp (-t^2)-1)*sin (2*y*t) + (sin (2*y*t)-2*y*t)| := by congr 1; ring
         _ ≤ _ := (abs_add_le ..).trans (add_le_add (by rw [abs_mul]; exact mul_le_mul he Real.abs_sin_le_abs (abs_nonneg _) (sq_nonneg _)) (by rw [abs_sub_comm]; exact Real.abs_sub_sin_le _))
  calc |phase u y t| ≤ |4*y*t^3|+|u^20*(exp (-t^2)*sin (2*y*t)-2*y*t)| := abs_add_le ..
       _ ≤ 4 * |y| * |t|^3+u^20*(|t|^2*(2 * |y| * |t|)+(2 * |y| * |t|)^3/6) := by
         norm_num only [abs_mul, abs_pow, abs_of_pos u0, sq_abs] at hs ⊢; gcongr
       _ ≤ 4*u*(1/u^8)^3 + u^20*((1/u^8)^2*(2*u*(1/u^8))+(2*u*(1/u^8))^3/6) := by gcongr
       _ ≤ 1 := by
         have H : 4/u^23+2/u^3+4/(3*u) ≤ 1 := by
           calc _ ≤ 4/(1000:ℝ)^23+2/(1000:ℝ)^3+4/(3*1000) := by gcongr
                _ ≤ _ := by norm_num
         convert H using 1 <;> field_simp <;> ring
lemma amp_large {u y t : ℝ} (hu : 1000 ≤ u) (hy : |y| ≤ u) (ht : 1/u^8 ≤ |t|) : amp u y t ≤ -t^2-u^3 := by
  have u0 : 0 < u := by linarith
  have u1 : 1 ≤ u := by linarith
  have hy2 : y^2 ≤ u^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hy4 : y^4 ≤ u^4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hy2) (add_nonneg (sq_nonneg y) (sq_nonneg u))]
  have hc := mul_le_mul_of_nonneg_left (cos_le_one (2*y*t)) (exp_pos (-t^2)).le
  have he : exp (-t^2)*(t^2+1) ≤ 1 := by have H := mul_le_mul_of_nonneg_left (add_one_le_exp (t^2)) (exp_pos (-t^2)).le; simpa [←Real.exp_add] using H
  have hd : u^4 * u ≤ u^20 := by rw [← pow_succ]; apply pow_le_pow_right₀ u1; decide
  have h3 : u^3 ≤ u^4 := pow_le_pow_right₀ u1 (by decide)
  have h2 : u^2 ≤ u^4 := pow_le_pow_right₀ u1 (by decide)
  unfold amp
  by_cases h : t^2 ≤ 1
  · have hE : exp (-t^2) ≤ 1-t^2/2 := by by_contra! hn; nlinarith [mul_lt_mul_of_pos_right hn (show 0<t^2+1 by positivity), mul_nonneg (sq_nonneg t) (sub_nonneg.mpr h)]
    have hub : 6*y^2 ≤ u^20/4 := by nlinarith [mul_le_mul_of_nonneg_right hu (pow_nonneg u0.le 4)]
    have hT := pow_le_pow_left₀ (by positivity : 0 ≤ 1/u^8) ht 2
    rw [sq_abs] at hT
    have hT' : u^4 ≤ u^20*t^2 := by
      calc u^4 = u^20*(1/u^8)^2 := by field_simp
           _ ≤ _ := mul_le_mul_of_nonneg_left hT (pow_nonneg u0.le 20)
    nlinarith [mul_le_mul_of_nonneg_right hub (sq_nonneg t), mul_le_mul_of_nonneg_left (show exp (-t^2)*cos (2*y*t)-1 ≤ -t^2/2 by linarith) (pow_nonneg u0.le 20), mul_le_mul_of_nonneg_right hu (pow_nonneg u0.le 3), sq_nonneg (t^2)]
  · have hE : exp (-t^2) ≤ 1/2 := by nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) (exp_pos (-t^2)).le]
    nlinarith [sq_nonneg (t^2-3*y^2), mul_le_mul_of_nonneg_left (show exp (-t^2)*cos (2*y*t)-1 ≤ -1/2 by linarith) (pow_nonneg u0.le 20), mul_le_mul_of_nonneg_right hu (pow_nonneg u0.le 4)]
lemma amp_small {u y t : ℝ} (hu : 1000 ≤ u) (hy : |y| ≤ u) (ht : |t| ≤ 1/u^20) : -1 ≤ amp u y t := by
  have u0 : 0 < u := by linarith
  have he := Real.add_one_le_exp (-t^2)
  have hc := Real.one_sub_sq_div_two_le_cos (x := 2*y*t)
  have h : exp (-t^2)*cos (2*y*t) ≥ 1-t^2-(2*y*t)^2/2 := by
    nlinarith [mul_le_mul_of_nonneg_left hc (exp_pos (-t^2)).le, mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg t))) (sq_nonneg (2*y*t))]
  have hk : t^2 ≤ (1/u^20)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) ht 2
  have hk' : t^4 ≤ (1/u^20)^4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (add_nonneg (sq_nonneg t) (sq_nonneg (1/u^20)))]
  have hy2 : y^2 ≤ u^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hb : t^2+t^4+u^20*(t^2+2*y^2*t^2) ≤ 1 := by
    calc _ ≤ (1/u^20)^2+(1/u^20)^4+u^20*((1/u^20)^2+2*u^2*(1/u^20)^2) := by gcongr
         _ = 1/u^40+1/u^80+1/u^20+2/u^18 := by field_simp; ring
         _ ≤ 1/(1000:ℝ)^40+1/(1000:ℝ)^80+1/(1000:ℝ)^20+2/(1000:ℝ)^18 := by gcongr
         _ ≤ _ := by norm_num
  unfold amp
  nlinarith [mul_le_mul_of_nonneg_left h (pow_nonneg u0.le 20), mul_nonneg (sq_nonneg t) (sq_nonneg y)]

lemma gaussInt : Integrable (fun t : ℝ => Real.exp (-t^2)) := by simpa using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)
lemma integral_lower {p : ℝ → ℝ} (hp : Integrable p) {u : ℝ} (hu : 1000 ≤ u)
    (hnear : ∀ t, |t| ≤ 1/u^20 → (1/8:ℝ) ≤ p t)
    (hneg : ∀ t, -exp (-u^3)*exp (-t^2) ≤ p t) : 0 ≤ ∫ t, p t := by
  let A := Icc (-(1/u^20)) (1/u^20)
  have h1 : Integrable (A.indicator (fun _ => (1/8:ℝ))) := (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator measurableSet_Icc
  have h2 := gaussInt
  have h3 := integral_mono (h1.sub (h2.const_mul (exp (-u^3)))) hp (fun t => (show A.indicator (fun _ => (1/8:ℝ)) t - exp (-u^3)*exp (-t^2) ≤ p t by
    by_cases ht : t ∈ A
    · rw [indicator_of_mem ht]; exact (sub_le_self _ (by positivity)).trans (hnear t (abs_le.mpr ht))
    · rw [indicator_of_notMem ht]; linarith [hneg t]))
  have hcalc : ∫ t : ℝ, exp (-t^2) = sqrt π := by simpa using integral_gaussian (1:ℝ)
  have hvol : 0 ≤ 1/u^20 := by positivity
  simp only [Pi.sub_apply, integral_sub h1 (h2.const_mul _), integral_indicator measurableSet_Icc, setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (show 0≤1/u^20- -(1/u^20) by linarith), smul_eq_mul, integral_const_mul, hcalc, A] at h3
  have hpi : sqrt π ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have u0 : 0 < u := by linarith
  have HE : 8*u^20 ≤ exp (u^3) := by
    have he : 2*u ≤ exp (u^3/20) := by nlinarith [Real.add_one_le_exp (u^3/20), mul_nonneg u0.le (show 0 ≤ u^2-40 by nlinarith [sq_nonneg (u-1000)])]
    have H := pow_le_pow_left₀ (by positivity) he 20
    rw [← Real.exp_nat_mul] at H
    norm_num [mul_pow] at H
    rw [show (20:ℝ)*(u^3/20)=u^3 by ring] at H
    nlinarith [pow_nonneg u0.le 20]
  rw [Real.exp_neg] at h3
  have HH := mul_le_mul_of_nonneg_left hpi (inv_nonneg.mpr (exp_pos (u^3)).le)
  have : 2*(exp (u^3))⁻¹ ≤ (1/u^20- -(1/u^20))*(1/8) := by field_simp; nlinarith
  linarith
lemma intpos (y : ℝ) : 0 ≤ ∫ t : ℝ, exp (amp (scale y) y t)*cos (phase (scale y) y t) := by
  let u := scale y
  change 0 ≤ ∫ t : ℝ, exp (amp u y t)*cos (phase u y t)
  obtain ⟨hu,hy⟩ := scale_spec y
  change 1000 ≤ u at hu
  change |y| ≤ u at hy
  have u0 : 0 < u := by linarith
  have hpos {t : ℝ} (ht : |t| ≤ 1/u^8) : 1/2 ≤ cos (phase u y t) := by
    have H := pow_le_pow_left₀ (abs_nonneg _) (phase_small hu hy ht) 2
    rw [sq_abs] at H; nlinarith [Real.one_sub_sq_div_two_le_cos (x := phase u y t)]
  refine integral_lower ?_ hu ?_ ?_
  · apply (gaussInt.const_mul (exp (9*y^4))).mono' (by unfold amp phase; fun_prop)
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul,abs_of_pos (exp_pos _), ←exp_add]; apply (mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)).trans
    rw [exp_le_exp, amp]; have H : exp (-t^2)*cos (2*y*t) ≤ 1 := (mul_le_of_le_one_right (exp_pos _).le (cos_le_one _)).trans (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg t)))
    nlinarith [sq_nonneg (t^2-3*y^2), mul_nonpos_of_nonneg_of_nonpos (pow_nonneg u0.le 20) (sub_nonpos.mpr H)]
  · intro t ht
    have hh : 1/u^20 ≤ 1/u^8 := by gcongr <;> linarith
    have hh' : 1/4 ≤ exp (-1) := by rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (exp_pos 1)]; norm_num; linarith [Real.exp_one_lt_three]
    calc (1:ℝ)/8 = 1/4*(1/2) := by norm_num
         _ ≤ _ := mul_le_mul (hh'.trans (Real.exp_le_exp.mpr (amp_small hu hy ht))) (hpos (ht.trans hh)) (by norm_num) (exp_pos _).le
  · intro t; by_cases ht : |t| ≤ 1/u^8
    · have := mul_nonneg (exp_pos (amp u y t)).le (show 0 ≤ cos (phase u y t) by linarith [hpos ht]); exact le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (exp_pos _).le) (exp_pos _).le) this
    · have H := Real.exp_le_exp.mpr (amp_large hu hy (le_of_not_ge ht)); rw [sub_eq_add_neg, Real.exp_add] at H
      nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (phase u y t)) (exp_pos (amp u y t)).le]

open Complex
noncomputable def P (z : ℂ) := -z^2-z^4+(large:ℂ)*(cexp (-z^2)-1)
noncomputable def K (x : ℝ) (z : ℂ) := cexp (P z-x*z*I)
noncomputable def b (x y : ℝ) := y^2-y^4+(scale y)^20-large-x*y
noncomputable def D (x : ℝ) := ∫ t : ℝ, K x t
noncomputable def f (t : ℝ) := cexp (P t)
lemma saddle_eq (x t y : ℝ) : P (t-y*I) - x*(t-y*I)*I = ((b x y + amp (scale y) y t : ℝ) : ℂ) + ((phase (scale y) y t + (rate y-x)*t : ℝ):ℂ)*I := by
  have hz : -((t:ℂ)-y*I)^2 = (-(t^2)+y^2 : ℝ) + ((2*y*t:ℝ):ℂ)*I := by apply Complex.ext <;> simp [sq, Complex.mul_re, Complex.mul_im] <;> ring
  have hE : cexp (-((t:ℂ)-y*I)^2) = (↑(Real.exp (-t^2)*Real.exp (y^2)):ℂ)*(↑(Real.cos (2*y*t))+↑(Real.sin (2*y*t))*I) := by rw [hz,Complex.exp_add,Complex.exp_mul_I, ←Complex.ofReal_exp, ←Complex.ofReal_cos, ←Complex.ofReal_sin,Real.exp_add]
  unfold P b amp phase rate
  rw [hE,scale_pow]
  apply Complex.ext <;> simp only [sub_re, sub_im, add_re, add_im, neg_re, neg_im, pow_succ, pow_zero, one_re, one_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im] <;> ring
lemma major (x y t : ℝ) : ‖K x (t-y*I)‖ ≤ Real.exp (y^2+9*y^4+large*Real.exp (y^2)-x*y)*Real.exp (-t^2) := by
  rw [K,Complex.norm_exp, saddle_eq, ← Real.exp_add, Real.exp_le_exp]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, I_re, I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
  unfold amp b
  rw [scale_pow]
  have hh := mul_le_mul_of_nonneg_left (Real.cos_le_one (2*y*t)) (Real.exp_pos (-t^2)).le
  have ht := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg t))
  have hL : 0 ≤ large := by unfold large; positivity
  nlinarith [mul_le_mul_of_nonneg_left (show Real.exp (-t^2)*Real.cos (2*y*t) ≤ 1 by linarith) (mul_nonneg hL (Real.exp_pos (y^2)).le), sq_nonneg (t^2-3*y^2), sq_nonneg (y^2)]
lemma shift_int (g : ℂ → ℂ) (hf : Differentiable ℂ g) (c B : ℝ) (hb : ∀ t y : ℝ, |y| ≤ |c| → ‖g (t+y*I)‖ ≤ B*Real.exp (-t^2)) :
    (∫ t : ℝ, g t) = ∫ t : ℝ, g (t+c*I) := by
  have cont := hf.continuous
  have hi (y : ℝ) (hy : |y| ≤ |c|) : Integrable (fun t : ℝ => g (t+y*I)) := (gaussInt.const_mul B).mono' (by fun_prop) (ae_of_all _ (fun t => hb t y hy))
  have h0 : Integrable (fun t : ℝ => g t) := by simpa using hi 0 (by simp)
  let V (T : ℝ) := ∫ y : ℝ in (0:ℝ)..c, g (T+y*I)
  have vB (T : ℝ) : ‖V T‖ ≤ B*Real.exp (-T^2)*|c| := by
    have hh (y : ℝ) (hy : y ∈ uIoc 0 c) : ‖g (T+y*I)‖ ≤ B*Real.exp (-T^2) := by apply hb; simpa using abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hy)
    simpa [V] using intervalIntegral.norm_integral_le_of_norm_le_const hh
  have van : Tendsto (fun T : ℝ => B*Real.exp (-T^2)*|c|) atTop (𝓝 0) := by simpa using ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by decide : 2≠0)))).const_mul B).mul_const |c|
  have vp : Tendsto V atTop (𝓝 0) := squeeze_zero_norm vB van
  have vm : Tendsto (fun T => V (-T)) atTop (𝓝 0) := squeeze_zero_norm (fun T => by simpa using vB (-T)) van
  have h := ((intervalIntegral_tendsto_integral h0 tendsto_neg_atTop_atBot tendsto_id).sub (intervalIntegral_tendsto_integral (hi c le_rfl) tendsto_neg_atTop_atBot tendsto_id)).add (vp.const_mul I) |>.sub (vm.const_mul I)
  have eq (T : ℝ) : (∫ t : ℝ in -T..T, g t) - (∫ t : ℝ in -T..T, g (t+c*I)) + I*V T - I*V (-T) = 0 := by
    simpa [V, smul_eq_mul] using integral_boundary_rect_eq_zero_of_differentiableOn g (-T) (T+c*I) hf.differentiableOn
  have h' : Tendsto (fun _ : ℝ => (0:ℂ)) atTop (𝓝 ((∫ t : ℝ, g t)-(∫ t : ℝ, g (t+c*I)))) := by simpa [eq] using h
  exact sub_eq_zero.mp (tendsto_nhds_unique h' tendsto_const_nhds)
lemma D_shift (x c : ℝ) : D x = ∫ t : ℝ, K x (t-c*I) := by
  have h := shift_int (K x) (by unfold K P; fun_prop) (-c) (Real.exp (c^2+9*c^4+large*Real.exp (c^2)+|x| * |c|)) (by
    intro t y hy
    simp only [abs_neg] at hy
    apply (show ‖K x (t+y*I)‖ ≤ _ from by simpa using major x (-y) t).trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le; apply Real.exp_le_exp.mpr
    have h2 : y^2 ≤ c^2 := sq_le_sq.mpr hy
    have h4 : y^4 ≤ c^4 := by nlinarith [mul_nonneg (sub_nonneg.mpr h2) (add_nonneg (sq_nonneg c) (sq_nonneg y))]
    have hg := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (show 0 ≤ large by unfold large; positivity)
    have hb : x*y ≤ |x| * |c| := (le_abs_self (x*y)).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg x))
    nlinarith)
  simpa [D,sub_eq_add_neg] using h
lemma line_int (x y : ℝ) : Integrable (fun t : ℝ => K x (t-y*I)) :=
  (gaussInt.const_mul _).mono' (by unfold K P; fun_prop) (ae_of_all _ (major x y))
lemma D_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖D x‖ ≤ C*Real.exp (-|x|) := by
  refine ⟨Real.exp (10+large*Real.exp 1)*Real.sqrt π,by positivity, fun x => ?_⟩
  let y : ℝ := if 0≤x then 1 else -1
  have hy : y^2=1 ∧ y^4=1 ∧ x*y=|x| := by by_cases h : 0≤x <;> norm_num [y,h,abs_of_nonneg,abs_of_neg,lt_of_not_ge]
  rw [D_shift x y]
  apply (norm_integral_le_integral_norm _).trans
  have H := integral_mono (line_int x y).norm (gaussInt.const_mul _) (major x y)
  rw [integral_const_mul] at H
  have hh : ∫ t : ℝ, Real.exp (-t^2) = Real.sqrt π := by simpa using integral_gaussian (1:ℝ)
  rw [hh,hy.1,hy.2.1,hy.2.2,sub_eq_add_neg,Real.exp_add] at H; norm_num at H; nlinarith
lemma D_pos (x : ℝ) : 0 ≤ (D x).re := by
  obtain ⟨y,rfl⟩ := rate_surj x
  rw [D_shift (rate y) y]; change 0 ≤ RCLike.re (∫ t : ℝ, K (rate y) (t-y*I))
  rw [←integral_re (line_int _ _)]
  have hh (t : ℝ) : RCLike.re (K (rate y) (t-y*I)) = Real.exp (b (rate y) y) * (Real.exp (amp (scale y) y t)*Real.cos (phase (scale y) y t)) := by
    change (cexp _).re = _; rw [saddle_eq, Complex.exp_re]; simp [Real.exp_add,mul_assoc,Complex.mul_re,Complex.mul_im]
  simp_rw [hh,integral_const_mul]; exact mul_nonneg (Real.exp_pos _).le (intpos _)
lemma f_cont : Continuous f := by unfold f P; fun_prop
lemma f_zero : f 0 = 1 := by simp [f,P]
lemma f_real (t : ℝ) : f t = (Real.exp (-t^2-t^4+large*(Real.exp (-t^2)-1)) : ℝ) := by unfold f P; push_cast; rfl
lemma f_integrable : Integrable f := by
  apply gaussInt.mono' f_cont.aestronglyMeasurable; filter_upwards with t
  rw [f_real, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have e := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg t))
  have : 0 ≤ large := by unfold large; positivity
  nlinarith [mul_nonpos_of_nonneg_of_nonpos this (sub_nonpos.mpr e),sq_nonneg (t^2)]
lemma f_decay (t : ℝ) : ‖f t‖ ≤ Real.exp (-t^4) := by
  rw [f_real, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have e := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg t))
  have : 0 ≤ large := by unfold large; positivity
  nlinarith [mul_nonpos_of_nonneg_of_nonpos this (sub_nonpos.mpr e),sq_nonneg t]
lemma ftD (w : ℝ) : 𝓕 f w = D (2*π*w) := by
  rw [Real.fourier_real_eq_integral_exp_smul]; apply integral_congr_ae; filter_upwards with t
  rw [smul_eq_mul, f, K, ← Complex.exp_add]; congr 1; push_cast; ring
lemma D_real (x : ℝ) : ((D x).re:ℂ) = D x := by
  have hh (t : ℝ) : conj (K x t) = K x (-t) := by
    simp [K,P,← Complex.exp_conj,map_sub,map_neg,map_pow,Complex.conj_ofReal]; congr 1 <;> ring
  have h : conj (D x) = D x := by
    unfold D; rw [← integral_conj]; simp_rw [hh]; simpa using integral_neg_eq_self (fun t : ℝ => K x t) volume
  exact Complex.conj_eq_iff_re.mp h
lemma ft_integrable : Integrable (𝓕 f) := by
  obtain ⟨C,hC,h⟩ := D_bound
  have hEF : Integrable (fun t : ℝ => Real.exp (-|t|)) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]; constructor
    · apply (integrableOn_exp_mul_Iic (by norm_num : 0 < (1:ℝ)) 0).congr_fun _ measurableSet_Iic
      intro t ht; simp [abs_of_nonpos (show t≤0 from ht)]
    · apply (integrableOn_exp_neg_Ioi 0).congr_fun _ measurableSet_Ioi
      intro t ht; simp [abs_of_pos (show 0<t from ht)]
  apply (hEF.const_mul C).mono' (by exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) f_integrable).aestronglyMeasurable) (ae_of_all _ ?_)
  intro w; rw [ftD]; apply (h _).trans; apply mul_le_mul_of_nonneg_left _ hC; rw [Real.exp_le_exp, neg_le_neg_iff,abs_mul,abs_of_pos (show 0<2*π by positivity)]; nlinarith [mul_nonneg (abs_nonneg w) (show 0≤2*π-1 by linarith [Real.pi_gt_three])]
lemma law_of_transform (g : ℝ → ℂ) (hc : Continuous g) (hf : Integrable g) (hi : Integrable (𝓕 g)) (h0 : g 0 = 1) (hp : ∀ w : ℝ, 0 ≤ (𝓕 g w).re) (hr : ∀ w : ℝ, ((𝓕 g w).re : ℂ) = 𝓕 g w) : ∃ μ : ProbabilityMeasure ℝ, ∀ t, g t = charFun (μ : Measure ℝ) t := by
  let d (w : ℝ) := ENNReal.ofReal ((𝓕 g w).re)
  let m : Measure ℝ := volume.withDensity d
  have hd : AEMeasurable d volume := ENNReal.measurable_ofReal.comp_aemeasurable (Complex.continuous_re.measurable.comp_aemeasurable hi.aestronglyMeasurable.aemeasurable)
  have hform (t : ℝ) : charFun m (2*π*t) = g t := by
    rw [← hf.fourierInv_fourier_eq hi (hc.continuousAt (x := t)), Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul,charFun_apply_real]
    unfold m
    rw [integral_withDensity_eq_integral_toReal_smul₀ hd (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    apply integral_congr_ae; filter_upwards with w
    simp only [d, ENNReal.toReal_ofReal (hp w), Complex.real_smul, hr, smul_eq_mul, mul_comm (𝓕 g w)]
    push_cast; ring_nf
  have hmass : (∫ w : ℝ, (𝓕 g w).re) = 1 := by
    have hh := congrArg Complex.re (hf.fourierInv_fourier_eq hi (hc.continuousAt (x := 0)))
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hh
    simp only [neg_zero, mul_zero, ofReal_zero, zero_mul, Complex.exp_zero, one_smul, h0, one_re] at hh
    simpa [RCLike.re_to_complex] using (integral_re hi).trans hh
  have hm : IsProbabilityMeasure m := by
    constructor; change (volume.withDensity d) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hi' : Integrable (fun x => (𝓕 g x).re) := hi.re
    dsimp [d]; rw [← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ hp), hmass]; simp
  let ν : Measure ℝ := m.map (fun x : ℝ => (2*π)*x)
  exact ⟨⟨ν,Measure.isProbabilityMeasure_map (by fun_prop)⟩, fun t => by change g t = charFun (m.map _) t; rw [charFun_map_mul,hform]⟩
lemma law : ∃ μ : ProbabilityMeasure ℝ, ∀ t, f t = charFun (μ : Measure ℝ) t :=
  law_of_transform f f_cont f_integrable ft_integrable f_zero (fun w => by rw [ftD]; apply D_pos) (fun w => by rw [ftD]; apply D_real)
end Saddle

open MeasureTheory OMA.S_mo_498443 Complex Filter
open scoped Topology

lemma convPow_prob (κ : Measure ℝ) [IsProbabilityMeasure κ] (n : ℕ) : IsProbabilityMeasure (convolutionPower κ n) := by
  induction n with
  | zero => simp [convolutionPower]; infer_instance
  | succ n ih => change IsProbabilityMeasure (Measure.conv (convolutionPower κ n) κ); infer_instance
lemma convPow_char (κ : Measure ℝ) [IsProbabilityMeasure κ] (n : ℕ) (t : ℝ) :
    charFun (convolutionPower κ n) t = charFun κ t ^ n := by
  induction n with
  | zero => simp [convolutionPower, charFun_dirac]
  | succ n ih =>
    have := convPow_prob κ n
    rw [convolutionPower, charFun_conv, pow_succ, ih]
lemma cf_real (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    (charFun μ t).re = ∫ x : ℝ, Real.cos (t*x) ∂μ := by
  rw [charFun_apply_real]
  change RCLike.re (∫ x : ℝ, cexp (t*x*I) ∂μ) = _
  rw [← integral_re]
  · simp [Complex.exp_re, Complex.mul_re, Complex.mul_im]
  · exact (integrable_const (1:ℝ)).mono' (by fun_prop) (by filter_upwards with x; simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im])
lemma cf_double (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    1 - (charFun μ (2*t)).re ≤ 4 * (1 - (charFun μ t).re) := by
  rw [cf_real, cf_real]
  have ci (s : ℝ) : Integrable (fun x : ℝ => Real.cos (s*x)) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (by filter_upwards with x; simpa using Real.abs_cos_le_one (s*x))
  have I := integral_mono (μ := μ) ((integrable_const (1:ℝ)).sub (ci (2*t))) (((integrable_const (1:ℝ)).sub (ci t)).const_mul 4) (fun x => (show 1 - Real.cos (2*t*x) ≤ 4*(1-Real.cos (t*x)) by rw [mul_assoc, Real.cos_two_mul]; nlinarith [sq_nonneg (1-Real.cos (t*x))]))
  simpa [integral_const_mul, integral_sub, ci] using I
lemma cf_double_sq (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    1 - ‖charFun μ (2*t)‖^2 ≤ 4 * (1 - ‖charFun μ t‖^2) := by
  let ν := μ.map (fun x : ℝ => (-1:ℝ) * x)
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (by fun_prop)
  have h (s : ℝ) : (charFun (μ.conv ν) s).re = ‖charFun μ s‖^2 := by
    rw [charFun_conv, show charFun ν s = charFun μ (-1*s) from charFun_map_mul (-1) s, neg_one_mul, charFun_neg, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  simpa only [h] using cf_double (μ.conv ν) t
lemma pow_eight {x : ℝ} (hx : 0.99 ≤ x) (hx' : x ≤ 1) : x^8 ≤ 4*x-3 := by
  have hb : (4:ℝ) ≤ (1+x)*(1+x^2)*(1+x^4) := by
    calc (4:ℝ) ≤ (1+0.99)*(1+0.99^2)*(1+0.99^4) := by norm_num
         _ ≤ _ := by gcongr
  nlinarith [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hb)]
lemma id_double (μ : ProbabilityMeasure ℝ) (hμ : InfinitelyDivisible μ) (t : ℝ) :
    ‖charFun (μ : Measure ℝ) t‖ ^ 8 ≤ ‖charFun (μ : Measure ℝ) (2*t)‖ := by
  by_cases ha : ‖charFun (μ : Measure ℝ) t‖ = 0
  · simp [ha]
  have hp : 0 < ‖charFun (μ : Measure ℝ) t‖ ^ 2 := sq_pos_of_ne_zero ha
  obtain ⟨n, hn, hn'⟩ := ((eventually_gt_atTop 0).and ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (0.99:ℝ)) (by norm_num)).eventually_lt_const hp)).exists
  obtain ⟨κ,hκ⟩ := hμ n hn
  have he (s : ℝ) : ‖charFun (μ : Measure ℝ) s‖ = ‖charFun (κ : Measure ℝ) s‖^n := by rw [← hκ, convPow_char, norm_pow]
  have he' := he t
  rw [he', ← pow_mul, Nat.mul_comm, pow_mul] at hn'
  have hx : (0.99:ℝ) ≤ ‖charFun (κ : Measure ℝ) t‖^2 := by
    by_contra! hl
    exact not_lt_of_ge (pow_le_pow_left₀ (by positivity) hl.le n) hn'
  have hu := pow_eight hx (pow_le_one₀ (by positivity) (norm_charFun_le_one _))
  have hv := cf_double_sq (κ : Measure ℝ) t
  have hw : (‖charFun (κ : Measure ℝ) t‖^8)^2 ≤ ‖charFun (κ : Measure ℝ) (2*t)‖^2 := by nlinarith
  have hy := (sq_le_sq₀ (show 0 ≤ ‖charFun (κ : Measure ℝ) t‖^8 by positivity) (norm_nonneg _)).1 hw
  rw [he, he, ← pow_mul, Nat.mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by positivity) hy _
lemma exists_cf_pos (μ : ProbabilityMeasure ℝ) : ∃ s : ℝ, 0 < s ∧ 0 < ‖charFun (μ : Measure ℝ) s‖ := by
  have hc : ContinuousAt (fun t : ℝ => (charFun (μ : Measure ℝ) t).re) 0 := by
    simp_rw [cf_real]
    apply continuousAt_of_dominated (bound := fun _ => (1:ℝ))
    · filter_upwards with x; fun_prop
    · filter_upwards with x; filter_upwards with a; simpa using Real.abs_cos_le_one (x*a)
    · exact integrable_const _
    · filter_upwards with x; fun_prop
  have hp := hc.eventually (isOpen_Ioi.mem_nhds (show (0:ℝ) < (charFun (μ : Measure ℝ) 0).re by simp))
  have hs : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, hr⟩ := (hs.and (hp.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨s,hs,lt_of_lt_of_le hr (Complex.re_le_norm _)⟩
lemma no_fast_id (μ : ProbabilityMeasure ℝ) (hμ : InfinitelyDivisible μ) (hf : ∀ᶠ t : ℝ in atTop, ‖charFun (μ : Measure ℝ) t‖ ≤ Real.exp (-t^4)) : False := by
  obtain ⟨s,hs,hv⟩ := exists_cf_pos μ
  let v := Real.log ‖charFun (μ : Measure ℝ) s‖
  have h (n : ℕ) : Real.exp (8^n*v) ≤ ‖charFun (μ : Measure ℝ) (2^n*s)‖ := by
    induction n with
    | zero => simp [v, Real.exp_log hv]
    | succ n ih =>
      calc _ = Real.exp (8^n*v)^8 := by rw [pow_succ, ← Real.exp_nat_mul]; congr 1; ring
           _ ≤ ‖charFun (μ : Measure ℝ) (2^n*s)‖^8 := by gcongr
           _ ≤ _ := by simpa only [pow_succ, mul_comm (2^n : ℝ) 2, mul_assoc] using id_double μ hμ (2^n*s)
  obtain ⟨M,hM⟩ := eventually_atTop.1 hf
  have H := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  obtain ⟨n, hn,hn'⟩ := ((H.eventually_gt_atTop (M/s)).and (H.eventually_gt_atTop (-v/s^4))).exists
  have hQ := hM (2^n*s) ((div_lt_iff₀ hs).mp hn).le
  have hb := Real.exp_le_exp.mp ((h n).trans hQ)
  have hn'' := (div_lt_iff₀ (show 0<s^4 by positivity)).mp hn'
  have ht : (2^n*s)^4 = 8^n*(2^n*s^4) := by rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, ← mul_assoc, ← mul_pow]; norm_num
  rw [ht] at hb
  nlinarith [mul_lt_mul_of_pos_left hn'' (show 0 < (8:ℝ)^n by positivity)]
lemma not_qid_fast (μ : ProbabilityMeasure ℝ) (hf : ∀ᶠ t : ℝ in atTop, ‖charFun (μ : Measure ℝ) t‖ ≤ Real.exp (-t^4)) : ¬ QuasiInfinitelyDivisible μ := by
  rintro ⟨ν₁,ν₂,h₁,h₂,he⟩
  apply no_fast_id ν₂ h₂
  filter_upwards [hf] with t ht
  rw [← he,charFun_conv,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_charFun_le_one _)).trans ht

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498443.main) := by
  intro hyp
  obtain ⟨μ,hμ⟩ := Saddle.law
  apply not_qid_fast μ (Eventually.of_forall (fun t => by rw [← hμ]; apply Saddle.f_decay))
  exact hyp μ ⟨fun z => cexp (Saddle.P z), by unfold Saddle.P; fun_prop, hμ, fun _ => Complex.exp_ne_zero _⟩