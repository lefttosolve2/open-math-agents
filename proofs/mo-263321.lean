import OMAStatements.S_mo_263321

namespace OMA.S_mo_263321
noncomputable section
open MeasureTheory Real Filter Topology

private def mode (d b x : ℝ) := exp (-d*x) * cos (b*x)

private lemma cosine (d b : ℝ) (hd : 0 < d) :
    IntegrableOn (mode d b) (Set.Ioi 0) ∧
    (∫ x in Set.Ioi 0, mode d b x) = d / (d^2+b^2) := by
  let z : ℂ := ⟨-d,b⟩
  have hz : z.re < 0 := neg_neg_of_pos hd
  have h := integrableOn_exp_mul_complex_Ioi hz 0
  have eq : mode d b = fun x : ℝ => (Complex.exp (z*x)).re := by
    funext x
    simp [mode, Complex.exp_re, z]
  rw [eq]
  refine ⟨h.re, ?_⟩
  change (∫ x : ℝ in Set.Ioi 0, RCLike.re (Complex.exp (z*x))) = _
  rw [integral_re h, integral_exp_mul_complex_Ioi hz, RCLike.re_to_complex]
  simp [Complex.div_re, Complex.normSq_apply, z, sq]

private lemma restrict (S : ℝ → ℝ) (w t x : ℝ) :
    wigner S w t x = ∫ u in Set.Ioo (-2*x) (2*x),
      4 * S (w+x+u/2) * S (w+x-u/2) * cos ((2*π*t)*u) := by
  unfold wigner
  rw [← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with u
  by_cases h : u ∈ Set.Ioo (-2*x) (2*x)
  · rw [Set.indicator_of_mem h]
    simp only [analyticTail, if_pos (show w < w+x+u/2 by linarith [h.1]),
      if_pos (show w < w+x-u/2 by linarith [h.2])]
    ring
  rw [Set.indicator_of_notMem h]
  by_cases hu : w < w+x+u/2
  · have h' : ¬ w < w+x-u/2 := fun e => h ⟨by linarith, by linarith⟩
    simp [analyticTail, h']
  · simp [analyticTail, hu]

private lemma negative (S : ℝ → ℝ) (w t x : ℝ) (hx : x ≤ 0) : wigner S w t x = 0 := by
  rw [restrict, Set.Ioo_eq_empty (by linarith)]
  simp

private lemma slice {S : ℝ → ℝ} {a c b w : ℝ} (hw : b ≤ w)
    (h : ∀ ν ≥ b, S ν = c * exp (-a*ν)) (t x : ℝ) (ht : t ≠ 0) (hx : 0 < x) :
    wigner S w t x = (4*c^2*exp (-2*a*w)) * exp (-2*a*x) *
      sin (4*(π*t)*x)/(π*t) := by
  let C := 4*c^2*exp (-2*a*w)*exp (-2*a*x)
  have hc : 2*π*t ≠ 0 := by positivity
  calc
    wigner S w t x = ∫ u in (-2*x)..(2*x), C * cos ((2*π*t)*u) := by
      rw [restrict, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -2*x ≤ 2*x)]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le (by linarith)] at hu
      dsimp only
      rw [h _ (by linarith [hu.1]), h _ (by linarith [hu.2])]
      unfold C
      rw [show -a*(w+x-u/2) = -2*a*w + -2*a*x - -a*(w+x+u/2) by ring]
      rw [Real.exp_sub, Real.exp_add]
      field_simp
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hc,
        integral_cos, smul_eq_mul, show 2*π*t*(-2*x) = -(4*(π*t)*x) by ring,
        show 2*π*t*(2*x) = 4*(π*t)*x by ring, Real.sin_neg]
      unfold C
      field_simp
      ring

private lemma lap2 (a u : ℝ) (ha : 0 < a) :
    (∫ x in Set.Ioi (0:ℝ), exp (-(4*a)*x) * sin (4*u*x)^2) =
      u^2 / (2*a*(a^2+4*u^2)) := by
  have h : (fun x => exp (-(4*a)*x)*sin (4*u*x)^2) =
      fun x => (1/2) * (mode (4*a) 0 x - mode (4*a) (8*u) x) := by
    funext x
    simp only [mode, zero_mul, Real.cos_zero, mul_one, show 8*u*x = 2*(4*u*x) by ring,
      Real.cos_two_mul', show cos (4*u*x)^2 = 1 - sin (4*u*x)^2 by
        linarith [Real.sin_sq_add_cos_sq (4*u*x)]]
    ring
  have p := cosine (4*a) 0 (by positivity)
  have q := cosine (4*a) (8*u) (by positivity)
  rw [h, integral_const_mul, integral_sub p.1 q.1, p.2, q.2]
  have h1 : 0 < a^2+4*u^2 := by positivity
  have h2 : 0 < (4*a)^2+(8*u)^2 := by positivity
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  field_simp
  ring

private lemma lap4 (a u : ℝ) (ha : 0 < a) :
    (∫ x in Set.Ioi (0:ℝ), exp (-(8*a)*x) * sin (4*u*x)^4) =
      u^4 / (16*a^3) * (4/(a^2+4*u^2) - 1/(a^2+u^2)) := by
  have tri (t : ℝ) : sin t ^ 4 = (3 - 4 * cos (2*t) + cos (2*(2*t)))/8 := by
    rw [Real.cos_two_mul (2*t), Real.cos_two_mul t,
      show cos t ^ 2 = 1 - sin t ^ 2 by linarith [Real.sin_sq_add_cos_sq t]]
    ring
  have h : (fun x => exp (-(8*a)*x)*sin (4*u*x)^4) = fun x =>
      (1/8) * (3 * mode (8*a) 0 x - 4 * mode (8*a) (8*u) x + mode (8*a) (16*u) x) := by
    funext x
    simp only [tri, mode, zero_mul, Real.cos_zero, mul_one,
      show 8*u*x = 2*(4*u*x) by ring, show 16*u*x = 2*(2*(4*u*x)) by ring]
    ring
  have p := cosine (8*a) 0 (by positivity)
  have q := cosine (8*a) (8*u) (by positivity)
  have r := cosine (8*a) (16*u) (by positivity)
  have hsub : IntegrableOn (fun x => 3 * mode (8*a) 0 x - 4 * mode (8*a) (8*u) x)
      (Set.Ioi (0:ℝ)) := (p.1.const_mul (3:ℝ)).sub (q.1.const_mul (4:ℝ))
  rw [h, integral_const_mul, integral_add hsub r.1,
    integral_sub (p.1.const_mul _) (q.1.const_mul _), integral_const_mul, integral_const_mul,
    p.2, q.2, r.2]
  rw [show (8*a)^2+(8*u)^2 = 64*(a^2+u^2) by ring,
    show (8*a)^2+(16*u)^2 = 64*(a^2+4*u^2) by ring]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  have h1 : 0 < a^2+4*u^2 := by positivity
  have h2 : 0 < a^2+u^2 := by positivity
  field_simp
  ring

private def lor (a k t : ℝ) := 1/(a^2+k*(π*t)^2)

private lemma lorentz (a k : ℝ) (ha : 0 < a) (hk : 0 < k) :
    Integrable (lor a (k^2)) ∧ (∫ t, lor a (k^2) t) = 1/(k*a) := by
  let B := k*π/a
  have hp : 0 < B := by unfold B; positivity
  have eq : lor a (k^2) = fun t => (1/a^2)*(1+(B*t)^2)⁻¹ := by
    funext t
    have h1 : 0 < a^2+k^2*(π*t)^2 := by positivity
    have h2 : 0 < 1+(B*t)^2 := by positivity
    unfold lor
    field_simp
    unfold B
    field_simp
  rw [eq]
  refine ⟨((integrable_comp_mul_left_iff _ hp.ne').2 integrable_inv_one_add_sq).const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun t => (1+t^2)⁻¹) B,
    integral_univ_inv_one_add_sq, smul_eq_mul, abs_of_pos (inv_pos.mpr hp)]
  unfold B
  field_simp

private lemma times {S : ℝ → ℝ} {a c b w : ℝ} (ha : 0 < a) (hw : b ≤ w)
    (h : ∀ ν ≥ b, S ν = c * exp (-a*ν)) (t : ℝ) (ht : t ≠ 0) :
    let D := 4*c^2*exp (-2*a*w)
    (∫ x in Set.Ioi (0:ℝ), |wigner S w t x|^2) = D^2 / (2*a) * lor a 4 t ∧
    (∫ x in Set.Ioi (0:ℝ), |wigner S w t x|^4) = D^4 / (16*a^3) *
      (4 * lor a 4 t - lor a 1 t) := by
  intro D
  let u := π*t
  have hu : u ≠ 0 := mul_ne_zero pi_ne_zero ht
  constructor
  · calc
      _ = ∫ x in Set.Ioi (0:ℝ), D^2/u^2 * (exp (-(4*a)*x) * sin (4*u*x)^2) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        dsimp only
        rw [sq_abs, slice hw h _ _ ht hx]
        change (D * exp (-2*a*x) * sin (4*u*x)/u)^2 = _
        rw [div_pow, mul_pow, mul_pow, ← Real.exp_nat_mul]
        push_cast
        rw [show (2:ℝ)*(-2*a*x) = -(4*a)*x by ring]
        ring
      _ = _ := by
        rw [integral_const_mul, lap2 a u ha]
        change _ = _ * (1/(a^2+4*u^2))
        have hp : 0 < a^2+4*u^2 := by positivity
        field_simp
  · calc
      _ = ∫ x in Set.Ioi (0:ℝ), D^4/u^4 * (exp (-(8*a)*x) * sin (4*u*x)^4) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        dsimp only
        rw [show |wigner S w t x|^4 = (wigner S w t x)^4 by
          simp only [show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs],
          slice hw h _ _ ht hx]
        change (D * exp (-2*a*x) * sin (4*u*x)/u)^4 = _
        rw [div_pow, mul_pow, mul_pow, ← Real.exp_nat_mul]
        push_cast
        rw [show (4:ℝ)*(-2*a*x) = -(8*a)*x by ring]
        ring
      _ = _ := by
        rw [integral_const_mul, lap4 a u ha]
        change _ = _ * (4*(1/(a^2+4*u^2)) - 1/(a^2+1*u^2))
        rw [one_mul, ← mul_div_assoc (4:ℝ), mul_one]
        field_simp

private def iterated (S : ℝ → ℝ) (w : ℝ) (p : ℕ) :=
  ∫ t : ℝ, ∫ x in Set.Ioi (0:ℝ), |wigner S w t x|^p

private lemma powers {S : ℝ → ℝ} {a c b w : ℝ} (ha : 0 < a) (hw : b ≤ w)
    (h : ∀ ν ≥ b, S ν = c * exp (-a*ν)) :
    let T := 2*c^2 * exp (-2*a*w) / a
    iterated S w 2 = T^2 ∧ iterated S w 4 = T^4 := by
  intro T
  let D := 4*c^2*exp (-2*a*w)
  have h1 := lorentz a 1 ha (by norm_num)
  have h2 := lorentz a 2 ha (by norm_num)
  norm_num at h1 h2
  constructor
  · calc
      _ = ∫ t : ℝ, D^2 / (2*a) * lor a 4 t := by
        apply integral_congr_ae
        filter_upwards [volume.ae_ne (0:ℝ)] with t ht
        exact (times ha hw h t ht).1
      _ = _ := by
        rw [integral_const_mul, h2.2]
        unfold D T
        field_simp
        ring
  · calc
      _ = ∫ t : ℝ, D^4 / (16*a^3) * (4 * lor a 4 t - lor a 1 t) := by
        apply integral_congr_ae
        filter_upwards [volume.ae_ne (0:ℝ)] with t ht
        exact (times ha hw h t ht).2
      _ = _ := by
        rw [integral_const_mul, integral_sub (h2.1.const_mul (4:ℝ)) h1.1, integral_const_mul,
          h2.2, h1.2]
        unfold D T
        field_simp
        ring

private lemma measurableW {S : ℝ → ℝ} {a c b w : ℝ} (hw : b ≤ w)
    (h : ∀ ν ≥ b, S ν = c * exp (-a*ν)) :
    Measurable (fun q : ℝ × ℝ => wigner S w q.1 q.2) := by
  have ha : Measurable (analyticTail S w) := by
    have he : analyticTail S w = fun ν => if w < ν then 2 * (c * exp (-a*ν)) else 0 := by
      funext ν
      by_cases hn : w < ν
      · simp [analyticTail, hn, h _ (hw.trans hn.le)]
      · simp [analyticTail, hn]
    rw [he]
    apply Measurable.ite measurableSet_Ioi <;> fun_prop
  have he : StronglyMeasurable (fun p : (ℝ × ℝ) × ℝ =>
      analyticTail S w (w + p.1.2 + p.2 / 2) *
      analyticTail S w (w + p.1.2 - p.2 / 2) * cos ((2*π*p.1.1)*p.2)) := by
    apply Measurable.stronglyMeasurable
    fun_prop
  exact he.integral_prod_right'.measurable

private lemma promote (S : ℝ → ℝ) (w : ℝ) (p : ℕ) (hp : p ≠ 0)
    (hm : Measurable (fun q : ℝ × ℝ => wigner S w q.1 q.2))
    (hinner : ∀ t : ℝ, t ≠ 0 → 0 < ∫ x in Set.Ioi (0:ℝ), |wigner S w t x|^p)
    (houter : 0 < iterated S w p) : moment S w p = iterated S w p := by
  let F (q : ℝ × ℝ) := |wigner S w q.1 q.2|^p
  have he (t : ℝ) : (∫ x : ℝ, F (t,x)) = ∫ x in Set.Ioi (0:ℝ), |wigner S w t x|^p := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [negative S w t x (le_of_not_gt hx), hp]
  have hi : Integrable F ((volume : Measure ℝ).prod volume) := by
    have hm' : Measurable F := by
      unfold F
      exact (continuous_abs.measurable.comp hm).pow_const p
    refine (integrable_prod_iff hm'.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [volume.ae_ne (0:ℝ)] with t ht
      by_contra hn
      exact (hinner t ht).ne' ((he t).symm.trans (integral_undef hn))
    have he' (t x : ℝ) : ‖F (t,x)‖ = F (t,x) := by
      rw [Real.norm_eq_abs, abs_of_nonneg]
      exact pow_nonneg (abs_nonneg _) _
    simp_rw [he', he]
    by_contra hn
    exact houter.ne' (integral_undef hn)
  unfold moment
  rw [Measure.volume_eq_prod, integral_prod F hi]
  simp_rw [he]
  rfl

private lemma actual {S : ℝ → ℝ} {a c b w : ℝ} (ha : 0 < a) (hc : c ≠ 0) (hw : b ≤ w)
    (h : ∀ ν ≥ b, S ν = c * exp (-a*ν)) :
    let T := 2*c^2 * exp (-2*a*w) / a
    moment S w 2 = T^2 ∧ moment S w 4 = T^4 := by
  intro T
  have ht : 0 < T := by unfold T; positivity
  have hm := measurableW hw h
  obtain ⟨h2,h4⟩ := powers ha hw h
  constructor
  · refine (promote S w 2 (by decide) hm ?_ (h2.symm ▸ sq_pos_of_pos ht)).trans h2
    intro t hne
    rw [(times ha hw h t hne).1]
    unfold lor
    positivity
  · refine (promote S w 4 (by decide) hm ?_ (h4.symm ▸ pow_pos ht 4)).trans h4
    intro t hne
    rw [(times ha hw h t hne).2]
    apply mul_pos (by positivity)
    unfold lor
    rw [sub_pos, ← mul_div_assoc, mul_one, one_mul]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [sq_pos_of_pos ha]

private lemma exponential : Spectrum (fun ν => exp (-|ν|)) := by
  have f {d : ℝ} (hd : 0 < d) : Integrable fun ν : ℝ => exp (-d*|ν|) := by
    rw [← integrableOn_univ, ← (Set.Iic_union_Ioi (a := (0:ℝ)))]
    refine IntegrableOn.union ?_ ?_
    · apply (integrableOn_exp_mul_Iic hd 0).congr_fun _ measurableSet_Iic
      intro x hx
      simp [abs_of_nonpos (show x ≤ 0 from hx)]
    · apply (integrableOn_exp_mul_Ioi (neg_neg_of_pos hd) 0).congr_fun _ measurableSet_Ioi
      intro x hx
      simp [abs_of_pos (show 0 < x from hx)]
  refine ⟨fun ν => by simp, by simpa using f one_pos, ?_⟩
  simp only [← Real.exp_nat_mul]
  simpa using f (by norm_num : (0:ℝ) < 2)

private lemma explicitWave (t : ℝ) :
    waveform (fun ν => exp (-|ν|)) t = 2 / (1+(2*π*t)^2) := by
  have eq : (∫ ν in Set.Ioi (0:ℝ), exp (-|ν|) * cos (2*π*t*ν)) =
      ∫ ν in Set.Ioi (0:ℝ), mode 1 (2*π*t) ν := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro ν hν
    simp [mode, abs_of_pos (show 0 < ν from hν)]
  unfold waveform
  rw [eq, (cosine 1 _ one_pos).2, one_pow, ← mul_div_assoc, mul_one]

private lemma residual {S : ℝ → ℝ} {w : ℝ} (hS : Spectrum S) (hw : 0 ≤ w) (t : ℝ) :
    waveform S t - partialSignal S w t =
        ∫ ν : ℝ, analyticTail S w ν * cos (2*π*t*ν) := by
  have hi : Integrable (fun ν => S ν * cos (2*π*t*ν)) :=
    hS.2.1.mul_bdd (c := 1) (by fun_prop) (Filter.Eventually.of_forall (fun ν => by
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _))
  have hd : Disjoint (Set.Ioc 0 w) (Set.Ioi w) :=
    Set.disjoint_left.mpr (fun _ h₁ h₂ => (show w < _ from h₂).not_ge h₁.2)
  have ht : (fun ν => analyticTail S w ν * cos (2*π*t*ν)) =
      (Set.Ioi w).indicator (fun ν => 2 * (S ν * cos (2*π*t*ν))) := by
    funext ν
    by_cases hv : w < ν <;> simp [analyticTail, Set.indicator, hv, mul_assoc]
  unfold waveform partialSignal
  rw [ht, integral_indicator measurableSet_Ioi, integral_const_mul,
    ← Set.Ioc_union_Ioi_eq_Ioi hw, setIntegral_union hd measurableSet_Ioi hi.integrableOn hi.integrableOn]
  ring

private lemma signs {S : ℝ → ℝ} {a c b w : ℝ} (hc : c ≠ 0) (hw : b ≤ w)
    (h : ∀ ν ≥ b, S ν = c * exp (-a*ν)) :
    0 < wigner S w (1/8) 1 ∧ wigner S w (3/8) 1 < 0 := by
  rw [slice hw h _ _ (by norm_num) one_pos, slice hw h _ _ (by norm_num) one_pos,
    show 4*(π*(1/8))*1 = π/2 by ring, show 4*(π*(3/8))*1 = π/2+π by ring,
    Real.sin_add_pi, Real.sin_pi_div_two]
  constructor
  · positivity
  · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by norm_num)) (by positivity)

private lemma norms {S : ℝ → ℝ} {a c b w : ℝ} (ha : 0 < a) (hc : c ≠ 0) (hw : b ≤ w)
    (h : ∀ ν ≥ b, S ν = c * exp (-a*ν)) :
    0 < normTwo S w ∧ normTwo S w = 2*c^2 * exp (-2*a*w) / a ∧ normTwo S w = normFour S w := by
  obtain ⟨h2,h4⟩ := actual ha hc hw h
  have hp : 0 < 2*c^2 * exp (-2*a*w) / a := by positivity
  unfold normTwo normFour
  rw [h2, h4, show (4:ℕ) = 2 * 2 by decide, pow_mul,
    Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq hp.le]
  exact ⟨hp, rfl, rfl⟩

end
end OMA.S_mo_263321

open OMA.S_mo_263321 MeasureTheory Filter Topology Real in
theorem OMA.solution : type_of% @OMA.S_mo_263321.main := by
  refine ⟨exponential, explicitWave, ?_⟩
  intro S a c b hS ha hc hb h
  refine ⟨fun w hw => ⟨residual hS (hb.trans hw), (signs hc hw h).1,
    (signs hc hw h).2, norms ha hc hw h⟩, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop b] with w hw
    obtain ⟨hp, _, he⟩ := norms ha hc hw h
    rw [← he, div_self hp.ne']
  · have hz : Tendsto (fun w => exp (-2*a*w)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by nlinarith : -2*a < 0))
    have hl := (hz.const_mul (2*c^2)).div_const a
    rw [mul_zero, zero_div] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop b] with w hw
    exact (norms ha hc hw h).2.1.symm
