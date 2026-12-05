import OMAStatements.S_mo_415502

open Set Filter MeasureTheory Module Metric Asymptotics Complex Real
open scoped Topology FourierTransform RealInnerProductSpace Complex
noncomputable section
namespace OMA.S_mo_415502

section
theorem cut_ae (f : ℝ → ℂ) : cutIntegers f =ᵐ[volume] f := by
  have h := (countable_range (Nat.cast : ℕ → ℝ)).measure_zero (μ:=volume)
  filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ∉ range (Nat.cast : ℕ → ℝ) from (compl_mem_ae_iff.mpr h)] with t ht
  simp [cutIntegers,ht]

theorem cut_forward (f : ℝ → ℂ) (w : ℂ) : forward (cutIntegers f) w = forward f w := by
  apply integral_congr_ae
  filter_upwards [cut_ae f] with t ht
  rw [ht]

theorem one_integrable : Integrable oneSided := by
  rw [show oneSided = (Ioi (0:ℝ)).indicator (fun t : ℝ => (Real.exp (-t):ℂ)) from rfl,
    integrable_indicator_iff measurableSet_Ioi]
  exact (integrableOn_exp_neg_Ioi (0:ℝ)).ofReal

theorem one_tail : ∀ᶠ t : ℝ in atTop, oneSided t = (Real.exp (-t):ℂ) := by
  filter_upwards [Ioi_mem_atTop (0:ℝ)] with t ht
  exact indicator_of_mem ht _

theorem cut_nat (f : ℝ → ℂ) (n : ℕ) : cutIntegers f n = 0 :=
  indicator_of_notMem (by simpa only [mem_compl_iff,not_not] using (show (n:ℝ) ∈ range (Nat.cast : ℕ → ℝ) from ⟨n,rfl⟩)) _

theorem cut_no_limit (f g : ℝ → ℂ) {C : ℂ} (hC : C ≠ 0) :
    ¬ Tendsto (fun t => cutIntegers f t * g t) atTop (𝓝 C) := by
  intro h
  have hn := h.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hz : (fun n : ℕ => (fun t => cutIntegers f t * g t) (n:ℝ)) = fun _ => 0 := by
    funext n; change cutIntegers f (n:ℝ) * g n = 0; rw [cut_nat,zero_mul]
  change Tendsto (fun n : ℕ => cutIntegers f (n:ℝ) * g n) atTop (𝓝 C) at hn
  rw [hz] at hn
  exact hC (tendsto_nhds_unique hn tendsto_const_nhds)
end

section
theorem kernel_integrable {v t : ℝ} (hv : 0<v) (ht : 0<t) :
    IntegrableOn (fun u : ℝ => u^(v-1) * Real.exp (-(t*u))) (Ioi 0) := by
  simpa only [rpow_one,neg_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s:=v-1) (p:=1) (b:=t) (by linarith) zero_lt_one ht)

theorem jump_estimate (a v d b K t : ℝ) (hv : 0<v) (hd : 0<d) (ht : 0<t)
    (h : ℝ → ℝ) (hh : AEStronglyMeasurable h (volume.restrict (Ioi 0)))
    (he : ∀ u > (0:ℝ), |h u-b*u^(v-1)| ≤ K*u^(v+d-1)) :
    |cutContribution a h t - Real.exp (-(a*t)) * (b*((1/t)^v * Real.Gamma v))| ≤
      Real.exp (-(a*t)) * (K*((1/t)^(v+d) * Real.Gamma (v+d))) := by
  let E := fun u : ℝ => (h u - b*u^(v-1)) * Real.exp (-(t*u))
  let B := fun u : ℝ => K*(u^(v+d-1)*Real.exp (-(t*u)))
  have hiB : IntegrableOn B (Ioi 0) := (kernel_integrable (add_pos hv hd) ht).const_mul K
  have bound : ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)), ‖E u‖ ≤ B u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simpa only [E,B,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),mul_assoc] using
      mul_le_mul_of_nonneg_right (he u hu) (exp_pos (-(t*u))).le
  have hiE : IntegrableOn E (Ioi 0) := hiB.mono' (by
    apply AEStronglyMeasurable.mul _ (by fun_prop)
    apply hh.sub;fun_prop) bound
  have base := kernel_integrable hv ht
  have eq : (∫ u in Ioi (0:ℝ), h u*Real.exp (-(t*u))) =
      (∫ u in Ioi (0:ℝ), E u) + b*((1/t)^v * Real.Gamma v) := by
    rw [← integral_rpow_mul_exp_neg_mul_Ioi hv ht,← integral_const_mul,← integral_add hiE (base.const_mul b)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _;dsimp [E];ring
  have z := norm_integral_le_of_norm_le hiB bound
  have eb : (∫ u in Ioi (0:ℝ), B u) = K*((1/t)^(v+d)*Real.Gamma (v+d)) := by
    simp only [B,integral_const_mul,integral_rpow_mul_exp_neg_mul_Ioi (add_pos hv hd) ht]
  rw [eb,Real.norm_eq_abs] at z
  unfold cutContribution
  rw [eq,mul_add,add_sub_cancel_right,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left z (exp_pos _).le
end

section
def moment (n : ℕ) (z : ℂ) (x : ℝ) := (x : ℂ)^n * Complex.exp (z*x)

theorem moment_norm (n : ℕ) (z : ℂ) {x : ℝ} (hx : 0≤x) :
    ‖moment n z x‖ = x^n * Real.exp (z.re*x) := by
  simp [moment,norm_mul,norm_pow,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]

theorem moment_integrable (n : ℕ) {z : ℂ} (hz : z.re < 0) :
    IntegrableOn (moment n z) (Ioi 0) := by
  have h := kernel_integrable (v:=(n:ℝ)+1) (t:= -z.re) (by positivity) (neg_pos.mpr hz)
  apply h.mono' (by unfold moment;fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [moment_norm n z hx.le]
  simp only [add_sub_cancel_right,Real.rpow_natCast,neg_mul,neg_neg,le_refl]

theorem moment_vanish (n : ℕ) {z : ℂ} (hz : z.re < 0) :
    Tendsto (moment n z) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) (-z.re) (neg_pos.mpr hz)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  simp only [moment_norm n z hx,Real.rpow_natCast,neg_neg]

theorem moment_integral (n : ℕ) {z : ℂ} (hz : z.re < 0) :
    ∫ x in Ioi (0:ℝ), moment n z x = (n.factorial:ℂ)/(-z)^(n+1) := by
  have hne : z≠0 := by intro h; simpa [h] using hz
  induction n with
  | zero =>
    simp only [moment,pow_zero,one_mul,integral_exp_mul_complex_Ioi hz,Nat.factorial_zero,
      Nat.cast_one,Nat.zero_add,pow_one,Complex.ofReal_zero,mul_zero,Complex.exp_zero,div_neg,neg_div]
  | succ n ih =>
    let u := fun x : ℝ => (x:ℂ)^(n+1)
    let v := fun x : ℝ => Complex.exp (z*x)
    let du := fun x : ℝ => ((n+1:ℕ):ℂ)*(x:ℂ)^n
    let dv := fun x : ℝ => z*Complex.exp (z*x)
    have hu (x : ℝ) : HasDerivAt u (du x) x := by
      simpa [u,du] using! ((hasDerivAt_pow (n+1) (x:ℂ)).comp_ofReal)
    have hv (x : ℝ) : HasDerivAt v (dv x) x := by
      simpa [v,dv,mul_comm] using! ((((hasDerivAt_id (x:ℂ)).const_mul z).cexp).comp_ofReal)
    have p : u*dv = fun x => z*moment (n+1) z x := by funext x; dsimp [u,dv,moment];ring
    have q : du*v = fun x => ((n+1:ℕ):ℂ)*moment n z x := by funext x; dsimp [du,v,moment];ring
    have hz0 : Tendsto (u*v) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hc : Continuous (u*v) := by dsimp [u,v];fun_prop
      simpa [u,v,Pi.mul_apply] using hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
    have h := integral_Ioi_mul_deriv_eq_deriv_mul (fun x _ => hu x) (fun x _ => hv x)
      (p ▸ (moment_integrable (n+1) hz).const_mul z) (q ▸ (moment_integrable n hz).const_mul _)
      hz0 (moment_vanish (n+1) hz)
    change (∫ x in Ioi (0:ℝ), (u*dv) x) = (0:ℂ)-0-∫ x in Ioi (0:ℝ), (du*v) x at h
    rw [p,q,integral_const_mul,integral_const_mul,ih] at h
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ (-z) (n+1)]
    field_simp [hne] at h ⊢
    linear_combination h

theorem pole_transform (a : ℝ) (n : ℕ) (w : ℂ) (hw : -a < w.im) :
    forward (poleProfile a n) w = (n.factorial:ℂ)/((a:ℂ)-Complex.I*w)^(n+1) := by
  let z := -(a:ℂ)+Complex.I*w
  have hz : z.re < 0 := by simp [z,Complex.mul_re];linarith
  have eq (t : ℝ) : poleProfile a n t * Complex.exp (Complex.I*w*t) =
      (Ioi (0:ℝ)).indicator (moment n z) t := by
    by_cases ht : t ∈ Ioi (0:ℝ)
    · simp only [poleProfile,indicator_of_mem ht,moment,mul_assoc,← Complex.exp_add]
      congr 2; dsimp [z];ring
    · simp only [poleProfile,indicator_of_notMem ht,zero_mul]
  simp only [forward,eq,integral_indicator measurableSet_Ioi,moment_integral n hz]
  rw [show -z = (a:ℂ) - Complex.I*w by dsimp [z];ring]
end

section
theorem transform_scale (f : ℝ → ℂ) (w : ℝ) :
    𝓕 f w = forward f ((-2*π*w : ℝ):ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  change cexp _ * f x = f x * cexp _
  rw [mul_comm _ (f x)]
  congr 2
  push_cast;ring

theorem gauss_inverse (f : ℝ → ℂ) (hf : Integrable f) (t : ℝ) (ht : ContinuousAt f t) :
    Tendsto (fun c => damped (fun w : ℝ => forward f w) c t) atTop (𝓝 (f t)) := by
  apply (Real.tendsto_integral_gaussian_smul' hf ht).congr'
  filter_upwards [Ioi_mem_atTop (0:ℝ)] with c hc
  let G := fun w : ℝ => cexp (- c⁻¹ * ‖w‖ ^ 2 + 2 * π * I * ⟪t,w⟫)
  have hG : Integrable G := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by simpa using (inv_pos.mpr (show 0 < c from hc))) _ t
  have swap := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hG hf
  calc
    _ = ∫ w : ℝ, 𝓕 G w • f w := by
      congr with w
      dsimp only [G]
      rw [fourier_gaussian_innerProductSpace' (by simpa)]
      simp only [Complex.ofReal_inv]
      simp only [div_eq_mul_inv, inv_inv]
      congr 2 <;> ring_nf
    _ = ∫ w : ℝ, G w • 𝓕 f w := by simpa using! swap
    _ = _ := by
      unfold damped
      apply integral_congr_ae;filter_upwards with w
      rw [transform_scale];rfl

theorem inverse_eq (f : ℝ → ℂ) (hf : Integrable f) (t : ℝ) (ht : ContinuousAt f t) :
    inverse (fun w : ℝ => forward f w) t = f t := (gauss_inverse f hf t ht).limUnder_eq
end

section
theorem recover_rates (a v d : ℝ) (C : ℂ) (f : ℝ → ℂ) (hC : C≠0) (hd : 0 < d)
    (h : hasTail a v C d f) :
    Tendsto (fun t => -Real.log ‖f t‖ / t) atTop (𝓝 a) ∧
    Tendsto (fun t => -(Real.log ‖f t‖+a*t)/Real.log t) atTop (𝓝 v) ∧
    Tendsto (normalized a v f) atTop (𝓝 C) := by
  have he : Tendsto (fun t => normalized a v f t-C) atTop (𝓝 0) :=
    h.trans_tendsto (tendsto_rpow_neg_atTop hd)
  have hn : Tendsto (normalized a v f) atTop (𝓝 C) := by simpa using he.add_const C
  have hnlog : Tendsto (fun t => Real.log ‖normalized a v f t‖) atTop (𝓝 (Real.log ‖C‖)) :=
    (Real.continuousAt_log (norm_ne_zero_iff.mpr hC)).tendsto.comp hn.norm
  have hz := hn.eventually_ne hC
  have eq : ∀ᶠ t : ℝ in atTop, Real.log ‖normalized a v f t‖ = a*t + v*Real.log t + Real.log ‖f t‖ := by
    filter_upwards [hz] with t ht
    have hft : f t ≠ 0 := by intro hf; exact ht (by simp [normalized,hf])
    rw [normalized,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr hft),Real.log_exp]
  have ratio : Tendsto (fun t : ℝ => Real.log t/t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have r1 := ((ratio.const_mul v).add_const a).sub (hnlog.div_atTop (tendsto_id (α:=ℝ)))
  have r2 := tendsto_const_nhds (x:=v) |>.sub (hnlog.div_atTop Real.tendsto_log_atTop)
  refine ⟨?_,?_,hn⟩
  · apply (show Tendsto _ atTop (𝓝 a) by simpa using r1).congr'
    filter_upwards [eq,Ioi_mem_atTop (0:ℝ)] with t heq ht
    rw [heq]; change 0 < t at ht; field_simp [ht.ne']; ring
  · apply (show Tendsto _ atTop (𝓝 v) by simpa using r2).congr'
    filter_upwards [eq,Ioi_mem_atTop (1:ℝ)] with t heq ht
    rw [heq];field_simp [(Real.log_pos ht).ne'];ring
end

section
theorem half_transform (a : ℝ) (w : ℂ) (hw : -a < w.im) :
    forward (halfProfile a) w = ((π:ℂ)/((a:ℂ)-Complex.I*w))^(1/2:ℂ) := by
  let z := (a:ℂ)-Complex.I*w
  have hz : 0<z.re := by simp [z,Complex.mul_re];linarith
  let g := fun u : ℝ => Complex.exp (-z*u)/(Real.sqrt u:ℂ)
  have eq (t : ℝ) : halfProfile a t * Complex.exp (Complex.I*w*t) = (Ioi (0:ℝ)).indicator g t := by
    by_cases ht : t ∈ Ioi (0:ℝ)
    · simp only [halfProfile,indicator_of_mem ht,g,div_mul_eq_mul_div,← Complex.exp_add]
      congr 2;dsimp [z];ring
    · simp only [halfProfile,indicator_of_notMem ht,zero_mul]
  simp only [forward,eq,integral_indicator measurableSet_Ioi]
  rw [← integral_comp_rpow_Ioi_of_pos (g:=g) (p:=2) (by norm_num)]
  calc
    _ = ∫ t : ℝ in Ioi 0, (2:ℂ)*Complex.exp (-z*(t:ℂ)^2) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht; have hpos : 0<t := ht
      norm_num [g,Real.sqrt_sq hpos.le,Complex.real_smul]
      field_simp [Complex.ofReal_ne_zero.mpr hpos.ne']
    _ = _ := by rw [integral_const_mul,integral_gaussian_complex_Ioi hz];ring
end

section
theorem mixture_transform (a : ℝ) (h : ℝ → ℝ) (hh : IntegrableOn h (Ioi 0))
    (w : ℂ) (hw : -a < w.im) : forward (mixture a h) w = spectrum a h w := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let z := fun u : ℝ => -(a:ℂ)-u+Complex.I*w
  let K := fun t u : ℝ => (h u:ℂ)*Complex.exp (z u*t)
  have hzr (u : ℝ) : (z u).re = -a-u-w.im := by simp [z,Complex.mul_re]; ring
  have ht : IntegrableOn (fun t : ℝ => Real.exp ((-a-w.im)*t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hint : Integrable (Function.uncurry K) (μ.prod μ) := by
    apply (ht.mul_prod hh.norm).mono'
    · exact (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hh.aestronglyMeasurable.comp_snd).mul
        (by dsimp [z];fun_prop)
    · have pos : ∀ᵐ t ∂μ, t ∈ Ioi (0:ℝ) := ae_restrict_mem measurableSet_Ioi
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).ae pos,
        (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).ae pos] with v htv huv
      rcases v with ⟨t,u⟩
      have ht' : 0<t := htv
      have hu : 0<u := huv
      change ‖(h u:ℂ)*Complex.exp (z u*t)‖ ≤ Real.exp ((-a-w.im)*t)*‖h u‖
      rw [norm_mul,Complex.norm_real,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,hzr,mul_comm _ ‖h u‖]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr; exact mul_le_mul_of_nonneg_right (by linarith [hu]) ht'.le
  have inner (t : ℝ) : (cutContribution a h t:ℂ)*Complex.exp (Complex.I*w*t) = ∫ u in Ioi 0, K t u := by
    unfold cutContribution
    rw [Complex.ofReal_mul,Complex.ofReal_exp,← integral_complex_ofReal (μ:=volume.restrict (Ioi 0)) (f:=fun u : ℝ => h u*Real.exp (-(t*u))),← integral_const_mul,← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _; dsimp [K,z]
    push_cast
    rw [show Complex.exp _ * ((h u:ℂ) * Complex.exp _) * Complex.exp (Complex.I * w * t) =
        (h u:ℂ)*(Complex.exp (-(a*t:ℝ):ℝ) * Complex.exp (-(t*u:ℝ):ℝ) * Complex.exp (Complex.I*w*t)) by push_cast;ring]
    rw [← Complex.exp_add,← Complex.exp_add]
    congr 2;push_cast;ring
  have eq (t : ℝ) : mixture a h t * Complex.exp (Complex.I*w*t) =
      (Ioi (0:ℝ)).indicator (fun v => ∫ u in Ioi 0, K v u) t := by
    by_cases ht' : t ∈ Ioi (0:ℝ)
    · simp only [mixture,indicator_of_mem ht',inner]
    · simp [mixture,ht']
  simp only [forward,eq,integral_indicator measurableSet_Ioi]
  rw [integral_integral_swap hint]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hz : (z u).re < 0 := by rw [hzr];linarith [hu.out]
  simp only [μ,K,integral_const_mul,integral_exp_mul_complex_Ioi hz,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  change (h u:ℂ)*(-1/z u) = _
  have e : (a:ℂ)+u-Complex.I*w = -z u := by dsimp [z];ring
  rw [e,div_neg,neg_div];ring
end

section
theorem slice_bound (h : ℝ → ℝ) (t : ℝ) (ht : 0<t) :
    ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)), ‖h u * Real.exp (-(t*u))‖ ≤ ‖h u‖ := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [norm_mul,Real.norm_eq_abs (Real.exp _),abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le hu.le)))

theorem cut_cont (a : ℝ) (h : ℝ → ℝ) (hh : IntegrableOn h (Ioi 0)) {t : ℝ} (ht : 0<t) :
    ContinuousAt (cutContribution a h) t := by
  unfold cutContribution
  apply ContinuousAt.mul (by fun_prop)
  apply tendsto_integral_filter_of_dominated_convergence (fun u => ‖h u‖)
  · exact .of_forall fun _ => hh.aestronglyMeasurable.mul (by fun_prop)
  · exact (lt_mem_nhds ht).mono fun u hu => slice_bound h u hu
  · exact hh.norm
  · exact .of_forall fun u => (show Continuous (fun v : ℝ => h u * Real.exp (-(v*u))) by fun_prop).continuousAt.tendsto

theorem mixture_cont (a : ℝ) (h : ℝ → ℝ) (hh : IntegrableOn h (Ioi 0)) {t : ℝ} (ht : 0<t) :
    ContinuousAt (mixture a h) t := by
  apply (Complex.continuous_ofReal.continuousAt.comp (cut_cont a h hh ht)).congr
  filter_upwards [lt_mem_nhds ht] with x hx; simp [mixture,hx]

theorem mixture_integrable (a : ℝ) (ha : 0<a) (h : ℝ → ℝ) (hh : IntegrableOn h (Ioi 0)) :
    Integrable (mixture a h) := by
  unfold mixture; rw [integrable_indicator_iff measurableSet_Ioi]
  apply Integrable.ofReal
  let B := ∫ u : ℝ in Ioi 0, ‖h u‖
  have hb := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).mul_const B
  apply hb.mono'
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    exact fun t ht => (cut_cont a h hh ht).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change ‖Real.exp (-(a*t)) * (∫ u : ℝ in Ioi 0, h u*Real.exp (-(t*u)))‖ ≤ Real.exp (-a*t)*B
    rw [norm_mul,Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _),neg_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hh.norm (slice_bound h t ht)) (Real.exp_pos _).le
end

section
theorem inverse_tail_iff (a v d : ℝ) (C : ℂ) (f : ℝ → ℂ) (hf : Integrable f)
    (hc : ∀ᶠ t in atTop, ContinuousAt f t) :
    hasTail a v C d (inverse (fun w : ℝ => forward f w)) ↔ hasTail a v C d f := by
  have he : (fun t => normalized a v (inverse (fun w : ℝ => forward f w)) t-C) =ᶠ[atTop]
      (fun t => normalized a v f t-C) := by
    filter_upwards [hc] with t ht; simp only [normalized,inverse_eq f hf t ht]
  exact ⟨fun h => h.congr' he .rfl,fun h => h.congr' he.symm .rfl⟩

theorem spectral_estimate (a v d b K t : ℝ) (ha : 0<a) (hv : 0<v) (hd : 0<d) (ht : 0<t)
    (h : ℝ → ℝ) (hh : IntegrableOn h (Ioi 0))
    (he : ∀ u > (0:ℝ), |h u-b*u^(v-1)| ≤ K*u^(v+d-1)) :
    ‖inverse (fun w : ℝ => spectrum a h w) t -
      (Real.exp (-(a*t))*(b*((1/t)^v * Real.Gamma v)):ℝ)‖ ≤
        Real.exp (-(a*t))*(K*((1/t)^(v+d)*Real.Gamma (v+d))) := by
  have eq : (fun w : ℝ => spectrum a h w) = fun w : ℝ => forward (mixture a h) w := by
    funext w; exact (mixture_transform a h hh _ (by simpa using ha)).symm
  rw [eq,inverse_eq _ (mixture_integrable a ha h hh) _ (mixture_cont a h hh ht)]
  rw [mixture,indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht),← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact jump_estimate a v d b K t hv hd ht h hh.aestronglyMeasurable he

theorem shifted_transform (b : ℝ) (f : ℝ → ℂ) (w : ℂ) :
    forward (fun t : ℝ => f t * cexp (-I*b*t)) w = forward f (w-b) := by
  apply integral_congr_ae
  filter_upwards with t
  rw [mul_assoc,← Complex.exp_add]
  congr 2;ring
end

section
def atom (a b : ℝ) (n : ℕ) (t : ℝ) := poleProfile a n t * cexp (-I*b*t)

theorem integrable_phase (g : ℝ → ℂ) (hg : Integrable g) (w : ℝ) :
    Integrable (fun t : ℝ => g t * Complex.exp (Complex.I*w*t)) := by
  apply hg.norm.mono' (hg.aestronglyMeasurable.mul (by fun_prop))
  filter_upwards with t
  simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem atom_integrable (a b : ℝ) (n : ℕ) (ha : 0<a) : Integrable (atom a b n) := by
  have hp : Integrable (poleProfile a n) := by
    unfold poleProfile; rw [integrable_indicator_iff measurableSet_Ioi]
    exact moment_integrable n (show (-(a:ℂ)).re < 0 by simpa)
  unfold atom
  simpa only [neg_mul,mul_neg,Complex.ofReal_neg] using (integrable_phase _ hp (-b))

theorem atom_cont (a b : ℝ) (n : ℕ) (t : ℝ) (ht : 0<t) : ContinuousAt (atom a b n) t := by
  have h : Continuous (fun u : ℝ => (u:ℂ)^n * cexp (-(a:ℂ)*u) * cexp (-I*b*u)) := by fun_prop
  apply h.continuousAt.congr
  filter_upwards [lt_mem_nhds ht] with u hu; simp [atom,poleProfile,hu]

theorem rational_inverse {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (n : ι → ℕ) (c : ι → ℂ)
    (ha : ∀ i ∈ s, 0<a i) (t : ℝ) (ht : 0<t) :
    inverse (rationalSpectrum s a b n c) t =
      ∑ i ∈ s, c i * ((t:ℂ)^n i * cexp (-(a i:ℂ)*t) * cexp (-I*b i*t)) := by
  let f := fun u : ℝ => ∑ i ∈ s, c i * atom (a i) (b i) (n i) u
  have hf : Integrable f := integrable_finsetSum _ fun i hi => (atom_integrable _ _ _ (ha i hi)).const_mul _
  have hc : ContinuousAt f t := tendsto_finsetSum s fun i _ => (atom_cont (a i) (b i) (n i) t ht).tendsto.const_mul (c i)
  have eq : rationalSpectrum s a b n c = fun w : ℝ => forward f w := by
    funext w;symm
    change (∫ u : ℝ, (∑ i ∈ s, c i*atom (a i) (b i) (n i) u)*cexp (I*w*u)) = _
    simp only [Finset.sum_mul]
    have eq' (u : ℝ) (i : ι) : c i*atom (a i) (b i) (n i) u * cexp (I*w*u) =
        c i*(atom (a i) (b i) (n i) u * cexp (I*w*u)) := mul_assoc .. 
    simp only [eq']
    rw [integral_finsetSum _ (fun i hi => (integrable_phase _ (atom_integrable (a i) (b i) (n i) (ha i hi)) w).const_mul (c i))]
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_const_mul]
    change c i * forward (fun u => poleProfile (a i) (n i) u * cexp (-I*b i*u)) w = _
    rw [shifted_transform,pole_transform _ _ _ (by simpa using ha i hi)]
    ring
  rw [eq,inverse_eq f hf t hc]
  simp [f,atom,poleProfile,ht]
end

section
theorem full :
    (Integrable oneSided ∧ Integrable (cutIntegers oneSided) ∧
      (∀ᶠ t : ℝ in atTop, oneSided t = (Real.exp (-t):ℂ)) ∧
      (∀ w : ℂ, forward (cutIntegers oneSided) w = forward oneSided w) ∧
      ∀ (s : ℝ → ℂ) (C : ℂ), C ≠ 0 → ¬ Tendsto (fun t => cutIntegers oneSided t * s t) atTop (𝓝 C)) ∧
    (∀ (f : ℝ → ℂ), Integrable f → ∀ t : ℝ, ContinuousAt f t →
      Tendsto (fun c => damped (fun w : ℝ => forward f w) c t) atTop (𝓝 (f t))) ∧
    (∀ (f : ℝ → ℂ), Integrable f → (∀ᶠ t in atTop, ContinuousAt f t) →
      ∀ (a v d : ℝ) (C : ℂ), 0<d → C≠0 →
      (let g := inverse (fun w : ℝ => forward f w)
       (hasTail a v C d g ↔ hasTail a v C d f) ∧
       (hasTail a v C d f → Tendsto (fun t => -Real.log ‖g t‖ / t) atTop (𝓝 a) ∧
        Tendsto (fun t => -(Real.log ‖g t‖+a*t)/Real.log t) atTop (𝓝 v) ∧
        Tendsto (normalized a v g) atTop (𝓝 C)))) ∧
    (∀ (a : ℝ) (n : ℕ) (w : ℂ), -a < w.im →
      forward (poleProfile a n) w = (n.factorial:ℂ)/((a:ℂ)-I*w)^(n+1)) ∧
    (∀ (a : ℝ) (w : ℂ), -a < w.im →
      forward (halfProfile a) w = ((Real.pi:ℂ)/((a:ℂ)-I*w))^(1/2:ℂ)) ∧
    (∀ (m : ℕ) (a b : Fin m → ℝ) (n : Fin m → ℕ) (c : Fin m → ℂ), (∀ i, 0<a i) →
      ∀ t > (0:ℝ), inverse (rationalSpectrum Finset.univ a b n c) t =
        ∑ i, c i * ((t:ℂ)^n i * cexp (-(a i:ℂ)*t) * cexp (-I*b i*t))) ∧
    (∀ (a : ℝ) (h : ℝ → ℝ), IntegrableOn h (Ioi 0) →
      (∀ w : ℂ, -a<w.im → forward (mixture a h) w = spectrum a h w) ∧
      (∀ (v d b K : ℝ), 0<a → 0<v → 0<d →
        (∀ u > (0:ℝ), |h u-b*u^(v-1)| ≤ K*u^(v+d-1)) →
        ∀ t > (0:ℝ), ‖inverse (fun w : ℝ => spectrum a h w) t -
          (Real.exp (-(a*t))*(b*((1/t)^v * Real.Gamma v)):ℝ)‖ ≤
          Real.exp (-(a*t))*(K*((1/t)^(v+d)*Real.Gamma (v+d))))) := by
  refine ⟨⟨one_integrable,one_integrable.congr (cut_ae _).symm,one_tail,cut_forward _,fun s _ hc => cut_no_limit _ s hc⟩,
    gauss_inverse,?_,pole_transform,half_transform,?_,?_⟩
  · intro f hf hc a v d C hd hC
    have e := inverse_tail_iff a v d C f hf hc
    exact ⟨e,fun h => recover_rates a v d C _ hC hd (e.mpr h)⟩
  · intro m a b n c ha t ht
    exact rational_inverse Finset.univ a b n c (fun i _ => ha i) t ht
  · intro a h hh
    exact ⟨mixture_transform a h hh, fun v d b K ha hv hd he t ht =>
      spectral_estimate a v d b K t ha hv hd ht h hh he⟩
end

end OMA.S_mo_415502

theorem OMA.solution : type_of% @OMA.S_mo_415502.main := by
  exact OMA.S_mo_415502.full
