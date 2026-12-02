import OMAStatements.S_mo_232186

namespace Counter232186

open OMA.S_mo_232186 Complex Filter MeasureTheory Set
open scoped Interval Topology

private noncomputable def phase (b : Bool) : ℂ := if b then Real.pi * I else -(Real.pi * I)
private def unitI (b : Bool) : ℂ := if b then I else -I

private lemma exp_phase (b : Bool) : exp (phase b) = -1 := by
  cases b <;> simp [phase, exp_pi_mul_I, exp_neg_pi_mul_I]

private lemma norm_phase (b : Bool) : ‖phase b‖ = Real.pi := by
  cases b <;> simp [phase, norm_mul, Real.pi_pos.le]

private lemma norm_unitI (b : Bool) : ‖unitI b‖ = 1 := by cases b <;> simp [unitI]

private lemma ray_slit {a : ℝ} (ha : 0 < a) (b : Bool) {x : ℝ} (hx : 0 ≤ x) :
    ray a b x ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases hz : x = 0
  · left; simp [ray, hz, ha]
  · right; cases b <;> simp [ray, direction, mul_im, hz]

private lemma ray_deriv (a : ℝ) (b : Bool) (x : ℝ) :
    HasDerivAt (ray a b) (direction b) x := by
  unfold ray
  convert ((hasDerivAt_id' x).ofReal_comp.mul_const (direction b)).const_add (a:ℂ) using 1 <;> first | rfl | simp

private lemma on_ray {a : ℝ} (ha : 0 < a) {R : ℝ} (hR : 0 ≤ R) (b : Bool)
    (f P : ℂ → ℂ) (hp : ∀ z ∈ slitPlane, HasDerivAt P (f z) z)
    (hc : ContinuousOn f slitPlane) :
    (∫ x in (0:ℝ)..R+a, direction b * f (ray a b x)) =
      P (ray a b (R+a)) - P a := by
  have he : [[(0:ℝ),R+a]] = Icc 0 (R+a) := uIcc_of_le (by linarith)
  have hr : MapsTo (ray a b) [[(0:ℝ),R+a]] slitPlane := by
    intro x hx
    rw [he] at hx
    exact ray_slit ha b hx.1
  have hcont : ContinuousOn (ray a b) [[(0:ℝ), R+a]] := by unfold ray; fun_prop
  have hder (x : ℝ) (hx : x ∈ [[(0:ℝ),R+a]]) :=
    (hp _ (hr hx)).scomp x (ray_deriv a b x)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((continuousOn_const.mul (hc.comp hcont hr)).intervalIntegrable)
  simpa [Function.comp_def, smul_eq_mul, ray] using h

private lemma contour_primitive {a : ℝ} (ha : 0 < a) {R : ℝ} (hR : 0 ≤ R)
    (f P : ℂ → ℂ) (hp : ∀ z ∈ slitPlane, HasDerivAt P (f z) z)
    (hc : ContinuousOn f slitPlane) :
    contour a f R = P (ray a true (R+a)) - P (ray a false (R+a)) := by
  rw [contour, on_ray ha hR true f P hp hc, on_ray ha hR false f P hp hc]
  abel

private noncomputable def liftF (k : ℕ) (w : ℂ) := exp (exp w) * exp w * w^k

private lemma prim (k : ℕ) : ∃ P : ℂ → ℂ, ∀ w, HasDerivAt P (liftF k w) w := by
  have hh : Differentiable ℂ (liftF k) := by unfold liftF; fun_prop
  obtain ⟨P,hP⟩ := hh.isExactOn_univ
  exact ⟨P, fun w => hP w (mem_univ w)⟩

private lemma ray_power {k : ℕ} {P : ℂ → ℂ} (hp : ∀ w, HasDerivAt P (liftF k w) w)
    {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    contour a (fun z => exp z * (log z)^k) R =
    P (log (ray a true (R+a))) - P (log (ray a false (R+a))) := by
  apply contour_primitive ha hR _ (fun z => P (log z))
  · intro z hz
    have hn := slitPlane_ne_zero hz
    convert (hp _).comp z (hasDerivAt_log hz) using 1 <;> first | rfl | (simp [liftF, exp_log hn]; field_simp)
  · have hc : ContinuousOn log slitPlane := fun _ hz => (hasDerivAt_log hz).continuousAt.continuousWithinAt
    exact continuous_exp.continuousOn.mul (hc.pow _)

private noncomputable def vert (a R : ℝ) (b : Bool) (u : ℝ) : ℂ :=
  - (R:ℂ) + (u:ℂ) * ((R+a:ℝ):ℂ) * unitI b

private lemma vert_re (a R u : ℝ) (b : Bool) : (vert a R b u).re = -R := by
  cases b <;> simp [vert, unitI, mul_re]

private lemma vert_end (a R : ℝ) (b : Bool) : vert a R b 1 = ray a b (R+a) := by
  cases b <;> simp [vert, ray, direction, unitI] <;> ring

private lemma endpoint_log {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (b : Bool) :
    log (vert a R b 1) = log (-vert a R b 1) + phase b := by
  cases b
  · have hi : (vert a R false 1).im < 0 := by simp [vert, unitI, mul_im]; linarith
    apply Complex.ext <;> simp [log_re, log_im, phase, arg_neg_eq_arg_add_pi_of_im_neg hi]
  · have hi : 0 < (vert a R true 1).im := by simp [vert, unitI, mul_im]; linarith
    apply Complex.ext <;> simp [log_re, log_im, phase, arg_neg_eq_arg_sub_pi_of_im_pos hi]

private lemma vert_diff {k : ℕ} {P : ℂ → ℂ} (hp : ∀ w, HasDerivAt P (liftF k w) w)
    {a R : ℝ} (hR : 0 < R) (b : Bool) (u : ℝ) :
    HasDerivAt (fun s => P (log (-vert a R b s) + phase b))
      ((((R+a:ℝ):ℂ) * unitI b) * exp (vert a R b u) * (log (-vert a R b u) + phase b)^k) u := by
  let z := vert a R b u
  have hz : -z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by simpa [z, vert_re] using hR))
  have hn := slitPlane_ne_zero hz
  have hv : HasDerivAt (fun s => -vert a R b s) (-(((R+a:ℝ):ℂ) * unitI b)) u := by
    have h := ((((hasDerivAt_id' u).ofReal_comp.mul_const ((R+a:ℝ):ℂ)).mul_const (unitI b)).const_add (-(R:ℂ))).neg
    convert h using 1 <;> first | rfl | simp
  have hd := (hp _).scomp u (((hasDerivAt_log hz).scomp u hv).add_const (phase b))
  have he : exp (log (-z) + phase b) = z := by rw [exp_add, exp_log hn, exp_phase]; ring
  convert hd using 1 <;> try rfl
  change _ = ((-(((R+a:ℝ):ℂ) * unitI b)) * (-z)⁻¹) * liftF k (log (-z) + phase b)
  rw [liftF, he]
  field_simp [hn, show z ≠ 0 by simpa using hn]
  ring

private lemma log_norm_bound {z : ℂ} (hn : 1 ≤ ‖z‖) :
    ‖log z‖ ≤ ‖z‖ + Real.pi := by
  calc ‖log z‖ ≤ |(log z).re| + |(log z).im| := norm_le_abs_re_add_abs_im _
       _ ≤ ‖z‖ + Real.pi := by
         rw [log_re, log_im, abs_of_nonneg (Real.log_nonneg hn)]
         exact add_le_add (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < ‖z‖)]) (abs_arg_le_pi _)

private lemma vert_error {k : ℕ} {P : ℂ → ℂ} (hp : ∀ w, HasDerivAt P (liftF k w) w)
    {a : ℝ} (ha : 0 < a) (b : Bool) :
    Tendsto (fun R : ℝ => P (log (ray a b (R+a))) - P ((Real.log R : ℂ) + phase b))
      atTop (𝓝 0) := by
  let C := (1+a)*(2+a+2*Real.pi)^k
  apply squeeze_zero_norm' (a := fun R : ℝ => C*(R^(k+1)*Real.exp (-R)))
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
    have hr : 0 < R := by linarith
    have hv (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : ‖vert a R b u‖ ≤ 2*R+a := by
      calc ‖vert a R b u‖ ≤ ‖-(R:ℂ)‖ + ‖(u:ℂ)*((R+a:ℝ):ℂ)*unitI b‖ := norm_add_le _ _
           _ ≤ 2*R+a := by
             simp only [norm_neg, norm_mul, norm_unitI, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg hr.le, abs_of_nonneg hu.1, abs_of_nonneg (by linarith : 0 ≤ R+a)]
             nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ R+a by linarith)]
    have hd := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := C*(R^(k+1)*Real.exp (-R))) (fun u _ => (vert_diff hp (a := a) hr b u).hasDerivWithinAt)
    have bound (u : ℝ) (hu : u ∈ Ico (0:ℝ) 1) :
        ‖(((R+a:ℝ):ℂ)*unitI b)*exp (vert a R b u)*(log (-vert a R b u)+phase b)^k‖ ≤
        C*(R^(k+1)*Real.exp (-R)) := by
      have hlow : 1 ≤ ‖-vert a R b u‖ := by
        rw [norm_neg]
        have hb := abs_re_le_norm (vert a R b u)
        rw [vert_re, abs_neg, abs_of_nonneg hr.le] at hb
        exact hR.trans hb
      have hlog : ‖log (-vert a R b u)+phase b‖ ≤ (2+a+2*Real.pi)*R := by
        calc _ ≤ ‖log (-vert a R b u)‖ + ‖phase b‖ := norm_add_le _ _
             _ ≤ (‖-vert a R b u‖+Real.pi)+Real.pi := by rw [norm_phase]; linarith [log_norm_bound hlow]
             _ ≤ _ := by
               rw [norm_neg]
               nlinarith [hv u ⟨hu.1,hu.2.le⟩, mul_nonneg ha.le (sub_nonneg.mpr hR),
                 mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hR)]
      simp only [norm_mul, norm_pow, norm_unitI, mul_one, Complex.norm_exp, vert_re, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ R+a by linarith)]
      calc _ ≤ ((1+a)*R)*Real.exp (-R)*(((2+a+2*Real.pi)*R)^k) := by
                  gcongr
                  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hR)]
           _ = _ := by simp [C, mul_pow, pow_succ]; ring
    have he := hd bound
    rw [← vert_end, endpoint_log ha hr] 
    simpa only [vert, ofReal_zero, zero_mul, add_zero, neg_neg, ← Complex.ofReal_log hr.le] using he
  · simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k+1)).const_mul C

private noncomputable def bridge (r s : ℝ) : ℂ :=
  (Real.log r : ℂ) + ((2*s-1 : ℝ):ℂ) * (Real.pi * I)

private lemma bridgeD {k : ℕ} {P : ℂ → ℂ} (hp : ∀ w, HasDerivAt P (liftF k w) w)
    (r s : ℝ) : HasDerivAt (fun u => P (bridge r u))
      ((2*(Real.pi*I))*liftF k (bridge r s)) s := by
  have hs := ((((hasDerivAt_id' s).const_mul 2).sub_const 1).ofReal_comp.mul_const ((Real.pi:ℂ)*I)).const_add ((Real.log r):ℂ)
  have hh := (hp (bridge r s)).scomp s hs
  simpa [bridge, Function.comp_def, smul_eq_mul, mul_assoc] using hh

private lemma jump_zero {k : ℕ} {P : ℂ → ℂ} (hp : ∀ w, HasDerivAt P (liftF k w) w) :
    Tendsto (fun r : ℝ => P ((Real.log r:ℂ)+phase true) - P ((Real.log r:ℂ)+phase false))
      (𝓝[>] 0) (𝓝 0) := by
  let C := (2*Real.pi)*Real.exp 1*(1+Real.pi)^k
  have htop : Tendsto (fun r : ℝ => -Real.log r) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  apply squeeze_zero_norm' (a := fun r : ℝ => C*((-Real.log r)^k*Real.exp (-(-Real.log r))))
  · filter_upwards [self_mem_nhdsWithin, htop.eventually_ge_atTop 1,
      (show ∀ᶠ r : ℝ in 𝓝[>] 0, r ≤ 1 from eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (by norm_num)))]
      with r hr hl hr1
    have hr0 : 0 < r := hr
    have he (s : ℝ) : ‖exp (bridge r s)‖ = r := by simp [bridge, Complex.norm_exp, mul_re, Real.exp_log hr0]
    have hd := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := C*((-Real.log r)^k*Real.exp (-(-Real.log r)))) (fun s _ => (bridgeD hp r s).hasDerivWithinAt)
    have hb (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) :
        ‖(2*(Real.pi*I))*liftF k (bridge r s)‖ ≤ C*((-Real.log r)^k*Real.exp (-(-Real.log r))) := by
      have hbr : ‖bridge r s‖ ≤ (1+Real.pi)*(-Real.log r) := by
        calc _ ≤ ‖(Real.log r:ℂ)‖ + ‖((2*s-1:ℝ):ℂ)*(Real.pi*I)‖ := norm_add_le _ _
             _ ≤ _ := by
               simp only [norm_mul, norm_real, Real.norm_eq_abs, norm_I, mul_one, abs_of_nonpos (by linarith : Real.log r ≤ 0), abs_of_nonneg Real.pi_pos.le]
               have hh : |2*s-1| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
               nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hh), mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hl)]
      have hExp : ‖exp (exp (bridge r s))‖ ≤ Real.exp 1 := by
        rw [Complex.norm_exp, Real.exp_le_exp]
        exact (re_le_norm _).trans ((he s).le.trans hr1)
      simp only [liftF, norm_mul, norm_pow, he, Complex.norm_ofNat, norm_I, mul_one, norm_real,
        Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le, neg_neg, Real.exp_log hr0]
      calc _ ≤ (2*Real.pi) * (Real.exp 1 * r * (((1+Real.pi)*(-Real.log r))^k)) := by gcongr
           _ = _ := by simp only [C, mul_pow]; ring
    convert hd hb using 1 <;> norm_num [bridge, phase]
  · simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp htop).const_mul C

private noncomputable def density (k : ℕ) (r : ℝ) : ℂ :=
  -(Real.exp (-r) : ℂ) * (((Real.log r:ℂ) + phase true)^k - ((Real.log r:ℂ)+phase false)^k)

private lemma radialD {k : ℕ} {P : ℂ → ℂ} (hp : ∀ w, HasDerivAt P (liftF k w) w)
    {r : ℝ} (hr : 0 < r) (b : Bool) : HasDerivAt (fun s : ℝ => P ((Real.log s:ℂ)+phase b))
      (-(Real.exp (-r):ℂ) * ((Real.log r:ℂ)+phase b)^k) r := by
  have h := (hp _).scomp r (((Real.hasDerivAt_log hr.ne').ofReal_comp).add_const (phase b))
  have he : exp ((Real.log r:ℂ)+phase b) = -(r:ℂ) := by
    rw [exp_add, exp_phase, ← Complex.ofReal_exp, Real.exp_log hr]
    ring
  convert h using 1 <;> try rfl
  simp only [liftF, he, smul_eq_mul, ofReal_inv, ← ofReal_neg, ← ofReal_exp]
  field_simp [hr.ne']
  push_cast
  ring

private lemma base {a : ℝ} (ha : 0 < a) (k : ℕ) (hi : IntegrableOn (density k) (Ioi 0)) :
    Tendsto (contour a (fun z => exp z * (log z)^k)) atTop
      (𝓝 (∫ r in Ioi (0:ℝ), density k r)) := by
  obtain ⟨P,hp⟩ := prim k
  let J := fun r : ℝ => P ((Real.log r:ℂ)+phase true) - P ((Real.log r:ℂ)+phase false)
  have hd {r : ℝ} (hr : 0 < r) : HasDerivAt J (density k r) r := by
    convert (radialD hp hr true).sub (radialD hp hr false) using 1 <;> first | rfl | (unfold density; ring)
  have hlim : Tendsto J atTop (𝓝 (∫ r in Ioi (0:ℝ), density k r)) := by
    apply (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    have hint : IntervalIntegrable (density k) volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr (hi.mono_set (fun _ hx => hx.1))
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hR (fun r hr => hd hr.1)
      hint (jump_zero hp) (hd hR).continuousAt.continuousWithinAt
  have ht := ((vert_error hp ha true).sub (vert_error hp ha false)).add hlim
  simp only [sub_zero, zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  rw [ray_power hp ha hR]
  dsimp [J]
  abel

private lemma gamma_moment :
    (∫ x : ℝ in Ioi 0, (Real.log x : ℂ)*(Real.exp (-x):ℂ)) = -(Real.eulerMascheroniConstant:ℂ) := by
  have hnear : Gamma =ᶠ[𝓝 (1:ℂ)] GammaIntegral := by
    filter_upwards [(continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num : 0 < (1:ℂ).re)] with s hs
    exact Gamma_eq_integral hs
  have h := ((hasDerivAt_GammaIntegral (s := 1) (by norm_num)).congr_of_eventuallyEq hnear).unique
    Complex.hasDerivAt_Gamma_one
  simpa using h

private lemma base_one {a : ℝ} (ha : 0 < a) :
    Tendsto (contour a (fun z => exp z * (log z)^1)) atTop (𝓝 (-2*(Real.pi*I))) := by
  have he : density 1 = fun x : ℝ => (-2*(Real.pi*I))*(Real.exp (-x):ℂ) := by
    funext x; simp [density, phase]; ring
  have hi := ((integrableOn_exp_neg_Ioi 0).ofReal (𝕜 := ℂ)).const_mul (-2*(Real.pi*I))
  have h := base ha 1 (he ▸ hi)
  have hval := Gamma_eq_integral (s := 1) (by norm_num)
  simp [GammaIntegral] at hval
  simp only [he, integral_const_mul, ofReal_exp, ofReal_neg, ← hval, mul_one] at h
  exact h

private lemma base_two {a : ℝ} (ha : 0 < a) :
    Tendsto (contour a (fun z => exp z * (log z)^2)) atTop
      (𝓝 (4*(Real.pi*I)*(Real.eulerMascheroniConstant:ℂ))) := by
  have he : density 2 = fun x : ℝ => (-4*(Real.pi*I))*((Real.log x:ℂ)*(Real.exp (-x):ℂ)) := by
    funext x; simp [density, phase]; ring
  have hi : IntegrableOn (fun x : ℝ => (Real.log x:ℂ)*(Real.exp (-x):ℂ)) (Ioi 0) := by
    by_contra hn
    have h := gamma_moment
    rw [integral_undef hn] at h
    have hh := congrArg Complex.re h
    simp at hh
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have h := base ha 2 (he ▸ (hi.const_mul _))
  rw [he, integral_const_mul, gamma_moment] at h
  convert h using 2 <;> ring

private noncomputable def term (m k : ℕ) (z : ℂ) := exp z / z^m * (log z)^k

private lemma term_cont (m k : ℕ) : ContinuousOn (term m k) slitPlane := by
  have hc : ContinuousOn log slitPlane := fun _ hz => (hasDerivAt_log hz).continuousAt.continuousWithinAt
  exact (continuous_exp.continuousOn.div (continuousOn_id.pow m)
    (fun _ hz => pow_ne_zero _ (slitPlane_ne_zero hz))).mul (hc.pow k)

private lemma decay {a : ℝ} (ha : 0 < a) (m k : ℕ) (b : Bool) :
    Tendsto (fun R : ℝ => term m k (ray a b (R+a))) atTop (𝓝 0) := by
  let C := (2+a+Real.pi)^k
  apply squeeze_zero_norm' (a := fun R : ℝ => C*(R^k*Real.exp (-R)))
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
    let z := vert a R b 1
    have hr : 0 ≤ R := by linarith
    have hlo : 1 ≤ ‖z‖ := by
      have hb := abs_re_le_norm z
      rw [show z.re = -R from vert_re _ _ _ _, abs_neg, abs_of_nonneg hr] at hb
      linarith
    have hhi : ‖z‖ ≤ 2*R+a := by
      change ‖-(R:ℂ)+(1:ℝ)*((R+a:ℝ):ℂ)*unitI b‖ ≤ _
      calc _ ≤ ‖-(R:ℂ)‖ + ‖((1:ℝ):ℂ)*((R+a:ℝ):ℂ)*unitI b‖ := norm_add_le _ _
           _ = _ := by simp only [ofReal_one, one_mul, norm_neg, norm_mul, norm_unitI, mul_one,
                         norm_real, Real.norm_eq_abs, abs_of_nonneg hr, abs_of_nonneg (by linarith : 0 ≤ R+a)]; ring
    have hl : ‖log z‖ ≤ (2+a+Real.pi)*R := by
      have := log_norm_bound hlo
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hR), mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hR)]
    rw [← vert_end]
    change ‖term m k z‖ ≤ _
    simp only [term, norm_mul, norm_div, norm_pow, Complex.norm_exp, show z.re = -R from vert_re _ _ _ _]
    calc _ ≤ Real.exp (-R)*(((2+a+Real.pi)*R)^k) := by
               gcongr
               exact div_le_self (Real.exp_nonneg _) (one_le_pow₀ hlo)
         _ = _ := by simp only [C, mul_pow]; ring
  · simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul C

private def Value (a : ℝ) (f : ℂ → ℂ) (v : ℂ) :=
  ContinuousOn f slitPlane ∧ Tendsto (contour a f) atTop (𝓝 v)

private lemma ray_int {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) {f : ℂ → ℂ}
    (hc : ContinuousOn f slitPlane) (b : Bool) :
    IntervalIntegrable (fun x => direction b * f (ray a b x)) volume 0 (R+a) := by
  apply ContinuousOn.intervalIntegrable
  apply continuousOn_const.mul
  apply hc.comp (by unfold ray; fun_prop)
  intro x hx
  rw [uIcc_of_le (by linarith)] at hx
  exact ray_slit ha b hx.1

private lemma Value.add {a : ℝ} (ha : 0 < a) {f g : ℂ → ℂ} {v w : ℂ}
    (hf : Value a f v) (hg : Value a g w) : Value a (fun z => f z + g z) (v+w) := by
  refine ⟨hf.1.add hg.1, (hf.2.add hg.2).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  simp only [contour, mul_add, intervalIntegral.integral_add (ray_int ha hR hf.1 true) (ray_int ha hR hg.1 true),
    intervalIntegral.integral_add (ray_int ha hR hf.1 false) (ray_int ha hR hg.1 false)]
  abel

private lemma Value.scale {a : ℝ} {f : ℂ → ℂ} {v : ℂ} (hf : Value a f v) (c : ℂ) :
    Value a (fun z => c * f z) (c*v) := by
  refine ⟨continuousOn_const.mul hf.1, (hf.2.const_mul c).congr (fun R => ?_)⟩
  simp only [contour, mul_left_comm (direction true) c, mul_left_comm (direction false) c,
    intervalIntegral.integral_const_mul, mul_sub]

private lemma Value.change {a : ℝ} (ha : 0 < a) {f g : ℂ → ℂ} {v w : ℂ} (hf : Value a f v)
    (he : ∀ z ∈ slitPlane, f z = g z) (hv : v = w) : Value a g w := by
  subst w
  refine ⟨hf.1.congr (fun z hz => (he z hz).symm), hf.2.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  have eqi (b : Bool) : (∫ x in (0:ℝ)..R+a, direction b*f (ray a b x)) =
      ∫ x in (0:ℝ)..R+a, direction b*g (ray a b x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact congrArg (fun z => direction b * z) (he _ (ray_slit ha b hx.1))
  rw [contour, contour, eqi true, eqi false]

private lemma deriv_zero {a : ℝ} (ha : 0 < a) (m k : ℕ) (f : ℂ → ℂ)
    (hd : ∀ z ∈ slitPlane, HasDerivAt (term m k) (f z) z) (hc : ContinuousOn f slitPlane) :
    Value a f 0 := by
  refine ⟨hc, ?_⟩
  have h := (decay ha m k true).sub (decay ha m k false)
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR using (contour_primitive ha hR _ _ hd hc).symm

private noncomputable def derivTerm (m k : ℕ) (z : ℂ) := term m k z -
  (m:ℂ)*term (m+1) k z + (k:ℂ)*term (m+1) (k-1) z

private lemma dvalue {a : ℝ} (ha : 0 < a) (m k : ℕ) : Value a (derivTerm m k) 0 := by
  apply deriv_zero ha m k
  · intro z hz
    have hn := slitPlane_ne_zero hz
    have hd := ((hasDerivAt_exp z).div ((hasDerivAt_id' z).pow m) (pow_ne_zero _ hn)).mul ((hasDerivAt_log hz).pow k)
    convert hd using 1 <;> try rfl
    unfold derivTerm term
    cases m <;> simp [pow_succ, hn, Nat.cast_add] <;> field_simp [hn] <;> ring
  · exact ((term_cont _ _).sub (continuousOn_const.mul (term_cont _ _))).add (continuousOn_const.mul (term_cont _ _))

private lemma plain0 {a : ℝ} (ha : 0 < a) : Value a (term 0 0) 0 :=
  (dvalue ha 0 0).change ha (fun z _ => by simp [derivTerm]) rfl

private lemma log0 {a : ℝ} (ha : 0 < a) : Value a (term 0 1) (-2*(Real.pi*I)) := by
  refine ⟨term_cont _ _, ?_⟩
  unfold term
  simpa only [pow_zero, div_one] using base_one ha

private noncomputable def res (j : ℕ) : ℂ := 2*(Real.pi*I)/(j.factorial:ℂ)
private noncomputable def corr (j : ℕ) : ℂ := (harmonic j:ℂ) - Real.eulerMascheroniConstant

private lemma values {a : ℝ} (ha : 0 < a) (j : ℕ) :
    Value a (term (j+1) 0) (res j) ∧ Value a (term (j+1) 1) (res j*corr j) := by
  induction j with
  | zero =>
    have h2 : Value a (term 0 2) (4*(Real.pi*I)*(Real.eulerMascheroniConstant:ℂ)) :=
      ⟨term_cont _ _, by unfold term; simpa only [pow_zero, div_one] using base_two ha⟩
    constructor
    · apply ((dvalue ha 0 1).add ha ((log0 ha).scale (-1))).change ha
      · intro z _; simp [derivTerm]
      · simp [res]
    · apply (((dvalue ha 0 2).add ha (h2.scale (-1))).scale (1/2)).change ha
      · intro z _; simp [derivTerm]
      · simp [res, corr]; ring
  | succ j ih =>
    have hn : (j:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j)
    have hf : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    have hnew : Value a (term (j+1+1) 0) (res (j+1)) := by
      apply ((ih.1.add ha ((dvalue ha (j+1) 0).scale (-1))).scale ((j:ℂ)+1)⁻¹).change ha
      · intro z _; simp [derivTerm]; field_simp [hn]
      · simp [res, Nat.factorial_succ]; field_simp [hn, hf]
    refine ⟨hnew, ?_⟩
    apply (((ih.2.add ha hnew).add ha ((dvalue ha (j+1) 1).scale (-1))).scale ((j:ℂ)+1)⁻¹).change ha
    · intro z _; simp [derivTerm]; field_simp [hn]
    · simp [res, corr, harmonic_succ, Nat.factorial_succ]; field_simp [hn, hf]; ring

private lemma assemble {t : ℝ} (ht : 0 < t) (m : ℕ) {u v : ℂ}
    (hp : Value t (term m 0) u) (hl : Value t (term m 1) v) :
    Tendsto (fun R => ((t:ℂ)^m/(2*t))*contour t
      (fun w => exp w/w^m*(log w-Real.log t)) R) atTop
      (𝓝 (((t:ℂ)^m/(2*t))*(v-(Real.log t:ℂ)*u))) := by
  have h : Value t (fun w => exp w/w^m*(log w-Real.log t)) (v-(Real.log t:ℂ)*u) := by
    apply (hl.add ht (hp.scale (-(Real.log t:ℂ)))).change ht
    · intro z _; simp [term]; ring
    · ring
  exact h.2.const_mul _


end Counter232186

open Counter232186 Complex Filter OMA.S_mo_232186
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_232186.main := by
  intro m t ht
  have hn : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  cases m with
  | zero =>
    convert assemble ht 0 (plain0 ht) (log0 ht) using 2
    simp
    ring
  | succ j =>
    obtain ⟨hp,hl⟩ := values ht j
    convert assemble ht (j+1) hp hl using 2
    simp [res, corr, pow_succ]
    field_simp [hn]

