import OMAStatements.S_mo_278606

open Filter InnerProductSpace
open scoped Topology Laplacian

namespace Mo278606Harmonic

private theorem arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  rw [← Complex.tan_arg]
  exact (Real.arctan_tan
    (Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hz))
    (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hz))).symm

private theorem harmonic_arg_ratio_pos {g : ℂ → ℂ} {z : ℂ}
    (hg : AnalyticAt ℂ g z) (hz : 0 < (g z).im) :
    HarmonicAt (fun w ↦ Real.arctan ((g w).re / (g w).im)) z := by
  let h : ℂ → ℂ := fun w ↦ -Complex.I * g w
  have hre (w : ℂ) : (h w).re = (g w).im := by
    simp [h, Complex.mul_re]
  have him (w : ℂ) : (h w).im = -(g w).re := by
    simp [h, Complex.mul_im]
  have hh : AnalyticAt ℂ h z := analyticAt_const.mul hg
  have hslit : h z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by rwa [hre]))
  have hlog : AnalyticAt ℂ (fun w ↦ Complex.log (h w)) z := hh.clog hslit
  have hharm : HarmonicAt (fun w ↦ -(Complex.log (h w)).im) z :=
    by
      have heq : (-(fun w ↦ (Complex.log (h w)).im)) =
          (fun w ↦ -(Complex.log (h w)).im) := by
        funext w
        rfl
      rw [← heq]
      exact hlog.harmonicAt_im.neg
  apply (harmonicAt_congr_nhds (f₂ := fun w ↦ -(Complex.log (h w)).im) ?_).mpr hharm
  have hev : ∀ᶠ w in 𝓝 z, 0 < (g w).im :=
    (Complex.continuous_im.continuousAt.comp hg.continuousAt).preimage_mem_nhds
      (isOpen_Ioi.mem_nhds hz)
  filter_upwards [hev] with w hw
  simp [Complex.log_im, arg_eq_arctan_of_re_pos (show 0 < (h w).re by rwa [hre]),
    hre, him, neg_div, Real.arctan_neg]

theorem harmonic_arctan_re_div_im {g : ℂ → ℂ} {z : ℂ}
    (hg : AnalyticAt ℂ g z) (hz : (g z).im ≠ 0) :
    HarmonicAt (fun w ↦ Real.arctan ((g w).re / (g w).im)) z := by
  rcases lt_or_gt_of_ne hz with hz | hz
  · have hneg := harmonic_arg_ratio_pos (g := fun w ↦ -g w)
      hg.neg (by simpa only [Complex.neg_im, neg_pos] using hz)
    simpa only [Complex.neg_im, Complex.neg_re, neg_div_neg_eq] using hneg
  · exact harmonic_arg_ratio_pos hg hz

private theorem deriv_deriv_affine {f : ℂ → ℝ} (p e : ℂ) (x : ℝ)
    (hf : ContDiffAt ℝ 2 f (p + x • e)) :
    deriv (deriv (fun t : ℝ ↦ f (p + t • e))) x =
      (fderiv ℝ (fderiv ℝ f) (p + x • e) e) e := by
  let line : ℝ → ℂ := fun t ↦ p + t • e
  have hline (t : ℝ) : HasDerivAt line e t := by
    simpa [line] using (((hasDerivAt_id t).smul_const e).const_add p)
  have hnear : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ 2 f (line t) :=
    (hline x).continuousAt.preimage_mem_nhds (hf.eventually (by simp))
  have hfirst : deriv (f ∘ line) =ᶠ[𝓝 x] fun t ↦ fderiv ℝ f (line t) e := by
    filter_upwards [hnear] with t ht
    exact (((ht.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t (hline t)).deriv
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) (line x) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hder := hfd.hasFDerivAt.comp_hasDerivAt x (hline x)
  have happly : HasDerivAt (fun t ↦ fderiv ℝ f (line t) e)
      ((fderiv ℝ (fderiv ℝ f) (line x) e) e) x := by
    simpa [Function.comp_apply, map_zero] using
      hder.clm_apply (hasDerivAt_const x e)
  exact (happly.congr_of_eventuallyEq hfirst).deriv

theorem coordinate_deriv_sum_eq_zero {f : ℂ → ℝ} {u v : ℝ}
    (hf : HarmonicAt f ((u : ℂ) + (v : ℂ) * Complex.I)) :
    deriv (deriv (fun s : ℝ ↦ f ((s : ℂ) + (v : ℂ) * Complex.I))) u +
      deriv (deriv (fun s : ℝ ↦ f ((u : ℂ) + (s : ℂ) * Complex.I))) v = 0 := by
  have hu := deriv_deriv_affine (f := f) ((v : ℂ) * Complex.I) 1 u
    (by simpa [Complex.real_smul, add_comm] using hf.1)
  have hv := deriv_deriv_affine (f := f) (u : ℂ) Complex.I v
    (by simpa [Complex.real_smul] using hf.1)
  rw [show deriv (deriv (fun s : ℝ ↦ f ((s : ℂ) + (v : ℂ) * Complex.I))) u =
      fderiv ℝ (fderiv ℝ f) ((u : ℂ) + (v : ℂ) * Complex.I) 1 1 by
        simpa only [Complex.real_smul, mul_one, add_comm] using hu,
    show deriv (deriv (fun s : ℝ ↦ f ((u : ℂ) + (s : ℂ) * Complex.I))) v =
      fderiv ℝ (fderiv ℝ f) ((u : ℂ) + (v : ℂ) * Complex.I) Complex.I Complex.I by
        simpa only [Complex.real_smul] using hv]
  simpa [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply] using
    hf.2.eq_of_nhds

end Mo278606Harmonic

open Filter
open scoped Topology

namespace Mo278606Angle

noncomputable def angle (f : ℝ → ℝ) (u v : ℝ) : ℝ := Real.arctan (Real.sin v / f u)

noncomputable def angleXX (f : ℝ → ℝ) (u v : ℝ) : ℝ :=
  deriv (fun x => deriv (fun y => angle f y v) x) u

noncomputable def angleYY (f : ℝ → ℝ) (u v : ℝ) : ℝ :=
  deriv (fun x => deriv (fun y => angle f u y) x) v

private theorem denom_pos {x : ℝ} (hx : x ≠ 0) (s : ℝ) : 0 < x ^ 2 + s ^ 2 :=
  add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg s)

private theorem angle_deriv_u {f : ℝ → ℝ} {u v : ℝ}
    (hf : DifferentiableAt ℝ f u) (hu : f u ≠ 0) :
    deriv (fun x => angle f x v) u =
      (-Real.sin v) * deriv f u / (f u ^ 2 + Real.sin v ^ 2) := by
  unfold angle
  have hh := ((hasDerivAt_const u (Real.sin v)).fun_div hf.hasDerivAt hu).arctan
  rw [hh.deriv]
  have hs : 1 + (Real.sin v / f u) ^ 2 ≠ 0 := by positivity
  have hd := (denom_pos hu (Real.sin v)).ne'
  field_simp [hu, hs, hd]
  ring

private theorem angle_deriv_v {f : ℝ → ℝ} {u v : ℝ} (hu : f u ≠ 0) :
    deriv (fun y => angle f u y) v = f u * Real.cos v / (f u ^ 2 + Real.sin v ^ 2) := by
  unfold angle
  have hh := ((Real.hasDerivAt_sin v).div_const (f u)).arctan
  rw [hh.deriv]
  have hs : 1 + (Real.sin v / f u) ^ 2 ≠ 0 := by positivity
  have hd := (denom_pos hu (Real.sin v)).ne'
  field_simp [hu, hs, hd]

private theorem angle_xx {f : ℝ → ℝ} {u v : ℝ}
    (hf : ContDiffAt ℝ 2 f u) (hu : f u ≠ 0) :
    angleXX f u v =
      ((-Real.sin v) * deriv (deriv f) u * (f u ^ 2 + Real.sin v ^ 2) -
        ((-Real.sin v) * deriv f u) * (2 * f u * deriv f u)) /
        (f u ^ 2 + Real.sin v ^ 2) ^ 2 := by
  have hnear : ∀ᶠ x in 𝓝 u, f x ≠ 0 := hf.continuousAt.eventually_ne hu
  have hg : (fun x => deriv (fun y => angle f y v) x) =ᶠ[𝓝 u]
      (fun x => (-Real.sin v) * deriv f x / (f x ^ 2 + Real.sin v ^ 2)) := by
    filter_upwards [hnear, hf.eventually (by simp)] with x hx hfx
    exact angle_deriv_u (hfx.differentiableAt (by decide)) hx
  unfold angleXX
  rw [hg.deriv_eq]
  have hderiv : DifferentiableAt ℝ (deriv f) u :=
    (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have hnum := hderiv.hasDerivAt.const_mul (-Real.sin v)
  have hden := ((hf.differentiableAt (by decide)).hasDerivAt.fun_pow 2).add_const
    (Real.sin v ^ 2)
  have hh := hnum.fun_div hden (denom_pos hu _).ne'
  rw [hh.deriv]
  congr 1
  ring

private theorem angle_yy {f : ℝ → ℝ} {u v : ℝ} (hu : f u ≠ 0) :
    angleYY f u v =
      (-(f u * Real.sin v) * (f u ^ 2 + Real.sin v ^ 2) -
        (f u * Real.cos v) * (2 * Real.sin v * Real.cos v)) /
        (f u ^ 2 + Real.sin v ^ 2) ^ 2 := by
  have hg : (fun x => deriv (fun y => angle f u y) x) =
      (fun x => f u * Real.cos x / (f u ^ 2 + Real.sin x ^ 2)) :=
    funext fun _ => angle_deriv_v hu
  unfold angleYY
  rw [hg]
  have hnum := (Real.hasDerivAt_cos v).const_mul (f u)
  have hden := ((Real.hasDerivAt_sin v).fun_pow 2).const_add (f u ^ 2)
  have hh := hnum.fun_div hden (denom_pos hu _).ne'
  rw [hh.deriv]
  congr 1
  ring

theorem cleared_equation {f : ℝ → ℝ} {u v : ℝ} (hf : ContDiffAt ℝ 2 f u) (hu : f u ≠ 0)
    (hv : Real.sin v ≠ 0) (hzero : angleXX f u v + angleYY f u v = 0) :
    (deriv (deriv f) u + f u) * f u ^ 2 - 2 * f u * deriv f u ^ 2 + 2 * f u +
      (deriv (deriv f) u - f u) * Real.sin v ^ 2 = 0 := by
  rw [angle_xx hf hu, angle_yy hu] at hzero
  rw [← add_div] at hzero
  have hzero' := (div_eq_zero_iff.mp hzero).resolve_right
    (pow_ne_zero 2 (denom_pos hu _).ne')
  have hcos : Real.cos v ^ 2 = 1 - Real.sin v ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq v]
  have hmul : (-Real.sin v) *
      ((deriv (deriv f) u + f u) * f u ^ 2 - 2 * f u * deriv f u ^ 2 + 2 * f u +
        (deriv (deriv f) u - f u) * Real.sin v ^ 2) = 0 := by
    calc
      _ = (-Real.sin v) * deriv (deriv f) u * (f u ^ 2 + Real.sin v ^ 2) -
          ((-Real.sin v) * deriv f u) * (2 * f u * deriv f u) +
          (-(f u * Real.sin v) * (f u ^ 2 + Real.sin v ^ 2) -
            (f u * Real.cos v) * (2 * Real.sin v * Real.cos v)) := by
        calc
          _ = (-Real.sin v) * deriv (deriv f) u * (f u ^ 2 + Real.sin v ^ 2) -
              ((-Real.sin v) * deriv f u) * (2 * f u * deriv f u) +
              (-(f u * Real.sin v) * (f u ^ 2 + Real.sin v ^ 2) -
                2 * f u * Real.sin v * (1 - Real.sin v ^ 2)) := by ring
          _ = _ := by rw [← hcos]; ring
      _ = 0 := hzero'
  exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hv)

theorem deriv_deriv_eq {f : ℝ → ℝ} {u v w : ℝ} (hf : ContDiffAt ℝ 2 f u)
    (hu : f u ≠ 0) (hv : Real.sin v ≠ 0) (hw : Real.sin w ≠ 0)
    (hvw : Real.sin v ^ 2 ≠ Real.sin w ^ 2)
    (hzv : angleXX f u v + angleYY f u v = 0)
    (hzw : angleXX f u w + angleYY f u w = 0) :
    deriv (deriv f) u = f u := by
  have hv' := cleared_equation hf hu hv hzv
  have hw' := cleared_equation hf hu hw hzw
  have h : (deriv (deriv f) u - f u) * (Real.sin v ^ 2 - Real.sin w ^ 2) = 0 := by
    calc
      _ = ((deriv (deriv f) u + f u) * f u ^ 2 - 2 * f u * deriv f u ^ 2 + 2 * f u +
          (deriv (deriv f) u - f u) * Real.sin v ^ 2) -
          ((deriv (deriv f) u + f u) * f u ^ 2 - 2 * f u * deriv f u ^ 2 + 2 * f u +
          (deriv (deriv f) u - f u) * Real.sin w ^ 2) := by ring
      _ = 0 := by rw [hv', hw', sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hvw))

/-- The pencil angle fails the harmonic equation at a nonzero stationary value of the profile. -/
theorem no_stationary {f : ℝ → ℝ} {u v w : ℝ} (hf : ContDiffAt ℝ 2 f u)
    (hu : f u ≠ 0) (hs : deriv f u = 0) (hv : Real.sin v ≠ 0) (hw : Real.sin w ≠ 0)
    (hvw : Real.sin v ^ 2 ≠ Real.sin w ^ 2)
    (hzv : angleXX f u v + angleYY f u v = 0)
    (hzw : angleXX f u w + angleYY f u w = 0) : False := by
  have he := deriv_deriv_eq hf hu hv hw hvw hzv hzw
  have eq := cleared_equation hf hu hv hzv
  rw [he, hs] at eq
  have hprod : f u * (2 * f u ^ 2 + 2) = 0 := by
    calc
      _ = (f u + f u) * f u ^ 2 - 2 * f u * 0 ^ 2 + 2 * f u +
          (f u - f u) * Real.sin v ^ 2 := by ring
      _ = 0 := eq
  exact (ne_of_gt (show 0 < 2 * f u ^ 2 + 2 by positivity))
    ((mul_eq_zero.mp hprod).resolve_left hu)

/-- The square of a nonzero continuous periodic function has a positive maximum. -/
theorem exists_maximum_nonzero {f : ℝ → ℝ} (hf : Continuous f) {T : ℝ} (hT : 0 < T)
    (hperiod : Function.Periodic f T) (hnonzero : ∃ x, f x ≠ 0) :
    ∃ u, f u ≠ 0 ∧ IsLocalMax (fun x => f x ^ 2) u := by
  let g : ℝ → ℝ := fun x => f x ^ 2
  have hgp : Function.Periodic g T := fun x => by simp only [g, hperiod x]
  have hgc : Continuous g := hf.pow 2
  have hne : (Set.Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT.le⟩
  obtain ⟨u, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hgc.continuousOn
  have hglobal (x : ℝ) : g x ≤ g u := by
    have hx : g x ∈ g '' Set.Icc (0 : ℝ) T := by
      have hset : g '' Set.Icc (0 : ℝ) T = Set.range g := by
        simpa only [zero_add] using hgp.image_Icc hT 0
      rw [hset]
      exact ⟨x, rfl⟩
    obtain ⟨y, hy, heq⟩ := hx
    exact heq ▸ hmax hy
  obtain ⟨x, hx⟩ := hnonzero
  have hu : f u ≠ 0 := by
    intro hu
    have hh : f x ^ 2 ≤ f u ^ 2 := hglobal x
    rw [hu, zero_pow (by decide)] at hh
    exact (not_lt.mpr hh) (sq_pos_of_ne_zero hx)
  exact ⟨u, hu, Filter.Eventually.of_forall hglobal⟩

theorem stationary_of_maximum_square {f : ℝ → ℝ} {u : ℝ} (hu : f u ≠ 0)
    (hf : DifferentiableAt ℝ f u) (hmax : IsLocalMax (fun x => f x ^ 2) u) :
    deriv f u = 0 := by
  have hgderiv := hmax.deriv_eq_zero
  have hfderiv := (hf.hasDerivAt.fun_pow 2).deriv
  have hmul : (2 * f u) * deriv f u = 0 := by
    change deriv (fun x => f x ^ 2) u = 0 at hgderiv
    change deriv (fun x => f x ^ 2) u = _ at hfderiv
    rw [hgderiv] at hfderiv
    simpa using hfderiv.symm
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hu)

end Mo278606Angle

open Filter Set InnerProductSpace
open scoped Topology Laplacian

namespace OMA.S_mo_278606

private noncomputable def ratio (T : Profile) (u : ℝ) : ℝ := T.height u / T.radius u

private theorem ratio_ne (T : Profile) (u : ℝ) (h : ratio T u ≠ 0) : T.height u ≠ 0 := by
  intro hz
  exact h (by simp [ratio, hz])

private theorem section_relation {T : Profile} {S : SphereMap T}
    (hs : MatchesSections T S) (p : ℂ) (hp : T.height p.re ≠ 0) :
    T.height p.re * (S.map p).2.1 =
      (T.radius p.re * Real.sin p.im) * (S.map p).2.2 := by
  let a := T.height p.re
  let b := -(T.radius p.re * Real.sin p.im)
  have hplane : p ∈ T.surface ⁻¹' axisPlane a b := by
    change a * (T.radius p.re * Real.sin p.im) + b * T.height p.re = 0
    dsimp [a, b]
    ring
  have himage : S.map p ∈ S.map '' (T.surface ⁻¹' axisPlane a b) := ⟨p, hplane, rfl⟩
  rw [hs a b (Or.inl hp)] at himage
  have h := himage.2
  change a * (S.map p).2.1 + b * (S.map p).2.2 = 0 at h
  dsimp [a, b] at h
  linarith

private theorem sphere_z_ne {T : Profile} {S : SphereMap T}
    (hs : MatchesSections T S) (p : ℂ) (hp : T.height p.re ≠ 0)
    (hoff : ¬ onAxis (S.map p)) : (S.map p).2.2 ≠ 0 := by
  intro hz
  apply hoff
  refine ⟨?_, hz⟩
  have he := section_relation hs p hp
  rw [hz, mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left hp

private theorem not_pole {T : Profile} (S : SphereMap T) (p : ℂ)
    (hz : (S.map p).2.2 ≠ 0) : (S.map p).1 ≠ -1 := by
  intro h
  have hs := S.mem_sphere p
  change (S.map p).1 ^ 2 + (S.map p).2.1 ^ 2 + (S.map p).2.2 ^ 2 = 1 at hs
  rw [h] at hs
  nlinarith [sq_nonneg (S.map p).2.1, sq_pos_of_ne_zero hz]

private theorem stereo_ratio {T : Profile} {S : SphereMap T}
    (hs : MatchesSections T S) (p : ℂ) (hp : T.height p.re ≠ 0)
    (hG : (stereo (S.map p)).im ≠ 0) :
    (stereo (S.map p)).re / (stereo (S.map p)).im =
      Real.sin p.im / ratio T p.re := by
  change (S.map p).2.2 / (1 + (S.map p).1) ≠ 0 at hG
  have hz : (S.map p).2.2 ≠ 0 := fun h => hG (by simp [h])
  have hx : 1 + (S.map p).1 ≠ 0 := fun h => not_pole S p hz (by linarith)
  have hr : T.radius p.re ≠ 0 := (T.radius_pos p.re).ne'
  have he := section_relation hs p hp
  change ((S.map p).2.1 / (1 + (S.map p).1)) /
      ((S.map p).2.2 / (1 + (S.map p).1)) = Real.sin p.im / (T.height p.re / T.radius p.re)
  rw [div_div_div_cancel_right₀ hx, div_div_eq_mul_div]
  apply (div_eq_div_iff hz hp).2
  linear_combination he

private theorem angle_harmonic {T : Profile} {S : SphereMap T} (hs : MatchesSections T S)
    (u v : ℝ) (hu : ratio T u ≠ 0) (hv : ¬ onAxis (S.map (position u v))) :
    HarmonicAt (fun p : ℂ => Mo278606Angle.angle (ratio T) p.re p.im) (position u v) := by
  let p := position u v
  let g : ℂ → ℂ := fun q => stereo (S.map q)
  have hp : T.height p.re ≠ 0 := ratio_ne T u hu
  have hz := sphere_z_ne hs p hp hv
  have hX := not_pole S p hz
  have hg : AnalyticAt ℂ g p := S.conformal p hX
  have hgi : (g p).im ≠ 0 := by
    change (S.map p).2.2 / (1 + (S.map p).1) ≠ 0
    exact div_ne_zero hz (by intro h; apply hX; linarith)
  have h1 : ∀ᶠ q in 𝓝 p, (g q).im ≠ 0 :=
    (Complex.continuous_im.continuousAt.comp hg.continuousAt).eventually_ne hgi
  have h2 : ∀ᶠ q in 𝓝 p, T.height q.re ≠ 0 :=
    (T.height_continuous.continuousAt.comp Complex.continuous_re.continuousAt).eventually_ne hp
  have hEq : (fun q : ℂ => Mo278606Angle.angle (ratio T) q.re q.im) =ᶠ[𝓝 p]
      (fun q => Real.arctan ((g q).re / (g q).im)) := by
    filter_upwards [h1, h2] with q hq hq'
    exact congrArg Real.arctan (stereo_ratio hs q hq' hq).symm
  exact (harmonicAt_congr_nhds hEq).mpr (Mo278606Harmonic.harmonic_arctan_re_div_im hg hgi)

private theorem two_angles {T : Profile} (S : SphereMap T) (u : ℝ) :
    ∃ v w : ℝ, Real.sin v ≠ 0 ∧ Real.sin w ≠ 0 ∧
      Real.sin v ^ 2 ≠ Real.sin w ^ 2 ∧
      ¬ onAxis (S.map (position u v)) ∧ ¬ onAxis (S.map (position u w)) := by
  let B : Set ℝ := {v | v ∈ Ioo 0 (Real.pi / 2) ∧ onAxis (S.map (position u v))}
  let A := Ioo 0 (Real.pi / 2) \ B
  have hi : A.Infinite :=
    (Ioo_infinite Real.pi_div_two_pos).sdiff (S.axis_finite u)
  obtain ⟨v, hv⟩ := hi.nonempty
  obtain ⟨w, hw⟩ := (hi.sdiff (finite_singleton v)).nonempty
  have hv0 := hv.1.1
  have hv1 := hv.1.2
  have hw0 := hw.1.1.1
  have hw1 := hw.1.1.2
  have hvp := Real.sin_pos_of_pos_of_lt_pi hv0 (lt_trans hv1 (by linarith [Real.pi_pos]))
  have hwp := Real.sin_pos_of_pos_of_lt_pi hw0 (lt_trans hw1 (by linarith [Real.pi_pos]))
  have hneq : Real.sin v ≠ Real.sin w := by
    intro h
    have hvI : v ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_pos], hv1.le⟩
    have hwI : w ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_pos], hw1.le⟩
    exact hw.2 (mem_singleton_iff.mpr (Real.strictMonoOn_sin.injOn hvI hwI h).symm)
  refine ⟨v, w, hvp.ne', hwp.ne', ?_, fun h => hv.2 ⟨hv.1, h⟩,
    fun h => hw.1.2 ⟨hw.1.1, h⟩⟩
  intro h
  apply hneq
  apply (mul_self_inj_of_nonneg hvp.le hwp.le).mp
  simpa only [pow_two] using h

private theorem position_eq (u v : ℝ) :
    position u v = (u : ℂ) + (v : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [position, Complex.mul_re, Complex.mul_im]

/-- The harmonic angle along a line of fixed angular coordinate determines the
local regularity of the height-to-radius ratio. -/
private theorem ratio_smooth_at {T : Profile} (u v : ℝ)
    (hc : Continuous (ratio T)) (hu : ratio T u ≠ 0) (hv : Real.sin v ≠ 0)
    (h : HarmonicAt (fun p : ℂ => Mo278606Angle.angle (ratio T) p.re p.im) (position u v)) :
    ContDiffAt ℝ 2 (ratio T) u := by
  have hline : ContDiffAt ℝ 2 (fun x : ℝ => position x v) u := by
    have hreal : ContDiffAt ℝ 2 ((↑) : ℝ → ℂ) u :=
      Complex.ofRealCLM.contDiff.contDiffAt
    simpa only [position_eq] using hreal.add
      (contDiffAt_const (c := (v : ℂ) * Complex.I))
  have hang : ContDiffAt ℝ 2 (fun x => Mo278606Angle.angle (ratio T) x v) u := by
    simpa only [Function.comp_def, position] using h.1.comp u hline
  have hcos : Real.cos (Mo278606Angle.angle (ratio T) u v) ≠ 0 :=
    (Real.cos_arctan_pos _).ne'
  have htan := (Real.contDiffAt_tan.mpr hcos).comp u hang
  have htanne : Real.tan (Mo278606Angle.angle (ratio T) u v) ≠ 0 := by
    rw [Mo278606Angle.angle, Real.tan_arctan]
    exact div_ne_zero hv hu
  have hquot := (contDiffAt_const (c := Real.sin v)).div htan htanne
  apply hquot.congr_of_eventuallyEq
  filter_upwards [hc.continuousAt.eventually_ne hu] with x hx
  change ratio T x = Real.sin v / Real.tan (Mo278606Angle.angle (ratio T) x v)
  rw [Mo278606Angle.angle, Real.tan_arctan]
  field_simp [hv, hx]

private theorem angle_sum {T : Profile} (u v : ℝ)
    (h : HarmonicAt (fun p : ℂ => Mo278606Angle.angle (ratio T) p.re p.im) (position u v)) :
    Mo278606Angle.angleXX (ratio T) u v + Mo278606Angle.angleYY (ratio T) u v = 0 := by
  have hh := Mo278606Harmonic.coordinate_deriv_sum_eq_zero (u := u) (v := v)
    (by simpa only [← position_eq] using h)
  simpa only [← position_eq, position, Mo278606Angle.angleXX, Mo278606Angle.angleYY] using hh

private theorem disproof : ¬ ∃ (T : Profile) (S : SphereMap T), MatchesSections T S := by
  rintro ⟨T, S, hs⟩
  have hc : Continuous (ratio T) :=
    T.height_continuous.div T.radius_continuous (fun u => (T.radius_pos u).ne')
  have hp : Function.Periodic (ratio T) T.period := by
    intro u
    simp only [ratio, T.radius_periodic u, T.height_periodic u]
  have hn : ∃ u, ratio T u ≠ 0 := by
    obtain ⟨u, hu⟩ := T.height_nonzero
    exact ⟨u, div_ne_zero hu (T.radius_pos u).ne'⟩
  obtain ⟨u, hu, hmax⟩ := Mo278606Angle.exists_maximum_nonzero hc T.period_pos hp hn
  obtain ⟨v, w, hv, hw, hne, hAv, hAw⟩ := two_angles S u
  have hHv := angle_harmonic hs u v hu hAv
  have hHw := angle_harmonic hs u w hu hAw
  have hd := ratio_smooth_at u v hc hu hv hHv
  have hstationary := Mo278606Angle.stationary_of_maximum_square hu
    (hd.differentiableAt (by decide)) hmax
  have hΔv := angle_sum u v hHv
  have hΔw := angle_sum u w hHw
  exact Mo278606Angle.no_stationary hd hu hstationary hv hw hne hΔv hΔw

end OMA.S_mo_278606

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278606.main) := by
  exact OMA.S_mo_278606.disproof
