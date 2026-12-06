import OMAStatements.S_mo_166031

open scoped Manifold

namespace OMA.S_mo_166031

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def roundVelocity (p v : E) (t : ℝ) : E :=
  (-(‖v‖ * Real.sin (t * ‖v‖))) • p + Real.cos (t * ‖v‖) • v

@[simp] theorem roundCurve_zero (p v : E) : roundCurve p v 0 = p := by
  simp [roundCurve]

@[simp] theorem roundVelocity_zero (p v : E) : roundVelocity p v 0 = v := by
  simp [roundVelocity]

theorem roundCurve_hasDerivAt (p v : E) (t : ℝ) :
    HasDerivAt (roundCurve p v) (roundVelocity p v t) t := by
  by_cases hz : v = 0
  · subst v
    have hc : roundCurve p (0 : E) = fun _ : ℝ ↦ p := by
      funext x
      simp [roundCurve]
    rw [hc]
    simpa [roundVelocity] using (hasDerivAt_const t p)
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have harg : HasDerivAt (fun x : ℝ ↦ x * ‖v‖) ‖v‖ t := by
    simpa using (hasDerivAt_id t).mul_const ‖v‖
  have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (x * ‖v‖))
      (-(‖v‖ * Real.sin (t * ‖v‖))) t := by
    have hc : -Real.sin (t * ‖v‖) * ‖v‖ = -(‖v‖ * Real.sin (t * ‖v‖)) := by ring
    simpa only [hc] using harg.cos
  have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (x * ‖v‖) / ‖v‖)
      (Real.cos (t * ‖v‖)) t := by
    simpa only [mul_div_cancel_right₀ _ hn] using harg.sin.div_const ‖v‖
  exact (hcos.smul_const p).add (hsin.smul_const v)

theorem roundVelocity_hasDerivAt (p v : E) (t : ℝ) :
    HasDerivAt (roundVelocity p v) ((-‖v‖ ^ 2) • roundCurve p v t) t := by
  by_cases hz : v = 0
  · subst v
    have hc : roundVelocity p (0 : E) = fun _ : ℝ ↦ 0 := by
      funext x
      simp [roundVelocity]
    rw [hc]
    simpa using (hasDerivAt_const t (0 : E))
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have harg : HasDerivAt (fun x : ℝ ↦ x * ‖v‖) ‖v‖ t := by
    simpa using (hasDerivAt_id t).mul_const ‖v‖
  have hleft : HasDerivAt (fun x : ℝ ↦ -(‖v‖ * Real.sin (x * ‖v‖)))
      ((-‖v‖ ^ 2) * Real.cos (t * ‖v‖)) t := by
    have hcoef : -(‖v‖ * (Real.cos (t * ‖v‖) * ‖v‖)) =
        -(‖v‖ ^ 2 * Real.cos (t * ‖v‖)) := by ring
    simpa only [neg_mul, hcoef] using harg.sin.const_mul (-‖v‖)
  have hright : HasDerivAt (fun x : ℝ ↦ Real.cos (x * ‖v‖))
      ((-‖v‖ ^ 2) * (Real.sin (t * ‖v‖) / ‖v‖)) t := by
    have hcoef : -Real.sin (t * ‖v‖) * ‖v‖ =
        (-‖v‖ ^ 2) * (Real.sin (t * ‖v‖) / ‖v‖) := by
      field_simp [hn]
    simpa only [hcoef] using harg.cos
  rw [roundCurve, smul_add, smul_smul, smul_smul]
  exact (hleft.smul_const p).add (hright.smul_const v)

private theorem orthogonal_combo_norm_sq {p v : E} (hp : ‖p‖ = 1)
    (hv : inner ℝ p v = 0) (a b : ℝ) :
    ‖a • p + b • v‖ ^ 2 = a ^ 2 + b ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real]
  simp [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
    real_inner_smul_right, hv, hp]

theorem roundCurve_unit {p v : E} (hp : ‖p‖ = 1)
    (hv : inner ℝ p v = 0) (t : ℝ) : ‖roundCurve p v t‖ = 1 := by
  by_cases hz : v = 0
  · subst v
    simpa [roundCurve] using hp
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hsq : ‖roundCurve p v t‖ ^ 2 = 1 := by
    rw [roundCurve, orthogonal_combo_norm_sq hp hv, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hn)]
    linarith [Real.sin_sq_add_cos_sq (t * ‖v‖)]
  nlinarith [norm_nonneg (roundCurve p v t)]

theorem roundVelocity_energy {p v : E} (hp : ‖p‖ = 1)
    (hv : inner ℝ p v = 0) (t : ℝ) : ‖roundVelocity p v t‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [roundVelocity, orthogonal_combo_norm_sq hp hv]
  calc
    _ = ‖v‖ ^ 2 * (Real.sin (t * ‖v‖) ^ 2 + Real.cos (t * ‖v‖) ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

theorem roundCurve_mem_sphere {p v : E} (hp : ‖p‖ = 1)
    (hv : inner ℝ p v = 0) (t : ℝ) : roundCurve p v t ∈ Metric.sphere (0 : E) 1 := by
  simpa [Metric.mem_sphere, dist_zero_right] using roundCurve_unit hp hv t

theorem tangentProjection_tangent {p : E} (hp : ‖p‖ = 1) (w : E) :
    inner ℝ p (tangentProjection p w) = 0 := by
  simp [tangentProjection, inner_sub_right, real_inner_smul_right,
    hp]

theorem tangentProjection_radial {p : E} (hp : ‖p‖ = 1) (a : ℝ) :
    tangentProjection p (a • p) = 0 := by
  simp [tangentProjection, real_inner_smul_right, hp]

theorem roundCurve_zeroCovariantAcceleration {p v : E} (hp : ‖p‖ = 1)
    (hv : inner ℝ p v = 0) (t : ℝ) :
    tangentProjection (roundCurve p v t) (deriv (roundVelocity p v) t) = 0 := by
  rw [(roundVelocity_hasDerivAt p v t).deriv]
  exact tangentProjection_radial (roundCurve_unit hp hv t) _

/-- The differential of the sphere inclusion identifies its standard manifold
tangent space with the ambient orthogonal complement of the radius. -/
theorem sphereTangent_iff {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (p : Metric.sphere (0 : E) 1) (v : E) :
    (∃ w : TangentSpace (𝓡 n) p,
      mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : E) 1 → E) p w = v) ↔
      inner ℝ (p : E) v = 0 := by
  change v ∈ LinearMap.range
      (mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : E) 1 → E) p).toLinearMap ↔ _
  rw [range_mvfderiv_subtypeVal]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right

theorem tangentProjection_eq_starProjection [CompleteSpace E] {p : E}
    (hp : ‖p‖ = 1) (w : E) :
    tangentProjection p w = (Submodule.span ℝ ({p} : Set E)).orthogonal.starProjection w := by
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (tangentProjection_tangent hp w)
  · intro q hq
    have hq' := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hq
    rw [tangentProjection, sub_sub_cancel, real_inner_smul_left, hq', mul_zero]

theorem roundCurve_isGeodesic {p v : E} (hp : ‖p‖ = 1) (hv : inner ℝ p v = 0) :
    IsRoundGeodesic (roundCurve p v) (roundVelocity p v) :=
  ⟨roundCurve_unit hp hv, roundCurve_hasDerivAt p v,
    fun t ↦ by
      rw [(roundVelocity_hasDerivAt p v t).deriv]
      exact roundVelocity_hasDerivAt p v t,
    roundCurve_zeroCovariantAcceleration hp hv⟩

private theorem sphereCurve_tangent {c u : ℝ → E} (hc : ∀ t, ‖c t‖ = 1)
    (hd : ∀ t, HasDerivAt c (u t) t) (t : ℝ) : inner ℝ (c t) (u t) = 0 := by
  have hf : (fun x : ℝ ↦ ‖c x‖ ^ 2) = fun _ ↦ 1 := by
    funext x
    rw [hc, one_pow]
  have hh := (hd t).norm_sq
  rw [hf] at hh
  have hz := hh.unique (hasDerivAt_const t (1 : ℝ))
  linarith

private theorem sphereGeodesic_ode {c u : ℝ → E} (h : IsRoundGeodesic c u) (t : ℝ) :
    HasDerivAt u ((-‖u 0‖ ^ 2) • c t) t := by
  rcases h with ⟨hc, hd, hdd, hproj⟩
  have htan := sphereCurve_tangent hc hd
  have hinner : (fun x : ℝ ↦ inner ℝ (c x) (u x)) = fun _ ↦ 0 := funext htan
  have hrad (x : ℝ) : deriv u x = (-‖u x‖ ^ 2) • c x := by
    have hp := sub_eq_zero.mp (hproj x)
    have hi := (hd x).inner ℝ (hdd x)
    rw [hinner] at hi
    have hz := hi.unique (hasDerivAt_const x (0 : ℝ))
    rw [real_inner_self_eq_norm_sq] at hz
    rw [hp, show inner ℝ (c x) (deriv u x) = -‖u x‖ ^ 2 by linarith]
  have hdenergy (x : ℝ) : HasDerivAt (fun y : ℝ ↦ ‖u y‖ ^ 2) 0 x := by
    convert (hdd x).norm_sq using 1
    rw [hrad, real_inner_smul_right, real_inner_comm (c x) (u x), htan, mul_zero, mul_zero]
  have henergy := is_const_of_deriv_eq_zero
    (fun x ↦ (hdenergy x).differentiableAt) (fun x ↦ (hdenergy x).deriv) t 0
  rw [← henergy, ← hrad]
  exact hdd t

theorem roundCurve_geodesic_unique (p v : E) {c u : ℝ → E} (h : IsRoundGeodesic c u)
    (hc₀ : c 0 = p) (hu₀ : u 0 = v) : c = roundCurve p v := by
  let d := fun t ↦ c t - roundCurve p v t
  let w := fun t ↦ u t - roundVelocity p v t
  have hd (t : ℝ) : HasDerivAt d (w t) t :=
    (h.2.1 t).sub (roundCurve_hasDerivAt p v t)
  have hw (t : ℝ) : HasDerivAt w ((-‖v‖ ^ 2) • d t) t := by
    have hh := sphereGeodesic_ode h t
    rw [hu₀] at hh
    show HasDerivAt (u - roundVelocity p v) ((-‖v‖ ^ 2) • d t) t
    rw [show d t = c t - roundCurve p v t from rfl, smul_sub]
    exact hh.sub (roundVelocity_hasDerivAt p v t)
  let energy := fun t ↦ ‖w t‖ ^ 2 + ‖v‖ ^ 2 * ‖d t‖ ^ 2
  have he (t : ℝ) : HasDerivAt energy 0 t := by
    have hh := (hw t).norm_sq.add ((hd t).norm_sq.const_mul (‖v‖ ^ 2))
    have hcoef : 2 * inner ℝ (w t) ((-‖v‖ ^ 2) • d t) +
        ‖v‖ ^ 2 * (2 * inner ℝ (d t) (w t)) = 0 := by
      rw [real_inner_smul_right, real_inner_comm (d t) (w t)]
      ring
    rwa [hcoef] at hh
  have hzero (t : ℝ) : energy t = 0 := by
    rw [is_const_of_deriv_eq_zero
      (fun x ↦ (he x).differentiableAt) (fun x ↦ (he x).deriv) t 0]
    simp [energy, d, w, hc₀, hu₀]
  have hwzero (t : ℝ) : w t = 0 := by
    have hsq : ‖w t‖ ^ 2 = 0 := by
      have hh : ‖w t‖ ^ 2 + ‖v‖ ^ 2 * ‖d t‖ ^ 2 = 0 := hzero t
      have hnonneg := mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖d t‖)
      nlinarith
    exact norm_eq_zero.mp ((pow_eq_zero_iff (by decide)).mp hsq)
  have hdval (t : ℝ) : d t = 0 := by
    rw [is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt)
      (fun x ↦ (hd x).deriv.trans (hwzero x)) t 0]
    simp [d, hc₀]
  funext t
  exact sub_eq_zero.mp (hdval t)

/-- The round exponential is the endpoint at parameter one of the geodesic
with the prescribed initial position and ambient initial tangent. -/
noncomputable def roundExp (p : Metric.sphere (0 : E) 1)
    (v : E) (hv : inner ℝ (p : E) v = 0) : Metric.sphere (0 : E) 1 :=
  ⟨roundCurve p v 1, roundCurve_mem_sphere (mem_sphere_zero_iff_norm.mp p.property) hv 1⟩

theorem roundExp_eq_geodesic_endpoint {p : Metric.sphere (0 : E) 1}
    {v : E} (hv : inner ℝ (p : E) v = 0) {c u : ℝ → E}
    (h : IsRoundGeodesic c u) (hc₀ : c 0 = (p : E)) (hu₀ : u 0 = v) :
    c 1 = (roundExp p v hv : E) :=
  congrFun (roundCurve_geodesic_unique (p : E) v h hc₀ hu₀) 1

end OMA.S_mo_166031

namespace OMA.S_mo_166031

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem projectField_hasDerivAt {γ : ℝ → E} {u : E} {t : ℝ}
    (hd : HasDerivAt γ u t) (v : E) :
    HasDerivAt (fun x ↦ tangentProjection (γ x) v)
      (-(inner ℝ (γ t) v • u + inner ℝ u v • γ t)) t := by
  have hi : HasDerivAt (fun x ↦ inner ℝ (γ x) v) (inner ℝ u v) t := by
    simpa only [inner_zero_right, zero_add] using hd.inner ℝ (hasDerivAt_const t v)
  have hs := hi.smul hd
  have hsub := (hasDerivAt_const t v).sub hs
  change HasDerivAt ((fun _ : ℝ ↦ v) - (fun x ↦ inner ℝ (γ x) v) • γ)
    (-(inner ℝ (γ t) v • u + inner ℝ u v • γ t)) t
  simpa only [zero_sub] using hsub

theorem tangentProjection_of_tangent {p v : E} (hv : inner ℝ p v = 0) :
    tangentProjection p v = v := by simp [tangentProjection, hv]

theorem covariantProjectField_eq_roundCovariantDerivative [CompleteSpace E] {p : E}
    (hp : ‖p‖ = 1) (a b : E) :
    covariantProjectField a b p =
      roundCovariantDerivative p (tangentProjection p a) (fun q ↦ tangentProjection q b) := by
  have hd : HasDerivAt (roundCurve p (tangentProjection p a)) (tangentProjection p a) 0 := by
    simpa only [roundVelocity_zero] using roundCurve_hasDerivAt p (tangentProjection p a) 0
  have hbase : tangentProjection p p = 0 := by simpa using tangentProjection_radial hp 1
  unfold roundCovariantDerivative
  rw [(projectField_hasDerivAt hd b).deriv, roundCurve_zero]
  rw [tangentProjection_eq_starProjection hp, map_neg, map_add, map_smul, map_smul,
    ← tangentProjection_eq_starProjection hp, ← tangentProjection_eq_starProjection hp,
    tangentProjection_of_tangent (tangentProjection_tangent hp a),
    hbase]
  simp [covariantProjectField]

private theorem roundProjectFieldBracket_zero {p a b : E}
    (ha : inner ℝ p a = 0) (hb : inner ℝ p b = 0) :
    roundProjectFieldBracket p a b = 0 := by
  have had : HasDerivAt (roundCurve p a) a 0 := by
    simpa only [roundVelocity_zero] using roundCurve_hasDerivAt p a 0
  have hbd : HasDerivAt (roundCurve p b) b 0 := by
    simpa only [roundVelocity_zero] using roundCurve_hasDerivAt p b 0
  rw [roundProjectFieldBracket, tangentProjection_of_tangent ha,
    tangentProjection_of_tangent hb, (projectField_hasDerivAt had b).deriv,
    (projectField_hasDerivAt hbd a).deriv, roundCurve_zero, roundCurve_zero,
    ha, hb, real_inner_comm b a]
  simp

private theorem roundCovariantDerivative_covariantProjectField [CompleteSpace E]
    {p a b c : E} (hp : ‖p‖ = 1)
    (hb : inner ℝ p b = 0) (hc : inner ℝ p c = 0) :
    roundCovariantDerivative p a (covariantProjectField b c) = (-inner ℝ a c) • b := by
  have hd : HasDerivAt (roundCurve p a) a 0 := by
    simpa only [roundVelocity_zero] using roundCurve_hasDerivAt p a 0
  have hi : HasDerivAt (fun x ↦ -inner ℝ (roundCurve p a x) c) (-inner ℝ a c) 0 := by
    have h : HasDerivAt (fun x ↦ inner ℝ (roundCurve p a x) c) (inner ℝ a c) 0 := by
      simpa only [inner_zero_right, zero_add] using hd.inner ℝ (hasDerivAt_const 0 c)
    simpa only [neg_one_mul] using h.const_mul (-1 : ℝ)
  have hprod := hi.smul (projectField_hasDerivAt hd b)
  rw [roundCurve_zero, hc, neg_zero, zero_smul, zero_add, tangentProjection_of_tangent hb] at hprod
  rw [roundCovariantDerivative, show (fun t ↦ covariantProjectField b c (roundCurve p a t)) =
      (fun t ↦ -inner ℝ (roundCurve p a t) c) •
      (fun t ↦ tangentProjection (roundCurve p a t) b) from rfl,
    hprod.deriv, tangentProjection_eq_starProjection hp, map_smul,
    ← tangentProjection_eq_starProjection hp, tangentProjection_of_tangent hb]

theorem roundCurvatureAt_formula [CompleteSpace E] {p a b c : E} (hp : ‖p‖ = 1)
    (ha : inner ℝ p a = 0) (hb : inner ℝ p b = 0) (hc : inner ℝ p c = 0) :
    roundCurvatureAt p a b c = inner ℝ b c • a - inner ℝ a c • b := by
  rw [roundCurvatureAt, tangentProjection_of_tangent ha, tangentProjection_of_tangent hb,
    roundCovariantDerivative_covariantProjectField hp hb hc,
    roundCovariantDerivative_covariantProjectField hp ha hc,
    roundProjectFieldBracket_zero ha hb]
  have hzero : roundCurve p (0 : E) = fun _ : ℝ ↦ p := by
    funext t
    simp [roundCurve]
  rw [roundCovariantDerivative, hzero]
  simp [tangentProjection]
  abel

theorem roundCurvatureAt_sectional_one [CompleteSpace E] {p a b : E} (hp : ‖p‖ = 1)
    (ha : inner ℝ p a = 0) (hb : inner ℝ p b = 0) (hab : inner ℝ a b = 0)
    (hna : ‖a‖ = 1) (hnb : ‖b‖ = 1) :
    inner ℝ (roundCurvatureAt p a b b) a = 1 := by
  rw [roundCurvatureAt_formula hp ha hb hb, hab]
  simp [hna, hnb]

/-- Explicit orthonormal tangent plane on the real round two-sphere. -/
theorem roundSphereTwo_nonflat :
    ∃ p a b : EuclideanSpace ℝ (Fin 3),
      p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      inner ℝ p a = 0 ∧ inner ℝ p b = 0 ∧
      ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ inner ℝ a b = 0 ∧
      inner ℝ (roundCurvatureAt p a b b) a = 1 := by
  let e (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
  have hn (i : Fin 3) : ‖e i‖ = 1 := by simp [e]
  have ho (i j : Fin 3) (h : i ≠ j) : inner ℝ (e i) (e j) = 0 := by
    simp [e, EuclideanSpace.inner_single_left, h]
  have h01 := ho 0 1 (by decide)
  have h02 := ho 0 2 (by decide)
  have h12 := ho 1 2 (by decide)
  exact ⟨e 0, e 1, e 2, mem_sphere_zero_iff_norm.mpr (hn 0), h01, h02, hn 1, hn 2, h12,
    roundCurvatureAt_sectional_one (hn 0) h01 h02 h12 (hn 1) (hn 2)⟩

end OMA.S_mo_166031

open scoped ContDiff ENat
open Set

namespace OMA.S_mo_166031

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of a positively homogeneous function, after multiplying by the
scaling of its argument directions. -/
theorem iteratedFDeriv_smul_of_homogeneous {f : E → F} {m k : ℕ}
    (hf : ContDiffOn ℝ ∞ f ({0}ᶜ : Set E))
    (hom : ∀ (a : ℝ), 0 < a → ∀ x, x ≠ 0 → f (a • x) = a ^ m • f x)
    {a : ℝ} (ha : 0 < a) {x : E} (hx : x ≠ 0) :
    a ^ k • iteratedFDeriv ℝ k f (a • x) = a ^ m • iteratedFDeriv ℝ k f x := by
  let s : Set E := {0}ᶜ
  have hs : IsOpen s := isClosed_singleton.isOpen_compl
  let L : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E
  have hL (z : E) : L z = a • z := rfl
  have hLs : L ⁻¹' s = s := by
    ext z
    simp [s, hL, ha.ne']
  have hxs : x ∈ s := by simpa [s] using hx
  have hax : a • x ∈ s := by simpa [s, ha.ne'] using hx
  have hLxs : L x ∈ s := by simpa only [hL] using hax
  have hk : (k : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl k
  have hcomp := L.iteratedFDerivWithin_comp_right hf hs.uniqueDiffOn
    (show UniqueDiffOn ℝ (L ⁻¹' s) by rw [hLs]; exact hs.uniqueDiffOn)
    hLxs (i := k) hk
  rw [hLs] at hcomp
  have hhom : EqOn (f ∘ L) (a ^ m • f) s := by
    intro z hz
    exact hom a ha z (by simpa [s] using hz)
  rw [iteratedFDerivWithin_congr hhom hxs k] at hcomp
  rw [iteratedFDerivWithin_const_smul_apply ((hf x hx).of_le hk)
    hs.uniqueDiffOn hxs] at hcomp
  rw [iteratedFDerivWithin_of_isOpen k hs hxs, hL,
    iteratedFDerivWithin_of_isOpen k hs hax] at hcomp
  rw [hcomp]
  ext v
  simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply, hL] using
    ((iteratedFDeriv ℝ k f (a • x)).map_smul_univ (fun _ ↦ a) v).symm

/-- Every derivative of order at least the degree is bounded on the exterior of the
unit ball. The bound on the unit sphere is obtained by compactness. -/
theorem norm_iteratedFDeriv_le_of_homogeneous [ProperSpace E]
    {f : E → F} {m k : ℕ}
    (hf : ContDiffOn ℝ ∞ f ({0}ᶜ : Set E))
    (hom : ∀ (a : ℝ), 0 < a → ∀ x, x ≠ 0 → f (a • x) = a ^ m • f x)
    (hmk : m ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 1 ≤ ‖x‖ → ‖iteratedFDeriv ℝ k f x‖ ≤ C := by
  let s : Set E := {0}ᶜ
  have hs : IsOpen s := isClosed_singleton.isOpen_compl
  have hsub : Metric.sphere (0 : E) 1 ⊆ s := by
    intro x hx
    have hn : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    change x ≠ 0
    intro h
    simp [h] at hn
  have hk : (k : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl k
  have hc : ContinuousOn (iteratedFDeriv ℝ k f) s :=
    (hf.continuousOn_iteratedFDerivWithin (m := k) hk hs.uniqueDiffOn).congr
      (fun _ hx ↦ (iteratedFDerivWithin_of_isOpen k hs hx).symm)
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn
    (hc.mono hsub)
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro x hx
  have ha : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
  let y : E := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := by
    rw [show y = ‖x‖⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ha), inv_mul_cancel₀ ha.ne']
  have hys : y ∈ Metric.sphere (0 : E) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hy
  have hyn : y ≠ 0 := hsub hys
  have hyx : ‖x‖ • y = x := by
    rw [show y = ‖x‖⁻¹ • x from rfl, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have hscale := congrArg norm (iteratedFDeriv_smul_of_homogeneous hf hom (k := k) ha hyn)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg ha.le _), abs_of_nonneg (pow_nonneg ha.le _), hyx] at hscale
  apply le_of_mul_le_mul_left ?_ (pow_pos ha k)
  calc
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ k f x‖ = ‖x‖ ^ m * ‖iteratedFDeriv ℝ k f y‖ := hscale
    _ ≤ ‖x‖ ^ k * ‖iteratedFDeriv ℝ k f y‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx hmk) (norm_nonneg _)
    _ ≤ ‖x‖ ^ k * max B 0 :=
      mul_le_mul_of_nonneg_left ((hB y hys).trans (le_max_left _ _)) (pow_nonneg ha.le _)

end OMA.S_mo_166031

open scoped ContDiff Classical

namespace OMA.S_mo_166031

open FormalMultilinearSeries

private noncomputable def radialCoeff (j n : ℕ) : ℝ :=
  (-1) ^ n / ((2 * n + j).factorial : ℝ)

private theorem radialSeries_radius (j : ℕ) :
    (ofScalars ℝ (radialCoeff j)).radius = ⊤ := by
  apply radius_eq_top_of_summable_norm
  intro r
  refine (Real.summable_pow_div_factorial (r : ℝ)).of_nonneg_of_le
    (fun n ↦ by positivity) ?_
  intro n
  have hfact : (n.factorial : ℝ) ≤ ((2 * n + j).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (show n ≤ 2 * n + j by omega)
  have hnonneg : (0 : ℝ) ≤ ((2 * n + j).factorial : ℝ) := by positivity
  rw [ofScalars_norm]
  simp only [radialCoeff, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    Real.norm_eq_abs, abs_of_nonneg hnonneg]
  calc
    1 / ((2 * n + j).factorial : ℝ) * (r : ℝ) ^ n =
        (r : ℝ) ^ n / ((2 * n + j).factorial : ℝ) := by ring
    _ ≤ (r : ℝ) ^ n / (n.factorial : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hfact

private theorem contDiff_radialSeries (j : ℕ) :
    ContDiff ℝ ∞ (ofScalarsSum (E := ℝ) (radialCoeff j)) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hr := radialSeries_radius j
  have h := (ofScalars ℝ (radialCoeff j)).hasFPowerSeriesOnBall
    (show 0 < (ofScalars ℝ (radialCoeff j)).radius by rw [hr]; simp)
  exact (h.analyticAt_of_mem (show t ∈ Metric.eball (0 : ℝ) _ by rw [hr]; simp)).contDiffAt

private theorem radialSeries_zero_index (t : ℝ) :
    ofScalarsSum (E := ℝ) (radialCoeff 0) (t ^ 2) = Real.cos t := by
  rw [ofScalars_sum_eq, Real.cos_eq_tsum]
  apply tsum_congr
  intro n
  simp only [radialCoeff, add_zero, smul_eq_mul, ← pow_mul]
  ring

private theorem radialSeries_one_index (t : ℝ) (ht : t ≠ 0) :
    ofScalarsSum (E := ℝ) (radialCoeff 1) (t ^ 2) = Real.sin t / t := by
  rw [ofScalars_sum_eq, Real.sin_eq_tsum, ← tsum_div_const]
  apply tsum_congr
  intro n
  simp only [radialCoeff, smul_eq_mul, ← pow_mul, pow_succ t (2 * n)]
  have hfact : ((2 * n + 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem contDiff_cos_norm : ContDiff ℝ ∞ (fun v : E ↦ Real.cos ‖v‖) := by
  have h := (contDiff_radialSeries 0).comp (contDiff_norm_sq (E := E) ℝ)
  simpa only [Function.comp_def, radialSeries_zero_index] using h

theorem contDiff_sinc_norm :
    ContDiff ℝ ∞ (fun v : E ↦ if v = 0 then 1 else Real.sin ‖v‖ / ‖v‖) := by
  have h := (contDiff_radialSeries 1).comp (contDiff_norm_sq (E := E) ℝ)
  convert h using 1
  ext v
  by_cases hv : v = 0
  · simp [hv, radialCoeff]
  · simpa only [if_neg hv, Function.comp_apply] using
      (radialSeries_one_index ‖v‖ (norm_ne_zero_iff.mpr hv)).symm

theorem contDiff_sin_norm_div_norm_smul :
    ContDiff ℝ ∞ (fun v : E ↦ (Real.sin ‖v‖ / ‖v‖) • v) := by
  have h := contDiff_sinc_norm.smul (contDiff_id (E := E))
  convert h using 1
  ext v
  by_cases hv : v = 0
  · simp [hv]
  · simp [hv]

end OMA.S_mo_166031

open Set Filter Metric
open scoped ContDiff Manifold Topology RealInnerProductSpace BigOperators

namespace OMA.S_mo_166031

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def unitDirection (v : E) : E := ‖v‖⁻¹ • v

omit [InnerProductSpace ℝ E] in
theorem isOpen_punctured : IsOpen ({0}ᶜ : Set E) := isClosed_singleton.isOpen_compl

theorem norm_smooth_punctured : ContDiffOn ℝ ∞ (fun v : E ↦ ‖v‖) ({0}ᶜ : Set E) := by
  intro x hx
  exact (contDiffAt_norm ℝ (show x ≠ 0 from hx)).contDiffWithinAt

theorem direction_smooth_punctured : ContDiffOn ℝ ∞ (unitDirection : E → E) ({0}ᶜ : Set E) := by
  intro x hx
  have hn : x ≠ 0 := hx
  exact (((contDiffAt_norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul
    contDiffAt_id).contDiffWithinAt

omit [InnerProductSpace ℝ E] in
private theorem jointBound (k : ℕ) (Q : ℕ → E → ℝ)
    (h : ∀ j ≤ k, ∃ b : ℝ, ∀ x, 1 ≤ ‖x‖ → Q j x ≤ b) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ j ≤ k, ∀ x, 1 ≤ ‖x‖ → Q j x ≤ b := by
  induction k with
  | zero =>
      obtain ⟨b, hb⟩ := h 0 (Nat.le_refl 0)
      refine ⟨max 1 b, le_max_left _ _, ?_⟩
      intro j hj x hx
      simpa [Nat.eq_zero_of_le_zero hj] using (hb x hx).trans (le_max_right 1 b)
  | succ k ih =>
      obtain ⟨a, ha, hka⟩ := ih (fun j hj ↦ h j (Nat.le_succ_of_le hj))
      obtain ⟨b, hb⟩ := h (k + 1) (Nat.le_refl _)
      refine ⟨max a b, ha.trans (le_max_left _ _), ?_⟩
      intro j hj x hx
      rcases Nat.lt_or_eq_of_le hj with hj | rfl
      · exact (hka j (Nat.le_of_lt_succ hj) x hx).trans (le_max_left _ _)
      · exact (hb x hx).trans (le_max_right _ _)

private theorem trigNormBound (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ j r, ‖iteratedFDeriv ℝ j g r‖ ≤ 1)
    (hnorm : ∀ j, 1 ≤ j → ∃ B : ℝ, ∀ x : E, 1 ≤ ‖x‖ →
      ‖iteratedFDeriv ℝ j (fun v : E ↦ ‖v‖) x‖ ≤ B)
    (k : ℕ) : ∃ B : ℝ, ∀ x : E, 1 ≤ ‖x‖ →
      ‖iteratedFDeriv ℝ k (fun v : E ↦ g ‖v‖) x‖ ≤ B := by
  let U : Set E := {0}ᶜ
  have hU : IsOpen U := isOpen_punctured
  let Q (j : ℕ) (v : E) := if 1 ≤ j then
    ‖iteratedFDeriv ℝ j (fun v : E ↦ ‖v‖) v‖ else 0
  obtain ⟨D, hD, hd⟩ := jointBound k Q (fun j _ ↦ by
    by_cases hj : 1 ≤ j
    · obtain ⟨b, hb⟩ := hnorm j hj
      exact ⟨b, fun v hv ↦ by simpa [Q, hj] using hb v hv⟩
    · exact ⟨0, fun v _ ↦ by simp [Q, hj]⟩)
  refine ⟨(k.factorial : ℝ) * 1 * D ^ k, fun v hv ↦ ?_⟩
  have hvm : v ∈ U := fun hv' ↦ by
    have hz : v = 0 := hv'
    norm_num [hz] at hv
  suffices h : ‖iteratedFDerivWithin ℝ k (g ∘ fun v : E ↦ ‖v‖) U v‖ ≤
      (k.factorial : ℝ) * 1 * D ^ k by
    rwa [iteratedFDerivWithin_of_isOpen k hU hvm] at h
  apply norm_iteratedFDerivWithin_comp_le (g := g) (t := univ) hg.contDiffOn
    norm_smooth_punctured (ENat.natCast_le_of_coe_top_le_withTop le_rfl k) uniqueDiffOn_univ hU.uniqueDiffOn (mapsTo_univ _ _) hvm
  · intro j hj
    simpa only [iteratedFDerivWithin_univ] using hg' j ‖v‖
  · intro j hj hjk
    rw [iteratedFDerivWithin_of_isOpen j hU hvm]
    apply le_trans _ (le_self_pow₀ hD (by omega))
    simpa [Q, hj] using hd j hjk v hv

theorem sinNormBound (hnorm : ∀ j, 1 ≤ j → ∃ B : ℝ, ∀ x : E, 1 ≤ ‖x‖ →
      ‖iteratedFDeriv ℝ j (fun v : E ↦ ‖v‖) x‖ ≤ B) (k : ℕ) :
    ∃ B : ℝ, ∀ x : E, 1 ≤ ‖x‖ →
      ‖iteratedFDeriv ℝ k (fun v : E ↦ Real.sin ‖v‖) x‖ ≤ B :=
  trigNormBound Real.sin Real.contDiff_sin (fun j r ↦ by
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using
      Real.abs_iteratedDeriv_sin_le_one j r) hnorm k

theorem cosNormBound (hnorm : ∀ j, 1 ≤ j → ∃ B : ℝ, ∀ x : E, 1 ≤ ‖x‖ →
      ‖iteratedFDeriv ℝ j (fun v : E ↦ ‖v‖) x‖ ≤ B) (k : ℕ) :
    ∃ B : ℝ, ∀ x : E, 1 ≤ ‖x‖ →
      ‖iteratedFDeriv ℝ k (fun v : E ↦ Real.cos ‖v‖) x‖ ≤ B :=
  trigNormBound Real.cos Real.contDiff_cos (fun j r ↦ by
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using
      Real.abs_iteratedDeriv_cos_le_one j r) hnorm k

noncomputable def radialPart (v : E) : E := (Real.sin ‖v‖ / ‖v‖) • v

theorem radialPart_eq_direction (v : E) : radialPart v = Real.sin ‖v‖ • unitDirection v := by
  simp only [radialPart, unitDirection, smul_smul, div_eq_mul_inv]

theorem radialPartBound (hsin : ∀ j, ∃ B : ℝ, ∀ x : E, 1 ≤ ‖x‖ →
      ‖iteratedFDeriv ℝ j (fun v : E ↦ Real.sin ‖v‖) x‖ ≤ B)
    (hdir : ∀ j, ∃ B : ℝ, ∀ x : E, 1 ≤ ‖x‖ →
      ‖iteratedFDeriv ℝ j (unitDirection : E → E) x‖ ≤ B) (k : ℕ) :
    ∃ B : ℝ, ∀ x : E, 1 ≤ ‖x‖ → ‖iteratedFDeriv ℝ k (radialPart : E → E) x‖ ≤ B := by
  obtain ⟨A, hA, ha⟩ := jointBound k _ (fun j _ ↦ hsin j)
  obtain ⟨D, hD, hd⟩ := jointBound k _ (fun j _ ↦ hdir j)
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A * D, fun v hv ↦ ?_⟩
  let U : Set E := {0}ᶜ
  have hU : IsOpen U := isOpen_punctured
  have hvm : v ∈ U := fun hv' ↦ by
    have hz : v = 0 := hv'
    norm_num [hz] at hv
  rw [show (radialPart : E → E) = (fun v : E ↦ Real.sin ‖v‖ • unitDirection v) from
    funext radialPart_eq_direction, ← iteratedFDerivWithin_of_isOpen k hU hvm]
  refine (norm_iteratedFDerivWithin_smul_le
    (Real.contDiff_sin.comp_contDiffOn norm_smooth_punctured) direction_smooth_punctured
    hU.uniqueDiffOn hvm (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)).trans ?_
  apply Finset.sum_le_sum
  intro j hj
  have hjk : j ≤ k := by simpa using (Finset.mem_range.mp hj)
  have hfun := fun (j : ℕ) ↦ iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := Real.sin ∘ fun v : E ↦ ‖v‖) j hU hvm
  have hdirEq := fun (j : ℕ) ↦ iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := (unitDirection : E → E)) j hU hvm
  rw [hfun, hdirEq]
  gcongr
  · exact ha j hjk v hv
  · exact hd (k - j) (Nat.sub_le _ _) v hv

private theorem globalBound [FiniteDimensional ℝ E]
    (f : E → F) (hf : ContDiff ℝ ∞ f) (k : ℕ)
    (hfar : ∃ B : ℝ, ∀ x, 1 ≤ ‖x‖ → ‖iteratedFDeriv ℝ k f x‖ ≤ B) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ B := by
  obtain ⟨A, ha⟩ := hfar
  have hc : Continuous (fun x ↦ ‖iteratedFDeriv ℝ k f x‖) :=
    (ContDiff.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl k) hf).norm
  obtain ⟨D, hd⟩ := (isCompact_closedBall (0 : E) 1).bddAbove_image hc.continuousOn
  refine ⟨max 0 (max A D), le_max_left _ _, fun x ↦ ?_⟩
  by_cases hx : 1 ≤ ‖x‖
  · exact (ha x hx).trans ((le_max_left A D).trans (le_max_right 0 (max A D)))
  · apply le_trans _ ((le_max_right A D).trans (le_max_right 0 (max A D)))
    exact hd ⟨x, by simpa [mem_closedBall, dist_zero_right] using le_of_lt (lt_of_not_ge hx), rfl⟩

theorem ambientCurveBound [FiniteDimensional ℝ E]
    (hc : ContDiff ℝ ∞ (fun v : E ↦ Real.cos ‖v‖))
    (hs : ContDiff ℝ ∞ (radialPart : E → E))
    (hnorm : ∀ j, 1 ≤ j → ∃ B : ℝ, ∀ x : E, 1 ≤ ‖x‖ →
      ‖iteratedFDeriv ℝ j (fun v : E ↦ ‖v‖) x‖ ≤ B)
    (hdir : ∀ j, ∃ B : ℝ, ∀ x : E, 1 ≤ ‖x‖ →
      ‖iteratedFDeriv ℝ j (unitDirection : E → E) x‖ ≤ B)
    (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ p : E, ‖p‖ = 1 → ∀ v : E,
      ‖iteratedFDeriv ℝ k (fun v : E ↦ Real.cos ‖v‖ • p + radialPart v) v‖ ≤ B := by
  obtain ⟨C, hC, hcos⟩ := globalBound _ hc k (cosNormBound hnorm k)
  obtain ⟨S, hS, hsin⟩ := globalBound _ hs k (radialPartBound (sinNormBound hnorm) hdir k)
  refine ⟨C + S, add_nonneg hC hS, fun p hp v ↦ ?_⟩
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight p
  change ‖iteratedFDeriv ℝ k ((L ∘ fun v : E ↦ Real.cos ‖v‖) + radialPart) v‖ ≤ _
  have hk := ENat.natCast_le_of_coe_top_le_withTop le_rfl k
  rw [iteratedFDeriv_add ((L.contDiff.comp hc).of_le hk) (hs.of_le hk)]
  have hL : ‖L‖ ≤ 1 := by
    simp [L, ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_id, hp]
  apply (norm_add_le _ _).trans
  apply add_le_add _ (hsin v)
  apply (L.norm_iteratedFDeriv_comp_left hc.contDiffAt hk).trans
  calc
    _ ≤ 1 * C := mul_le_mul hL (hcos v) (norm_nonneg _) zero_le_one
    _ = C := one_mul C

end OMA.S_mo_166031

open Set Filter Metric TopologicalSpace
open scoped ContDiff Manifold Topology RealInnerProductSpace BigOperators

namespace OMA.S_mo_166031

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp] theorem radialExtension_on_sphere (f : UnitSphere E → ℝ) (v : UnitSphere E) :
    radialExtension f (v : E) = f v := by
  have hv : ‖(v : E)‖ = 1 := by simpa [mem_sphere, dist_zero_right] using v.property
  have h0 : (v : E) ≠ 0 := by
    intro hz
    simp [hz] at hv
  rw [radialExtension, dif_neg h0]
  congr 1
  apply Subtype.ext
  show ‖(v : E)‖⁻¹ • (v : E) = (v : E)
  simp [hv]

theorem radialExtension_smooth {d : ℕ} [FiniteDimensional ℝ E]
    [Fact (Module.finrank ℝ E = d + 1)] {f : UnitSphere E → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f) :
    ContDiffOn ℝ ∞ (radialExtension f) ({0}ᶜ : Set E) := by
  let U : Opens E := ⟨{0}ᶜ, isClosed_singleton.isOpen_compl⟩
  let g : E → E := fun v ↦ ‖v‖⁻¹ • v
  have h0 (v : U) : (v : E) ≠ 0 := v.property
  have hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun v : U ↦ g v) := by
    intro x
    apply contMDiffAt_subtype_iff.mpr
    exact ((((contDiffAt_norm ℝ (h0 x)).inv (norm_ne_zero_iff.mpr (h0 x))).smul
      contDiffAt_id).contMDiffAt : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ g x)
  have hg' (x : U) : g x ∈ Metric.sphere (0 : E) 1 := by
    dsimp [g]
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (h0 x))]
  have hcomp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun v : U ↦ radialExtension f v) := by
    convert hf.comp (hg.codRestrict_sphere (n := d) hg') using 1
    ext x
    rw [radialExtension, dif_neg (h0 x)]
    rfl
  intro x hx
  exact ((contMDiffAt_subtype_iff.mp (hcomp (⟨x, hx⟩ : U))).contDiffAt).contDiffWithinAt

theorem radialCNorm_ge {d : ℕ} [FiniteDimensional ℝ E]
    [Fact (Module.finrank ℝ E = d + 1)] {f : UnitSphere E → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f) {j k : ℕ} (hj : j ≤ k) (p : UnitSphere E) :
    ‖iteratedFDerivWithin ℝ j (radialExtension f) ({0}ᶜ : Set E) p‖ ≤ radialCNorm k f := by
  let U : Set E := {0}ᶜ
  let q (i : ℕ) (x : E) := ‖iteratedFDerivWithin ℝ i (radialExtension f) U x‖
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hsub : Metric.sphere (0 : E) 1 ⊆ U := by
    intro x hx he
    have he' : x = 0 := he
    simpa [he'] using hx
  have hb (i : ℕ) : BddAbove (q i '' Metric.sphere (0 : E) 1) :=
    (isCompact_sphere (0 : E) 1).bddAbove_image
      (((radialExtension_smooth hf).continuousOn_iteratedFDerivWithin (m := i) (ENat.natCast_le_of_coe_top_le_withTop le_rfl i)
        hU.uniqueDiffOn).norm.mono hsub)
  have hle (i : ℕ) : q i p ≤ sSup (q i '' Metric.sphere (0 : E) 1) :=
    le_csSup (hb i) ⟨p, p.property, rfl⟩
  apply (hle j).trans
  exact Finset.single_le_sum (fun i _ ↦ (norm_nonneg _).trans (hle i))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

end OMA.S_mo_166031

open Metric Module
open scoped Manifold RealInnerProductSpace

namespace OMA.S_mo_166031

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} [Fact (finrank ℝ E = n + 1)]

/-- The inclusion differential canonically identifies the tangent space of the unit
sphere with the orthogonal complement of its radius. -/
noncomputable def sphereTangentEquivOrthogonal (p : sphere (0 : E) 1) :
    TangentSpace (𝓡 n) p ≃L[ℝ] (ℝ ∙ (p : E))ᗮ := by
  change EuclideanSpace ℝ (Fin n) ≃L[ℝ] _
  let D : EuclideanSpace ℝ (Fin n) →L[ℝ] E :=
    mvfderiv (𝓡 n) (Subtype.val : sphere (0 : E) 1 → E) p
  have hD : Function.Injective D := injective_mvfderiv_subtypeVal_sphere (n := n) p
  have hR : D.range = (ℝ ∙ (p : E))ᗮ := range_mvfderiv_subtypeVal (n := n) p
  exact ((LinearEquiv.ofInjective D.toLinearMap hD).toContinuousLinearEquiv).trans
    (ContinuousLinearEquiv.ofEq _ _ hR)

@[simp]
theorem sphereTangentEquivOrthogonal_coe (p : sphere (0 : E) 1)
    (v : TangentSpace (𝓡 n) p) :
    (sphereTangentEquivOrthogonal p v : E) =
      mvfderiv (𝓡 n) (Subtype.val : sphere (0 : E) 1 → E) p v := by
  rfl

end OMA.S_mo_166031

open Set Filter Metric TopologicalSpace
open scoped ContDiff Manifold Topology RealInnerProductSpace BigOperators

namespace OMA.S_mo_166031

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def roundExpTangent (p : UnitSphere E) (v : RoundTangent p) : UnitSphere E :=
  roundExp p v (Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property)

theorem roundExpTangent_canonical (p : UnitSphere E) (v : RoundTangent p) :
    ∃ c u : ℝ → E, IsRoundGeodesic c u ∧ c 0 = p ∧ u 0 = v ∧
      (∀ c' u' : ℝ → E, IsRoundGeodesic c' u' → c' 0 = p → u' 0 = v → c' = c) ∧
      c 1 = (roundExpTangent p v : E) := by
  refine ⟨roundCurve p v, roundVelocity p v, roundCurve_isGeodesic ?_ ?_, by simp,
    by simp, fun c' u' h hc hu ↦ roundCurve_geodesic_unique (p : E) (v : E) h hc hu, rfl⟩
  · simpa [mem_sphere, dist_zero_right] using p.property
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property

private theorem norm_bound [FiniteDimensional ℝ E] (j : ℕ) (hj : 1 ≤ j) : ∃ B : ℝ, ∀ x : E,
    1 ≤ ‖x‖ → ‖iteratedFDeriv ℝ j (fun v : E ↦ ‖v‖) x‖ ≤ B := by
  obtain ⟨B, _, h⟩ := norm_iteratedFDeriv_le_of_homogeneous (m := 1) (k := j)
    (norm_smooth_punctured (E := E)) (fun a ha v _ ↦ by
      change ‖a • v‖ = a ^ 1 • ‖v‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, pow_one, smul_eq_mul]) hj
  exact ⟨B, h⟩

private theorem direction_bound [FiniteDimensional ℝ E] (j : ℕ) : ∃ B : ℝ, ∀ x : E,
    1 ≤ ‖x‖ → ‖iteratedFDeriv ℝ j (unitDirection : E → E) x‖ ≤ B := by
  obtain ⟨B, _, h⟩ := norm_iteratedFDeriv_le_of_homogeneous (m := 0) (k := j)
    (direction_smooth_punctured (E := E)) (fun (a : ℝ) ha (v : E) hv ↦ by
      dsimp [unitDirection]
      have hnorm : ‖a • v‖ = a * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      rw [pow_zero, one_smul, hnorm, smul_smul]
      have hcoeff : (a * ‖v‖)⁻¹ * a = ‖v‖⁻¹ := by
        field_simp [ha.ne', norm_ne_zero_iff.mpr hv]
      rw [hcoeff]) (Nat.zero_le _)
  exact ⟨B, h⟩

private theorem radialPart_smooth : ContDiff ℝ ∞ (radialPart : E → E) :=
  contDiff_sin_norm_div_norm_smul

private theorem roundExpTangent_ambient_eq (p : UnitSphere E) :
    ((↑) ∘ roundExpTangent p : RoundTangent p → E) =
      (fun v : E ↦ Real.cos ‖v‖ • (p : E) + radialPart v) ∘ (RoundTangent p).subtypeL := by
  funext v
  simp [roundExpTangent, roundExp, radialPart, roundCurve]

private theorem roundExpTangent_smooth (p : UnitSphere E) :
    ContDiff ℝ ∞ ((↑) ∘ roundExpTangent p : RoundTangent p → E) := by
  rw [roundExpTangent_ambient_eq]
  exact (((contDiff_cos_norm (E := E)).smul (contDiff_const : ContDiff ℝ ∞ (fun _ : E ↦ (p : E)))).add
    radialPart_smooth).comp
    (RoundTangent p).subtypeL.contDiff

private theorem roundExpTangent_bound [FiniteDimensional ℝ E] (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (p : UnitSphere E) (v : RoundTangent p),
      ‖iteratedFDeriv ℝ j ((↑) ∘ roundExpTangent p : RoundTangent p → E) v‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := ambientCurveBound (E := E) contDiff_cos_norm radialPart_smooth
    norm_bound direction_bound j
  refine ⟨B, hB, fun p v ↦ ?_⟩
  let L := (RoundTangent p).subtypeL
  let G := fun v : E ↦ Real.cos ‖v‖ • (p : E) + radialPart v
  have hC : ContDiff ℝ ∞ (fun v : E ↦ Real.cos ‖v‖ • (p : E)) :=
    (contDiff_cos_norm (E := E)).smul contDiff_const
  have hG : ContDiff ℝ ∞ G := hC.add radialPart_smooth
  have hp : ‖(p : E)‖ = 1 := by simpa [mem_sphere, dist_zero_right] using p.property
  rw [roundExpTangent_ambient_eq, L.iteratedFDeriv_comp_right hG v (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)]
  refine ((iteratedFDeriv ℝ j G (L v)).norm_compContinuousLinearMap_le (fun _ ↦ L)).trans ?_
  have hprod : (∏ _ : Fin j, ‖L‖) ≤ 1 := by
    apply Finset.prod_le_one
    · intro i hi
      exact norm_nonneg L
    · intro i hi
      exact (RoundTangent p).norm_subtypeL_le
  simpa only [mul_one] using mul_le_mul (hb (p : E) hp (L v)) hprod (by positivity) hB

private theorem jointExpBound [FiniteDimensional ℝ E] (k : ℕ) : ∃ D : ℝ, 1 ≤ D ∧
    ∀ (i : ℕ), i ≤ k → ∀ (p : UnitSphere E) (v : RoundTangent p),
      ‖iteratedFDeriv ℝ i ((↑) ∘ roundExpTangent p : RoundTangent p → E) v‖ ≤ D := by
  induction k with
  | zero =>
      obtain ⟨D, _, hd⟩ := roundExpTangent_bound (E := E) 0
      refine ⟨max 1 D, le_max_left _ _, fun i hi p v ↦ ?_⟩
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst i
      exact (hd p v).trans (le_max_right _ _)
  | succ k ih =>
      obtain ⟨A, hA, ha⟩ := ih
      obtain ⟨B, _, hb⟩ := roundExpTangent_bound (E := E) (k + 1)
      refine ⟨max A B, hA.trans (le_max_left _ _), fun i hi p v ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hi with hi | rfl
      · exact (ha i (Nat.le_of_lt_succ hi) p v).trans (le_max_left _ _)
      · exact (hb p v).trans (le_max_right _ _)

theorem uniform_round_pullback {d : ℕ} [FiniteDimensional ℝ E]
    [Fact (Module.finrank ℝ E = d + 1)] (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (p : UnitSphere E) (f : UnitSphere E → ℝ),
      ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f → ∀ v : RoundTangent p,
      ‖iteratedFDeriv ℝ k (f ∘ roundExpTangent p) v‖ ≤ A * radialCNorm k f := by
  obtain ⟨D, hD, hd⟩ := jointExpBound (E := E) k
  refine ⟨(k.factorial : ℝ) * D ^ k, by positivity, fun p f hf v ↦ ?_⟩
  let G : RoundTangent p → E := (↑) ∘ roundExpTangent p
  let U : Set E := {0}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hr : range G ⊆ U := by
    rintro _ ⟨x, rfl⟩ hzero
    have hs := (roundExpTangent p x).property
    change (roundExpTangent p x : E) = 0 at hzero
    simpa [hzero] using hs
  have hcomp : radialExtension f ∘ G = f ∘ roundExpTangent p := by
    funext x
    exact radialExtension_on_sphere f (roundExpTangent p x)
  rw [← hcomp]
  have h := norm_iteratedFDeriv_comp_le' hr hU.uniqueDiffOn (radialExtension_smooth hf)
    (roundExpTangent_smooth p) (n := k) (ENat.natCast_le_of_coe_top_le_withTop le_rfl k) v (C := radialCNorm k f) (D := D)
    (fun i hi ↦ radialCNorm_ge hf hi (roundExpTangent p v))
    (fun i hi hik ↦ (hd i hik p v).trans (le_self_pow₀ hD (by omega)))
  simpa only [mul_assoc, mul_comm, mul_left_comm] using h

end OMA.S_mo_166031

open scoped ContDiff Manifold RealInnerProductSpace
open OMA.S_mo_166031

theorem OMA.solution : type_of% @OMA.S_mo_166031.main := by
  refine ⟨roundSphereTwo_nonflat, fun d ↦ ?_⟩
  letI : Fact (Module.finrank ℝ (Ambient d) = d + 1) :=
    ⟨@finrank_euclideanSpace_fin ℝ _ (d + 1)⟩
  refine ⟨isCompact_sphere (0 : Ambient d) 1, ?_,
    (fun (p : UnitSphere (Ambient d)) v ↦ roundExpTangent p v), ?_, ?_⟩
  · intro p
    exact ⟨sphereTangentEquivOrthogonal (n := d) p, sphereTangentEquivOrthogonal_coe (n := d) p⟩
  · exact roundExpTangent_canonical (E := Ambient d)
  · exact uniform_round_pullback (E := Ambient d) (d := d)
