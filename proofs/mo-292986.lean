import OMAStatements.S_mo_292986

namespace OMA.X_mo_292986

open OMA.S_mo_292986 Real Set Metric
open scoped RealInnerProductSpace Matrix

lemma inner_dot (x y : Ambient) : ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  congr

lemma inner_first_cross (x y : Ambient) : ⟪x, sphereJ x y⟫ = 0 := by
  rw [inner_dot]
  exact dot_self_cross _ _

lemma cross_self_zero (x : Ambient) : sphereJ x x = 0 := by
  simp [sphereJ, cross_self]

lemma cross_triple (x y z : Ambient) :
    sphereJ (sphereJ x y) z = ⟪x, z⟫ • y - ⟪y, z⟫ • x := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;>
    simp [sphereJ, inner_dot, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

lemma cross_inner (x y v w : Ambient) :
    ⟪sphereJ x y, sphereJ v w⟫ = ⟪x,v⟫ * ⟪y,w⟫ - ⟪x,w⟫ * ⟪y,v⟫ := by
  simp only [inner_dot, sphereJ, cross_dot_cross]

noncomputable def crossLinear : Ambient →ₗ[ℝ] Ambient →ₗ[ℝ] Ambient :=
  LinearMap.mk₂ ℝ sphereJ
    (fun x y z => by
      simp only [sphereJ, WithLp.ofLp_add, LinearMap.map_add₂, WithLp.toLp_add])
    (fun a x y => by
      simp only [sphereJ, WithLp.ofLp_smul, LinearMap.map_smul₂, WithLp.toLp_smul])
    (fun x y z => by
      simp only [sphereJ, WithLp.ofLp_add, map_add, WithLp.toLp_add])
    (fun a x y => by
      simp only [sphereJ, WithLp.ofLp_smul, map_smul, WithLp.toLp_smul])

noncomputable def crossCLM : Ambient →L[ℝ] Ambient →L[ℝ] Ambient :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp crossLinear)

lemma crossCLM_apply (x y : Ambient) : crossCLM x y = sphereJ x y := rfl

lemma cross_smul_left (s : ℝ) (x y : Ambient) :
    sphereJ (s • x) y = s • sphereJ x y := by
  simp only [← crossCLM_apply, map_smul, smul_apply]

lemma cross_smul_right (s : ℝ) (x y : Ambient) :
    sphereJ x (s • y) = s • sphereJ x y := by
  simp only [← crossCLM_apply, map_smul]

lemma cross_sub_left (x y z : Ambient) :
    sphereJ (x - y) z = sphereJ x z - sphereJ y z := by
  simp only [← crossCLM_apply, map_sub, sub_apply]

lemma cross_neg_swap (x y : Ambient) : sphereJ x y = -sphereJ y x := by
  simp [sphereJ, ← WithLp.toLp_neg, cross_anticomm]

lemma cross_recover {X : Ambient → Ambient} {x : Ambient} (hx : x ∈ roundSphere)
    (ht : ⟪x, X x⟫ = 0) : sphereJ (sphereJ x (X x)) x = X x := by
  have hnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  rw [cross_triple, real_inner_comm x (X x), ht, real_inner_self_eq_norm_sq, hnorm]
  norm_num

noncomputable def normalField (X : Ambient → Ambient) (x : Ambient) : Ambient :=
  sphereJ x (X x)

lemma normal_analytic {X : Ambient → Ambient} (hX : AnalyticOnNhd ℝ X roundSphere) :
    AnalyticOnNhd ℝ (normalField X) roundSphere := by
  intro x hx
  exact (crossCLM.analyticAt_bilinear (x, X x)).comp₂ analyticAt_id (hX x hx)

lemma normal_deriv {X : Ambient → Ambient} {x : Ambient} {D : Ambient →L[ℝ] Ambient}
    (hD : HasFDerivAt X D x) (v : Ambient) :
    fderiv ℝ (normalField X) x v = sphereJ x (D v) + sphereJ v (X x) := by
  have h := (crossCLM.hasFDerivAt_of_bilinear (hasFDerivAt_id x) hD).fderiv
  change fderiv ℝ (normalField X) x = _ at h
  rw [h]
  rfl

lemma normal_stationary {X : Ambient → Ambient} (hX : AnalyticOnNhd ℝ X roundSphere)
    (h : (∀ x ∈ roundSphere, HasRoundCovariantDerivativeAt X x (X x) 0) ∨
          (∀ x ∈ roundSphere, HasRoundCovariantDerivativeAt (normalField X) x (X x) 0))
    {x : Ambient} (hx : x ∈ roundSphere) :
    fderiv ℝ (normalField X) x (X x) = 0 := by
  rcases h with h | h
  · obtain ⟨D, hD, hRadial⟩ := h x hx
    rw [normal_deriv hD, cross_self_zero, add_zero]
    have hDx : D (X x) = ⟪x, D (X x)⟫ • x := sub_eq_zero.mp hRadial
    conv_lhs => rw [hDx]
    rw [cross_smul_right, cross_self_zero, smul_zero]
  · obtain ⟨D, hD, hRadial⟩ := h x hx
    rw [hD.fderiv]
    have hDX : HasFDerivAt X (fderiv ℝ X x) x := (hX x hx).differentiableAt.hasFDerivAt
    have hperp : ⟪x, D (X x)⟫ = 0 := by
      rw [← hD.fderiv, normal_deriv hDX, cross_self_zero, add_zero, inner_first_cross]
    simpa [hperp] using hRadial

noncomputable def circle (p u : Ambient) (t : ℝ) : Ambient :=
  cos t • p + sin t • u

noncomputable def velocity (p u : Ambient) (t : ℝ) : Ambient :=
  cos t • u - sin t • p

lemma circle_deriv (p u : Ambient) (t : ℝ) :
    HasDerivAt (circle p u) (velocity p u t) t := by
  have h : HasDerivAt (circle p u) ((-sin t) • p + cos t • u) t :=
    ((hasDerivAt_cos t).smul_const p).add ((hasDerivAt_sin t).smul_const u)
  convert h using 1
  unfold velocity
  module

lemma circle_in_sphere {p u : Ambient} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1)
    (hpu : ⟪p,u⟫ = 0) (t : ℝ) : circle p u t ∈ roundSphere := by
  have hup : ⟪u,p⟫ = 0 := (real_inner_comm _ _).trans hpu
  have hnorm := real_inner_self_eq_norm_sq (circle p u t)
  rw [show ⟪circle p u t, circle p u t⟫ = 1 by
    simp only [circle, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    simp only [real_inner_self_eq_norm_sq, hp, hu, hpu, hup]
    nlinarith [cos_sq_add_sin_sq t]] at hnorm
  exact mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg (circle p u t)])

lemma inner_circle_first {p u : Ambient} (hp : ‖p‖ = 1) (hpu : ⟪p,u⟫ = 0) (t : ℝ) :
    ⟪p, circle p u t⟫ = cos t := by
  simp [circle, inner_add_right, real_inner_smul_right, hp, hpu]

lemma inner_circle_second {p u : Ambient} (hu : ‖u‖ = 1) (hpu : ⟪p,u⟫ = 0) (t : ℝ) :
    ⟪u, circle p u t⟫ = sin t := by
  simp [circle, inner_add_right, real_inner_smul_right, hu,
    (real_inner_comm p u).trans hpu]

lemma normal_on_circle {X : Ambient → Ambient}
    (ht : ∀ x ∈ roundSphere, ⟪x, X x⟫ = 0)
    (hY : AnalyticOnNhd ℝ (normalField X) roundSphere)
    (hstationary : ∀ x ∈ roundSphere, fderiv ℝ (normalField X) x (X x) = 0)
    {p u : Ambient} (hp : p ∈ roundSphere) (hu : ‖u‖ = 1)
    (hpu : ⟪p,u⟫ = 0) {s : ℝ} (hs : 0 < s) (hscale : X p = s • u) :
    ∀ t, normalField X (circle p u t) = normalField X p := by
  let Y := normalField X
  let c := circle p u
  let f := fun t => Y (c t) - Y p
  let df := fun t => fderiv ℝ Y (c t) (velocity p u t)
  have hp' : ‖p‖ = 1 := mem_sphere_zero_iff_norm.mp hp
  have hc (t : ℝ) : c t ∈ roundSphere := circle_in_sphere hp' hu hpu t
  have hcv (t : ℝ) : sphereJ (Y p) (c t) = s • velocity p u t := by
    change sphereJ (sphereJ p (X p)) (circle p u t) = _
    rw [hscale, cross_smul_right, cross_smul_left, cross_triple,
      inner_circle_first hp' hpu, inner_circle_second hu hpu]
    rfl
  have hD (t : ℝ) : HasDerivAt f (df t) t :=
    (((hY _ (hc t)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
      (circle_deriv p u t)).sub_const (Y p)
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Ambient) 1).bddAbove_image
    (hY.fderiv.continuousOn.norm)
  have hCb (t : ℝ) : ‖fderiv ℝ Y (c t)‖ ≤ C := hC ⟨c t, hc t, rfl⟩
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hCb 0)
  -- The difference from the initial normal satisfies a homogeneous differential inequality.
  have hbound (t : ℝ) : ‖df t‖ ≤ (s⁻¹ * C * ‖crossCLM‖) * ‖f t‖ := by
    let D := fderiv ℝ Y (c t)
    have hscaled : s • df t = D (sphereJ (Y p - Y (c t)) (c t)) := by
      change s • D (velocity p u t) = _
      rw [← map_smul, ← hcv, cross_sub_left, map_sub]
      have hr : sphereJ (Y (c t)) (c t) = X (c t) := cross_recover (hc t) (ht _ (hc t))
      rw [hr, show D (X (c t)) = 0 from hstationary _ (hc t), sub_zero]
    have hdf : df t = s⁻¹ • D (sphereJ (Y p - Y (c t)) (c t)) := by
      rw [← hscaled, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    have hcnorm : ‖c t‖ = 1 := mem_sphere_zero_iff_norm.mp (hc t)
    calc
      ‖df t‖ = s⁻¹ * ‖D (sphereJ (Y p - Y (c t)) (c t))‖ := by
        rw [hdf, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
      _ ≤ s⁻¹ * (‖D‖ * ‖sphereJ (Y p - Y (c t)) (c t)‖) :=
        mul_le_mul_of_nonneg_left (D.le_opNorm _) (inv_nonneg.mpr hs.le)
      _ ≤ s⁻¹ * (C * (‖crossCLM‖ * ‖Y p - Y (c t)‖ * ‖c t‖)) := by
        gcongr
        · exact hCb t
        · exact crossCLM.le_opNorm₂ _ _
      _ = (s⁻¹ * C * ‖crossCLM‖) * ‖f t‖ := by
        rw [hcnorm, mul_one, norm_sub_rev (Y p)]
        unfold f
        ring
  have hf0 : f 0 = 0 := by simp [f, c, circle]
  have hnonneg (t : ℝ) (ht₀ : 0 ≤ t) : f t = 0 := by
    apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (a := 0) (b := t) (f' := df) (K := s⁻¹ * C * ‖crossCLM‖)
      (continuous_iff_continuousAt.mpr fun r => (hD r).continuousAt).continuousOn
      (fun r _ => (hD r).hasDerivWithinAt) hf0 (fun r _ => hbound r)
    exact ⟨ht₀, le_rfl⟩
  have hperiod : Function.Periodic f (2 * π) := by
    intro t
    simp [f, c, circle, cos_periodic t, sin_periodic t]
  intro t
  obtain ⟨n, hn⟩ := exists_nat_gt (-t / (2 * π))
  have hshift : 0 ≤ t + n • (2 * π) := by
    have h := (div_lt_iff₀ (by positivity : 0 < 2 * π)).mp hn
    rw [nsmul_eq_mul]
    linarith
  have h : f t = 0 := ((hperiod.nsmul n) t).symm.trans (hnonneg _ hshift)
  exact sub_eq_zero.mp h

lemma unit_normal {p u : Ambient} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1)
    (hpu : ⟪p,u⟫ = 0) : ‖sphereJ p u‖ = 1 := by
  have h := real_inner_self_eq_norm_sq (sphereJ p u)
  rw [cross_inner, hpu, (real_inner_comm p u).trans hpu, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hp, hu] at h
  nlinarith [norm_nonneg (sphereJ p u)]

lemma circle_spans_plane {p u z : Ambient} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1)
    (hpu : ⟪p,u⟫ = 0) (hz : ‖z‖ = 1) (hnz : ⟪sphereJ p u,z⟫ = 0) :
    ∃ t : ℝ, circle p u t = z := by
  let n := sphereJ p u
  have hn : ‖n‖ = 1 := unit_normal hp hu hpu
  have hnp : sphereJ n p = u := by
    change sphereJ (sphereJ p u) p = u
    simp [cross_triple, hp, (real_inner_comm p u).trans hpu]
  have hnu : sphereJ n u = -p := by
    change sphereJ (sphereJ p u) u = -p
    simp [cross_triple, hu, hpu]
  have hsplit : z = ⟪p,z⟫ • p + ⟪u,z⟫ • u := by
    calc
      z = sphereJ (sphereJ n z) n := by
        rw [cross_triple, real_inner_comm n z, show ⟪n,z⟫ = 0 from hnz]
        simp [hn]
      _ = sphereJ (⟪p,z⟫ • u - ⟪u,z⟫ • p) n := by
        exact congrArg (fun a => sphereJ a n) (cross_triple p u z)
      _ = ⟪p,z⟫ • p + ⟪u,z⟫ • u := by
        rw [cross_sub_left, cross_smul_left, cross_smul_left,
          cross_neg_swap u n, cross_neg_swap p n, hnu, hnp]
        simp
  let w : ℂ := ⟨⟪p,z⟫, ⟪u,z⟫⟩
  have hw : ‖w‖ = 1 := by
    have hzsq := real_inner_self_eq_norm_sq z
    nth_rw 1 [hsplit] at hzsq
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hz] at hzsq
    change Complex.normSq w = 1 ^ 2 at hzsq
    rw [Complex.normSq_eq_norm_sq] at hzsq
    nlinarith [norm_nonneg w]
  have hw₀ : w ≠ 0 := by
    intro h
    simp [h] at hw
  have hcos : cos w.arg = ⟪p,z⟫ := by simp [Complex.cos_arg hw₀, hw, w]
  have hsin : sin w.arg = ⟪u,z⟫ := by simp [Complex.sin_arg, hw, w]
  refine ⟨w.arg, ?_⟩
  rw [circle, hcos, hsin, ← hsplit]

lemma unit_tangent {p v : Ambient} (hv : v ≠ 0) (hpv : ⟪p,v⟫ = 0) :
    ∃ (u : Ambient) (s : ℝ), ‖u‖ = 1 ∧ ⟪p,u⟫ = 0 ∧ 0 < s ∧ v = s • u := by
  have hs : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨‖v‖⁻¹ • v, ‖v‖, ?_, ?_, hs, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), inv_mul_cancel₀ hs.ne']
  · rw [real_inner_smul_right, hpv, mul_zero]
  · rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

lemma tangent_field_zero {X : Ambient → Ambient}
    (hX : AnalyticOnNhd ℝ X roundSphere)
    (ht : ∀ x ∈ roundSphere, ⟪x, X x⟫ = 0)
    (hstationary : ∀ x ∈ roundSphere, fderiv ℝ (normalField X) x (X x) = 0)
    {p : Ambient} (hp : p ∈ roundSphere) : X p = 0 := by
  by_contra hp₀
  have hp' : ‖p‖ = 1 := mem_sphere_zero_iff_norm.mp hp
  have hY := normal_analytic hX
  obtain ⟨u, s, hu, hpu, hs, hpv⟩ := unit_tangent hp₀ (ht p hp)
  let n := sphereJ p u
  have hn : ‖n‖ = 1 := unit_normal hp' hu hpu
  have hpn : ⟪p,n⟫ = 0 := inner_first_cross p u
  have hnormal₁ := normal_on_circle ht hY hstationary hp hu hpu hs hpv
  have hnear (t : ℝ) : circle p n t ∈ roundSphere := circle_in_sphere hp' hn hpn t
  let F := fun t => X (circle p n t)
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun t =>
    ((hX _ (hnear t)).continuousAt).comp (circle_deriv p n t).continuousAt
  have hF₀ : F 0 ≠ 0 := by simpa [F, circle] using hp₀
  have hcl : (0 : ℝ) ∈ closure (Ioo 0 π) := by
    rw [closure_Ioo Real.pi_pos.ne]
    exact ⟨le_rfl, Real.pi_pos.le⟩
  obtain ⟨δ, hδF, hδ⟩ := mem_closure_iff.mp hcl {t | F t ≠ 0}
    (isOpen_ne_fun hF continuous_const) hF₀
  let q := circle p n δ
  have hq := hnear δ
  have hq' : ‖q‖ = 1 := mem_sphere_zero_iff_norm.mp hq
  have hqn : 0 < ⟪n,q⟫ := by
    change 0 < ⟪n,circle p n δ⟫
    rw [inner_circle_second hn hpn]
    exact sin_pos_of_pos_of_lt_pi hδ.1 hδ.2
  obtain ⟨v, r, hv, hqv, hr, hqv'⟩ := unit_tangent hδF (ht q hq)
  have hnormal₂ := normal_on_circle ht hY hstationary hq hv hqv hr hqv'
  -- The second circle has a point in the plane of the first.
  let height := fun t => ⟪n,circle q v t⟫
  have hheight : Continuous height := continuous_const.inner
    (continuous_iff_continuousAt.mpr fun t => (circle_deriv q v t).continuousAt)
  have hh₀ : height 0 = ⟪n,q⟫ := by simp [height, circle]
  have hhπ : height π = -⟪n,q⟫ := by simp [height, circle]
  obtain ⟨a, _, ha⟩ := intermediate_value_Icc' Real.pi_pos.le hheight.continuousOn
    (show 0 ∈ Icc (height π) (height 0) from by
      rw [hhπ, hh₀]
      exact ⟨neg_nonpos.mpr hqn.le, hqn.le⟩)
  have hza : ‖circle q v a‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (circle_in_sphere hq' hv hqv a)
  obtain ⟨b, hb⟩ := circle_spans_plane hp' hu hpu hza ha
  have heq : normalField X p = normalField X q := by
    calc
      normalField X p = normalField X (circle p u b) := (hnormal₁ b).symm
      _ = normalField X (circle q v a) := congrArg (normalField X) hb
      _ = normalField X q := hnormal₂ a
  have hperp : ⟪normalField X q,q⟫ = 0 :=
    (real_inner_comm q (normalField X q)).trans (inner_first_cross q (X q))
  have hinner : ⟪normalField X p,q⟫ = 0 := (congrArg (fun a => ⟪a,q⟫) heq).trans hperp
  rw [normalField, hpv, cross_smul_right, real_inner_smul_left] at hinner
  exact (mul_pos hs hqn).ne' hinner

end OMA.X_mo_292986

open OMA.S_mo_292986 OMA.X_mo_292986

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292986.main) := by
  rintro ⟨X, ⟨hX, ht⟩, ⟨γ, T, U, ⟨_, _, hnonconst, hrange, hcurve⟩, _⟩, h⟩
  have hstationary (p : Ambient) (hp : p ∈ roundSphere) :=
    normal_stationary hX h hp
  have hder (t : ℝ) : HasDerivAt γ 0 t := by
    have hz := tangent_field_zero hX ht hstationary (hrange (Set.mem_range_self t))
    simpa only [hz] using hcurve t
  obtain ⟨a, b, hab⟩ := hnonconst
  exact hab (is_const_of_deriv_eq_zero
    (fun t => (hder t).differentiableAt) (fun t => (hder t).deriv) a b)
