import OMAStatements.S_mo_292986
import Mathlib

open OMA.S_mo_292986
open scoped RealInnerProductSpace

namespace OMA.P_mo_292986

noncomputable def circ (p u : Ambient) (ω t : ℝ) : Ambient :=
  Real.cos (ω * t) • p + Real.sin (ω * t) • u

noncomputable def dcirc (p u : Ambient) (ω t : ℝ) : Ambient :=
  (-(ω * Real.sin (ω * t))) • p + (ω * Real.cos (ω * t)) • u

lemma hasDerivAt_circ (p u : Ambient) (ω t : ℝ) :
    HasDerivAt (circ p u ω) (dcirc p u ω t) t := by
  have h1 : HasDerivAt (fun t => ω * t) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hc : HasDerivAt (fun s => Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
    (Real.hasDerivAt_cos (ω * t)).comp t h1
  have hs : HasDerivAt (fun s => Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
    (Real.hasDerivAt_sin (ω * t)).comp t h1
  have h := (hc.smul_const p).add (hs.smul_const u)
  rw [show (-Real.sin (ω * t) * ω) = -(ω * Real.sin (ω * t)) by ring,
    show Real.cos (ω * t) * ω = ω * Real.cos (ω * t) by ring] at h
  exact h

lemma hasDerivAt_dcirc (p u : Ambient) (ω t : ℝ) :
    HasDerivAt (dcirc p u ω) (-(ω ^ 2) • circ p u ω t) t := by
  have h1 : HasDerivAt (fun t => ω * t) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hc : HasDerivAt (fun s => ω * Real.cos (ω * s)) (ω * (-Real.sin (ω * t) * ω)) t :=
    ((Real.hasDerivAt_cos (ω * t)).comp t h1).const_mul ω
  have hs : HasDerivAt (fun s => -(ω * Real.sin (ω * s))) (-(ω * (Real.cos (ω * t) * ω))) t :=
    (((Real.hasDerivAt_sin (ω * t)).comp t h1).const_mul ω).neg
  have h := (hs.smul_const p).add (hc.smul_const u)
  have e : -(ω ^ 2) • circ p u ω t =
      (-(ω * (Real.cos (ω * t) * ω))) • p + (ω * (-Real.sin (ω * t) * ω)) • u := by
    simp only [circ, smul_add, smul_smul]
    rw [show -ω ^ 2 * Real.cos (ω * t) = -(ω * (Real.cos (ω * t) * ω)) by ring,
      show -ω ^ 2 * Real.sin (ω * t) = ω * (-Real.sin (ω * t) * ω) by ring]
  rw [e]
  exact h

lemma circ_periodic (p u : Ambient) {ω : ℝ} (hω : ω ≠ 0) :
    Function.Periodic (circ p u ω) (2 * Real.pi / ω) := by
  intro t
  have : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by field_simp
  simp only [circ, this, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma dcirc_periodic (p u : Ambient) {ω : ℝ} (hω : ω ≠ 0) :
    Function.Periodic (dcirc p u ω) (2 * Real.pi / ω) := by
  intro t
  have : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by field_simp
  simp only [dcirc, this, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma circ_zero (p u : Ambient) (ω : ℝ) : circ p u ω 0 = p := by simp [circ]

lemma dcirc_zero (p u : Ambient) (ω : ℝ) : dcirc p u ω 0 = ω • u := by simp [dcirc]

section facts
variable {p u : Ambient} (hp : ⟪p, p⟫ = 1) (hu : ⟪u, u⟫ = 1) (hpu : ⟪p, u⟫ = 0)
include hp hu hpu

lemma inner_circ_self (ω t : ℝ) : ⟪circ p u ω t, circ p u ω t⟫ = 1 := by
  have hup : ⟪u, p⟫ = 0 := by rw [real_inner_comm]; exact hpu
  simp only [circ, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hp, hu, hpu, hup]
  nlinarith [Real.sin_sq_add_cos_sq (ω * t)]

lemma inner_dcirc_self (ω t : ℝ) : ⟪dcirc p u ω t, dcirc p u ω t⟫ = ω ^ 2 := by
  have hup : ⟪u, p⟫ = 0 := by rw [real_inner_comm]; exact hpu
  simp only [dcirc, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hp, hu, hpu, hup]
  nlinarith [Real.sin_sq_add_cos_sq (ω * t)]

lemma inner_circ_dcirc (ω t : ℝ) : ⟪circ p u ω t, dcirc p u ω t⟫ = 0 := by
  have hup : ⟪u, p⟫ = 0 := by rw [real_inner_comm]; exact hpu
  simp only [circ, dcirc, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hp, hu, hpu, hup]
  ring

lemma circ_mem (ω t : ℝ) : circ p u ω t ∈ roundSphere := by
  have h := inner_circ_self hp hu hpu ω t
  rw [real_inner_self_eq_norm_sq] at h
  have h0 : 0 ≤ ‖circ p u ω t‖ := norm_nonneg _
  show circ p u ω t ∈ Metric.sphere 0 1
  rw [mem_sphere_zero_iff_norm]
  nlinarith

end facts

lemma inner_sphereJ (a b c d : Ambient) :
    ⟪sphereJ a b, sphereJ c d⟫ = ⟪a, c⟫ * ⟪b, d⟫ - ⟪a, d⟫ * ⟪b, c⟫ := by
  simp only [sphereJ, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [cross_dot_cross]
  simp only [dotProduct_comm]
  ring

lemma inner_left_sphereJ (a b : Ambient) : ⟪a, sphereJ a b⟫ = 0 := by
  simp only [sphereJ, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_comm]
  exact dot_self_cross _ _

lemma inner_right_sphereJ (a b : Ambient) : ⟪b, sphereJ a b⟫ = 0 := by
  simp only [sphereJ, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_comm]
  exact dot_cross_self _ _

lemma sphereJ_self (a : Ambient) : sphereJ a a = 0 := by
  simp [sphereJ, cross_self]

noncomputable def Jlin : Ambient →ₗ[ℝ] Ambient →ₗ[ℝ] Ambient :=
  LinearMap.mk₂ ℝ sphereJ (fun a b c => by simp [sphereJ]) (fun r a b => by simp [sphereJ])
    (fun a b c => by simp [sphereJ]) (fun r a b => by simp [sphereJ])

noncomputable def JCLM : Ambient →L[ℝ] Ambient →L[ℝ] Ambient :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap :
      (Ambient →ₗ[ℝ] Ambient) ≃ₗ[ℝ] (Ambient →L[ℝ] Ambient)).toLinearMap ∘ₗ Jlin)

lemma JCLM_apply (a b : Ambient) : JCLM a b = sphereJ a b := by
  rfl


lemma norm_eq_one_of_inner {v : Ambient} (h : ⟪v, v⟫ = 1) : ‖v‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, h, Real.sqrt_one]

lemma inner_self_of_mem {x : Ambient} (hx : x ∈ roundSphere) : ⟪x, x⟫ = 1 := by
  have hx' : x ∈ Metric.sphere (0 : Ambient) 1 := hx
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 hx']
  norm_num

lemma parallel_of_sphereJ_eq_zero {x w : Ambient} (hx : ⟪x, x⟫ = 1) (h : sphereJ x w = 0) :
    w = ⟪x, w⟫ • x := by
  have h1 : ⟪sphereJ x w, sphereJ x w⟫ = 0 := by rw [h, inner_zero_left]
  rw [inner_sphereJ, hx] at h1
  have hc : ⟪w, x⟫ = ⟪x, w⟫ := real_inner_comm _ _
  have h2 : ⟪w - ⟪x, w⟫ • x, w - ⟪x, w⟫ • x⟫ = 0 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hx, hc]
    rw [hc] at h1
    linear_combination h1
  exact sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℝ)).1 h2)

lemma caseA (X : Ambient → Ambient) (x : Ambient)
    (h : HasRoundCovariantDerivativeAt X x (X x) 0) :
    fderiv ℝ X x (X x) = ⟪x, fderiv ℝ X x (X x)⟫ • x := by
  obtain ⟨D, hD, hDv⟩ := h
  rw [hD.fderiv]
  exact sub_eq_zero.1 hDv

lemma caseB (X : Ambient → Ambient) (x : Ambient) (hx : x ∈ roundSphere)
    (hd : DifferentiableAt ℝ X x)
    (h : HasRoundCovariantDerivativeAt (fun y => sphereJ y (X y)) x (X x) 0) :
    fderiv ℝ X x (X x) = ⟪x, fderiv ℝ X x (X x)⟫ • x := by
  obtain ⟨D, hD, hDv⟩ := h
  have h2 := JCLM.hasFDerivAt_of_bilinear (hasFDerivAt_id x) hd.hasFDerivAt
  have hfun : (fun y => JCLM (id y) (X y)) = fun y => sphereJ y (X y) := by
    funext y
    exact JCLM_apply _ _
  rw [hfun] at h2
  have hDeq := hD.unique h2
  subst hDeq
  have hval : (JCLM.precompR Ambient (id x) (fderiv ℝ X x) +
      JCLM.precompL Ambient (ContinuousLinearMap.id ℝ Ambient) (X x)) (X x) =
      sphereJ x (fderiv ℝ X x (X x)) := by
    simp [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply, JCLM_apply,
      sphereJ_self]
  rw [hval, inner_left_sphereJ, zero_smul, sub_zero] at hDv
  exact parallel_of_sphereJ_eq_zero (inner_self_of_mem hx) hDv

lemma tangency (X : Ambient → Ambient) (hd : ∀ x ∈ roundSphere, DifferentiableAt ℝ X x)
    (hT : ∀ x ∈ roundSphere, ⟪x, X x⟫ = 0) (c : ℝ → Ambient) (hc : ∀ s, c s ∈ roundSphere)
    (c' : Ambient) (t : ℝ) (hcd : HasDerivAt c c' t) :
    ⟪c t, fderiv ℝ X (c t) c'⟫ = -⟪c', X (c t)⟫ := by
  have hX : HasDerivAt (fun s => X (c s)) (fderiv ℝ X (c t) c') t :=
    (hd _ (hc t)).hasFDerivAt.comp_hasDerivAt t hcd
  have hg := hcd.inner ℝ hX
  have hg0 : (fun s => ⟪c s, X (c s)⟫) = fun _ => (0 : ℝ) := funext fun s => hT _ (hc s)
  rw [hg0] at hg
  have := hg.unique (hasDerivAt_const t (0 : ℝ))
  linarith

lemma curve_is_circle (X : Ambient → Ambient) (hd : ∀ x ∈ roundSphere, DifferentiableAt ℝ X x)
    (hT : ∀ x ∈ roundSphere, ⟪x, X x⟫ = 0)
    (hP : ∀ x ∈ roundSphere, fderiv ℝ X x (X x) = ⟪x, fderiv ℝ X x (X x)⟫ • x)
    (γ : ℝ → Ambient) (hγS : ∀ t, γ t ∈ roundSphere) (hγ : ∀ t, HasDerivAt γ (X (γ t)) t)
    (hnc : ∃ s t, γ s ≠ γ t) :
    X (γ 0) ≠ 0 ∧ ∀ t, γ t = circ (γ 0) (‖X (γ 0)‖⁻¹ • X (γ 0)) ‖X (γ 0)‖ t := by
  have hv : ∀ t, HasDerivAt (fun s => X (γ s)) (-(⟪X (γ t), X (γ t)⟫) • γ t) t := by
    intro t
    have h1 : HasDerivAt (fun s => X (γ s)) (fderiv ℝ X (γ t) (X (γ t))) t :=
      (hd _ (hγS t)).hasFDerivAt.comp_hasDerivAt t (hγ t)
    have h2 := tangency X hd hT γ hγS (X (γ t)) t (hγ t)
    rw [hP _ (hγS t), h2] at h1
    exact h1
  have hN : ∀ t, ⟪X (γ t), X (γ t)⟫ = ⟪X (γ 0), X (γ 0)⟫ := by
    have hder : ∀ t, HasDerivAt (fun s => ⟪X (γ s), X (γ s)⟫) 0 t := by
      intro t
      have h0 : ⟪γ t, X (γ t)⟫ = 0 := hT _ (hγS t)
      have h0' : ⟪X (γ t), γ t⟫ = 0 := by rw [real_inner_comm]; exact h0
      refine ((hv t).inner ℝ (hv t)).congr_deriv ?_
      simp only [real_inner_smul_left, real_inner_smul_right, h0, h0']
      ring
    intro t
    exact is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt)
      (fun s => (hder s).deriv) t 0
  have hv0 : X (γ 0) ≠ 0 := by
    intro h0
    obtain ⟨s, t, hst⟩ := hnc
    apply hst
    have hz : ∀ r, X (γ r) = 0 := by
      intro r
      have := hN r
      rw [h0, inner_zero_left] at this
      exact (inner_self_eq_zero (𝕜 := ℝ)).1 this
    exact is_const_of_deriv_eq_zero (fun r => (hγ r).differentiableAt)
      (fun r => by rw [(hγ r).deriv, hz r]) s t
  refine ⟨hv0, ?_⟩
  set p := γ 0 with hpdef
  set ω := ‖X p‖ with hωdef
  set u := ω⁻¹ • X p with hudef
  have hω : 0 < ω := norm_pos_iff.2 hv0
  have hNω : ∀ t, ⟪X (γ t), X (γ t)⟫ = ω ^ 2 := by
    intro t
    rw [hN t, real_inner_self_eq_norm_sq]
  let e : ℝ → Ambient := fun t => γ t - circ p u ω t
  let e' : ℝ → Ambient := fun t => X (γ t) - dcirc p u ω t
  have he : ∀ t, HasDerivAt e (e' t) t := fun t => (hγ t).sub (hasDerivAt_circ p u ω t)
  have he' : ∀ t, HasDerivAt e' (-(ω ^ 2) • e t) t := by
    intro t
    have := (hv t).sub (hasDerivAt_dcirc p u ω t)
    rw [hNω t] at this
    refine this.congr_deriv ?_
    simp only [e, smul_sub]
  let E : ℝ → ℝ := fun t => ω ^ 2 * ⟪e t, e t⟫ + ⟪e' t, e' t⟫
  have hE : ∀ t, HasDerivAt E 0 t := by
    intro t
    have h1 := ((he t).inner ℝ (he t)).const_mul (ω ^ 2)
    have h2 := (he' t).inner ℝ (he' t)
    refine (h1.add h2).congr_deriv ?_
    simp only [real_inner_smul_left, real_inner_smul_right]
    ring
  have hE0 : E 0 = 0 := by
    have h1 : e 0 = 0 := by simp only [e, circ_zero, hpdef, sub_self]
    have h2 : e' 0 = 0 := by
      simp only [e', dcirc_zero, hudef, smul_smul, mul_inv_cancel₀ hω.ne', one_smul, hpdef, sub_self]
    simp only [E, h1, h2, inner_zero_left, mul_zero, add_zero]
  intro t
  have h1 : E t = 0 :=
    (is_const_of_deriv_eq_zero (fun s => (hE s).differentiableAt) (fun s => (hE s).deriv) t 0).trans
      hE0
  have h2 : 0 ≤ ⟪e t, e t⟫ := real_inner_self_nonneg
  have h3 : 0 ≤ ⟪e' t, e' t⟫ := real_inner_self_nonneg
  have h4 : ⟪e t, e t⟫ = 0 := by
    have h5 : ω ^ 2 * ⟪e t, e t⟫ = 0 := by
      simp only [E] at h1
      linarith [mul_nonneg (sq_nonneg ω) h2]
    rcases mul_eq_zero.1 h5 with h | h
    · exact absurd h (pow_ne_zero 2 hω.ne')
    · exact h
  exact sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℝ)).1 h4)


lemma abs_sub_le' (a b : ℝ) : |a - b| ≤ |a| + |b| :=
  abs_le.2 ⟨by linarith [neg_abs_le a, le_abs_self b], by linarith [le_abs_self a, neg_abs_le b]⟩

lemma integral_circle (X : Ambient → Ambient) (hd : ∀ x ∈ roundSphere, DifferentiableAt ℝ X x)
    (hT : ∀ x ∈ roundSphere, ⟪x, X x⟫ = 0)
    (hP : ∀ x ∈ roundSphere, fderiv ℝ X x (X x) = ⟪x, fderiv ℝ X x (X x)⟫ • x)
    (K : ℝ) (hK : ∀ x ∈ roundSphere, ‖fderiv ℝ X x‖ ≤ K)
    (q : Ambient) (hq : q ∈ roundSphere) (hXq : X q ≠ 0) (t : ℝ) :
    HasDerivAt (circ q (‖X q‖⁻¹ • X q) ‖X q‖) (X (circ q (‖X q‖⁻¹ • X q) ‖X q‖ t)) t := by
  set ω := ‖X q‖ with hωdef
  set u := ω⁻¹ • X q with hudef
  have hω : 0 < ω := norm_pos_iff.2 hXq
  have hq1 : ⟪q, q⟫ = 1 := inner_self_of_mem hq
  have hu1 : ⟪u, u⟫ = 1 := by
    rw [hudef, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, ← hωdef]
    field_simp
  have hqu : ⟪q, u⟫ = 0 := by rw [hudef, real_inner_smul_right, hT q hq, mul_zero]
  have hS : ∀ s, circ q u ω s ∈ roundSphere := fun s => circ_mem hq1 hu1 hqu ω s
  let f : ℝ → Ambient := fun s => X (circ q u ω s) - dcirc q u ω s
  let f' : ℝ → Ambient := fun s =>
    fderiv ℝ X (circ q u ω s) (dcirc q u ω s) + ω ^ 2 • circ q u ω s
  have hf : ∀ s, HasDerivAt f (f' s) s := by
    intro s
    have h1 : HasDerivAt (fun r => X (circ q u ω r))
        (fderiv ℝ X (circ q u ω s) (dcirc q u ω s)) s :=
      (hd _ (hS s)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_circ q u ω s)
    refine (h1.sub (hasDerivAt_dcirc q u ω s)).congr_deriv ?_
    simp only [f', neg_smul, sub_neg_eq_add]
  have hbound : ∀ s, ‖f' s‖ ≤ (ω + 2 * K) * ‖f s‖ := by
    intro s
    set x := circ q u ω s with hx
    set w := dcirc q u ω s with hw
    set D := fderiv ℝ X x with hD
    set F := X x - w with hF
    have hxS : x ∈ roundSphere := hS s
    have hxx : ⟪x, x⟫ = 1 := inner_circ_self hq1 hu1 hqu ω s
    have hww : ⟪w, w⟫ = ω ^ 2 := inner_dcirc_self hq1 hu1 hqu ω s
    have hwn : ‖w‖ = ω := by
      rw [norm_eq_sqrt_real_inner, hww, Real.sqrt_sq hω.le]
    have hxn : ‖x‖ = 1 := norm_eq_one_of_inner hxx
    have e1 : D (X x) = ⟪x, D (X x)⟫ • x := hP x hxS
    have e2 : ⟪x, D w⟫ = -⟪w, X x⟫ :=
      tangency X hd hT (circ q u ω) hS w s (hasDerivAt_circ q u ω s)
    have hXx : X x = w + F := by rw [hF]; abel
    have e3 : D w = ⟪x, D (X x)⟫ • x - D F := by
      have hw' : w = X x - F := by rw [hF]; abel
      calc D w = D (X x) - D F := by rw [← map_sub, ← hw']
        _ = ⟪x, D (X x)⟫ • x - D F := by rw [← e1]
    have h3 : ⟪w, X x⟫ = ω ^ 2 + ⟪w, F⟫ := by rw [hXx, inner_add_right, hww]
    have hμ : ⟪x, D (X x)⟫ = ⟪x, D F⟫ - ω ^ 2 - ⟪w, F⟫ := by
      have h := e2
      rw [e3, inner_sub_right, real_inner_smul_right, hxx, h3] at h
      linarith
    have key : f' s = (⟪x, D F⟫ - ⟪w, F⟫) • x - D F := by
      show D w + ω ^ 2 • x = _
      rw [e3, hμ]
      module
    have hfs : f s = F := rfl
    rw [key, hfs]
    have hDF : ‖D F‖ ≤ K * ‖F‖ :=
      (D.le_opNorm F).trans (mul_le_mul_of_nonneg_right (hK x hxS) (norm_nonneg F))
    have hi1 : |⟪x, D F⟫| ≤ K * ‖F‖ :=
      (abs_real_inner_le_norm x (D F)).trans (by rw [hxn, one_mul]; exact hDF)
    have hi2 : |⟪w, F⟫| ≤ ω * ‖F‖ := (abs_real_inner_le_norm w F).trans (by rw [hwn])
    calc ‖(⟪x, D F⟫ - ⟪w, F⟫) • x - D F‖ ≤ ‖(⟪x, D F⟫ - ⟪w, F⟫) • x‖ + ‖D F‖ := norm_sub_le _ _
      _ = |⟪x, D F⟫ - ⟪w, F⟫| + ‖D F‖ := by rw [norm_smul, hxn, mul_one, Real.norm_eq_abs]
      _ ≤ (|⟪x, D F⟫| + |⟪w, F⟫|) + ‖D F‖ := by
          have := abs_sub_le' ⟪x, D F⟫ ⟪w, F⟫
          linarith
      _ ≤ (ω + 2 * K) * ‖F‖ := by linarith
  have hT0 : 0 < 2 * Real.pi / ω := by positivity
  have h0 : f 0 = 0 := by
    simp only [f, circ_zero, dcirc_zero, hudef, smul_smul, mul_inv_cancel₀ hω.ne', one_smul,
      sub_self]
  have hzero : ∀ s ∈ Set.Icc (0 : ℝ) (2 * Real.pi / ω),
      ‖f s‖ ≤ gronwallBound 0 (ω + 2 * K) 0 (s - 0) :=
    norm_le_gronwallBound_of_norm_deriv_right_le (f' := f')
      (fun s _ => (hf s).continuousAt.continuousWithinAt)
      (fun s _ => (hf s).hasDerivWithinAt)
      (by rw [h0, norm_zero])
      (fun s _ => by rw [add_zero]; exact hbound s)
  have hper : Function.Periodic f (2 * Real.pi / ω) := by
    intro s
    simp only [f, circ_periodic q u hω.ne' s, dcirc_periodic q u hω.ne' s]
  have hft : f t = 0 := by
    obtain ⟨y, hy, hfy⟩ := hper.exists_mem_Ico₀ hT0 t
    rw [hfy]
    have := hzero y (Set.Ico_subset_Icc_self hy)
    rw [gronwallBound_ε0_δ0] at this
    exact norm_le_zero_iff.1 this
  have : X (circ q u ω t) = dcirc q u ω t := sub_eq_zero.1 hft
  rw [this]
  exact hasDerivAt_circ q u ω t

end OMA.P_mo_292986

open OMA.P_mo_292986 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292986.main) := by
  rintro ⟨X, ⟨hAn, hT⟩, ⟨γ, T, U, ⟨hT0, hper, hnc, hrange, hint⟩, hU, hγU, hiso⟩, hcase⟩
  have hd : ∀ x ∈ roundSphere, DifferentiableAt ℝ X x := fun x hx => (hAn x hx).differentiableAt
  have hP : ∀ x ∈ roundSphere, fderiv ℝ X x (X x) = ⟪x, fderiv ℝ X x (X x)⟫ • x := by
    intro x hx
    rcases hcase with h | h
    · exact caseA X x (h x hx)
    · exact caseB X x hx (hd x hx) (h x hx)
  obtain ⟨K, hK⟩ : ∃ K, ∀ x ∈ roundSphere, ‖fderiv ℝ X x‖ ≤ K :=
    (isCompact_sphere (0 : Ambient) 1).exists_bound_of_continuousOn
      (fun x hx => ((hAn x hx).fderiv.continuousAt).continuousWithinAt)
  have hγS : ∀ t, γ t ∈ roundSphere := fun t => hrange ⟨t, rfl⟩
  have hγd : ∀ t, HasDerivAt γ (X (γ t)) t := fun t => hint t
  obtain ⟨hv0, hγc⟩ := curve_is_circle X hd hT hP γ hγS hγd hnc
  set p := γ 0 with hpdef
  set ω := ‖X p‖ with hωdef
  set u := ω⁻¹ • X p with hudef
  have hω : 0 < ω := norm_pos_iff.2 hv0
  have hp1 : ⟪p, p⟫ = 1 := inner_self_of_mem (hγS 0)
  have hu1 : ⟪u, u⟫ = 1 := by
    rw [hudef, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, ← hωdef]
    field_simp
  have hpu : ⟪p, u⟫ = 0 := by rw [hudef, real_inner_smul_right, hT p (hγS 0), mul_zero]
  have hup : ⟪u, p⟫ = 0 := by rw [real_inner_comm]; exact hpu
  set n := sphereJ p u with hndef
  have hpn : ⟪p, n⟫ = 0 := inner_left_sphereJ p u
  have hun : ⟪u, n⟫ = 0 := inner_right_sphereJ p u
  have hn1 : ⟪n, n⟫ = 1 := by
    rw [hndef, inner_sphereJ, hp1, hu1, hpu, hup]
    ring
  have hγcont : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγd t).continuousAt
  obtain ⟨ε, hε, hthick⟩ :=
    (hper.compact_of_continuous hT0.ne' hγcont).exists_thickening_subset_open hU hγU
  let q : ℝ → Ambient := fun s => circ p n 1 s
  have hqS : ∀ s, q s ∈ roundSphere := fun s => circ_mem hp1 hn1 hpn 1 s
  have hq0 : q 0 = p := circ_zero p n 1
  have hqc : Continuous q :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_circ p n 1 s).continuousAt
  let g : ℝ → ℝ := fun s => ‖q s - p‖ + ‖‖X (q s)‖⁻¹ • X (q s) - u‖
  have hg : ContinuousAt g 0 := by
    have hXq : ContinuousAt (fun s => X (q s)) 0 := by
      have : ContinuousAt X (q 0) := by rw [hq0]; exact (hd p (hγS 0)).continuousAt
      exact this.comp hqc.continuousAt
    have hnz : ‖X (q 0)‖ ≠ 0 := by rw [hq0]; exact hω.ne'
    exact ((hqc.continuousAt.sub continuousAt_const).norm).add
      (((hXq.norm.inv₀ hnz).smul hXq).sub continuousAt_const).norm
  have hg0 : g 0 = 0 := by
    simp only [g, hq0, sub_self, norm_zero, zero_add, hudef, hωdef]
  obtain ⟨η, hη, hηg⟩ := Metric.continuousAt_iff.1 hg (min ε 1) (lt_min hε one_pos)
  set s : ℝ := min (η / 2) 1 with hsdef
  have hs0 : 0 < s := lt_min (half_pos hη) one_pos
  have hs1 : s ≤ 1 := min_le_right _ _
  have hgs : g s < min ε 1 := by
    have := hηg (x := s) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs0]
      exact (min_le_left _ _).trans_lt (half_lt_self hη))
    rw [hg0, Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have hun1 : ‖u‖ = 1 := norm_eq_one_of_inner hu1
  have hXqs : X (q s) ≠ 0 := by
    intro h0
    have h1 : g s = ‖q s - p‖ + ‖u‖ := by simp only [g, h0, norm_zero, smul_zero, zero_sub, norm_neg]
    have h2 : g s < 1 := hgs.trans_le (min_le_right _ _)
    rw [h1, hun1] at h2
    linarith [norm_nonneg (q s - p)]
  set ωq := ‖X (q s)‖ with hωqdef
  set uq := ωq⁻¹ • X (q s) with huqdef
  have hωq : 0 < ωq := norm_pos_iff.2 hXqs
  have hq1 : ⟪q s, q s⟫ = 1 := inner_self_of_mem (hqS s)
  have huq1 : ⟪uq, uq⟫ = 1 := by
    rw [huqdef, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, ← hωqdef]
    field_simp
  have hquq : ⟪q s, uq⟫ = 0 := by rw [huqdef, real_inner_smul_right, hT _ (hqS s), mul_zero]
  let δ : ℝ → Ambient := circ (q s) uq ωq
  have hδint : IsIntegralCurve δ (fun _ => X) := fun t =>
    integral_circle X hd hT hP K hK (q s) (hqS s) hXqs t
  have hδper : IsPeriodicTrajectory X δ (2 * Real.pi / ωq) := by
    refine ⟨by positivity, circ_periodic _ _ hωq.ne', ⟨0, Real.pi / ωq, ?_⟩, ?_, hδint⟩
    · intro h
      have h1 : δ 0 = q s := circ_zero _ _ _
      have h2 : δ (Real.pi / ωq) = -q s := by
        simp only [δ, circ, mul_div_cancel₀ _ hωq.ne', Real.cos_pi, Real.sin_pi, zero_smul,
          add_zero, neg_one_smul]
      rw [h1, h2] at h
      have h3 := congrArg (fun v => ⟪q s, v⟫) h
      simp only [inner_neg_right, hq1] at h3
      norm_num at h3
    · rintro _ ⟨t, rfl⟩
      exact circ_mem hq1 huq1 hquq ωq t
  have hδU : Set.range δ ⊆ U := by
    rintro _ ⟨t, rfl⟩
    apply hthick
    rw [Metric.mem_thickening_iff]
    refine ⟨γ (ωq * t / ω), ⟨_, rfl⟩, ?_⟩
    rw [hγc (ωq * t / ω)]
    have hθ : ω * (ωq * t / ω) = ωq * t := by field_simp
    have hdist : dist (δ t) (circ p u ω (ωq * t / ω)) =
        ‖Real.cos (ωq * t) • (q s - p) + Real.sin (ωq * t) • (uq - u)‖ := by
      rw [dist_eq_norm]
      simp only [δ, circ, hθ]
      congr 1
      module
    rw [hdist]
    calc ‖Real.cos (ωq * t) • (q s - p) + Real.sin (ωq * t) • (uq - u)‖
        ≤ ‖q s - p‖ + ‖uq - u‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
      _ = g s := rfl
      _ < ε := hgs.trans_le (min_le_left _ _)
  have hrng := hiso δ _ hδper hδU
  have hmem : q s ∈ Set.range γ := by
    rw [← hrng]
    exact ⟨0, circ_zero _ _ _⟩
  obtain ⟨t, ht⟩ := hmem
  rw [hγc t] at ht
  have h1 : ⟪circ p u ω t, n⟫ = 0 := by
    simp only [circ, inner_add_left, real_inner_smul_left, hpn, hun]
    ring
  have h2 : ⟪q s, n⟫ = Real.sin s := by
    simp only [q, circ, one_mul, inner_add_left, real_inner_smul_left, hpn, hn1]
    ring
  have h3 : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_gt_three])
  rw [ht, h2] at h1
  linarith
