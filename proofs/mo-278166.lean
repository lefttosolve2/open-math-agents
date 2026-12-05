import OMAStatements.S_mo_278166

-- Problem: Extension of a vector field to an orthonormal frame for a flat metric
-- Upstream: formal-conjectures statements/mo-278166.lean:0 (declaration OMA.S_mo_278166.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Refutation via pinched flat annulus on R^2 \ {0}: developing maps on rectangles + Green theorem.

namespace MO278166Disproof

open OMA.S_mo_278166
open scoped ContDiff

private noncomputable def e0 : Plane := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
private noncomputable def e1 : Plane := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]

private noncomputable def mkP (x y : ℝ) : Plane := x • e0 + y • e1

private noncomputable def coord0 : Plane →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (0 : Fin 2)).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private noncomputable def coord1 : Plane →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (1 : Fin 2)).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

@[simp] private lemma e0_zero : e0 0 = 1 := by simp [e0]
@[simp] private lemma e0_one : e0 1 = 0 := by simp [e0]
@[simp] private lemma e1_zero : e1 0 = 0 := by simp [e1]
@[simp] private lemma e1_one : e1 1 = 1 := by simp [e1]
@[simp] private lemma coord0_apply (p : Plane) : coord0 p = p 0 := rfl
@[simp] private lemma coord1_apply (p : Plane) : coord1 p = p 1 := rfl
@[simp] private lemma mkP_zero (x y : ℝ) : (mkP x y) 0 = x := by simp [mkP]
@[simp] private lemma mkP_one (x y : ℝ) : (mkP x y) 1 = y := by simp [mkP]

private lemma plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma plane_decomp (p : Plane) : p = p 0 • e0 + p 1 • e1 := by
  apply plane_ext <;> simp

private lemma inner_plane (p q : Plane) : inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_plane (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_plane]
  ring

private lemma norm_le_abs_add_abs (p : Plane) : ‖p‖ ≤ |p 0| + |p 1| := by
  have hsq : ‖p‖ ^ 2 ≤ (|p 0| + |p 1|) ^ 2 := by
    rw [norm_sq_plane]
    have h0 : 0 ≤ |p 0| * |p 1| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith [sq_abs (p 0), sq_abs (p 1)]
  nlinarith [norm_nonneg p, abs_nonneg (p 0), abs_nonneg (p 1)]

private def cross (p q : Plane) : ℝ := p 0 * q 1 - p 1 * q 0

private lemma cross_antisymm (p q : Plane) : cross p q = - cross q p := by
  unfold cross; ring

private lemma abs_cross_le (p q : Plane) : |cross p q| ≤ ‖p‖ * ‖q‖ := by
  have hsq : (cross p q) ^ 2 ≤ (‖p‖ * ‖q‖) ^ 2 := by
    rw [mul_pow, norm_sq_plane, norm_sq_plane]
    unfold cross
    nlinarith [sq_nonneg (p 0 * q 0 + p 1 * q 1)]
  have hnn : 0 ≤ ‖p‖ * ‖q‖ := mul_nonneg (norm_nonneg p) (norm_nonneg q)
  rw [← sq_abs (cross p q)] at hsq
  nlinarith [abs_nonneg (cross p q)]

private lemma plane_lin_decomp (u0 u1 x : Plane) (hΔ : cross u0 u1 ≠ 0) :
    x = (cross x u1 / cross u0 u1) • u0 + (cross u0 x / cross u0 u1) • u1 := by
  apply plane_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    field_simp [hΔ] <;> unfold cross <;> ring

-- Counterexample witness: punctured plane U0 and rapidly spinning vector field X0
private def U0 : Set Plane := {p : Plane | p ≠ 0}

private lemma isOpen_U0 : IsOpen U0 := isOpen_ne

private def radSq (p : Plane) : ℝ := p 0 ^ 2 + p 1 ^ 2

private lemma radSq_pos {p : Plane} (hp : p ∈ U0) : 0 < radSq p := by
  unfold radSq
  by_contra h
  push Not at h
  have h0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  exact hp (plane_ext h0 h1)

private lemma radSq_contDiff : ContDiff ℝ ∞ radSq := by
  have h : radSq = fun p => (coord0 p) ^ 2 + (coord1 p) ^ 2 := rfl
  rw [h]
  exact (coord0.contDiff.pow 2).add (coord1.contDiff.pow 2)

private noncomputable def X0 (p : Plane) : Plane :=
  (radSq p + (radSq p)⁻¹) • mkP (-p 1) (p 0)

private lemma X0_contDiffOn : ContDiffOn ℝ ∞ X0 U0 := by
  have hscale : ContDiffOn ℝ ∞ (fun p => radSq p + (radSq p)⁻¹) U0 :=
    radSq_contDiff.contDiffOn.add
      (radSq_contDiff.contDiffOn.inv (fun p hp => ne_of_gt (radSq_pos hp)))
  have hrot : ContDiffOn ℝ ∞ (fun p : Plane => mkP (-p 1) (p 0)) U0 := by
    have h : (fun p : Plane => mkP (-p 1) (p 0)) =
        fun p => (-coord1 p) • e0 + (coord0 p) • e1 := rfl
    rw [h]
    exact (coord1.contDiff.neg.smul contDiff_const).add
      (coord0.contDiff.smul contDiff_const) |>.contDiffOn
  exact hscale.smul hrot

private lemma X0_ne_zero {p : Plane} (hp : p ∈ U0) : X0 p ≠ 0 := by
  unfold X0
  intro h
  rcases smul_eq_zero.mp h with hs | hv
  · have hr := radSq_pos hp
    have hi : 0 < (radSq p)⁻¹ := inv_pos.mpr hr
    linarith
  · apply hp
    apply plane_ext
    · have h1 := congrArg (fun q : Plane => q 1) hv
      simpa using h1
    · have h0 := congrArg (fun q : Plane => q 0) hv
      simp at h0 ⊢
      exact h0

-- Exponential polar covering map expPolar(t, theta) = (e^t cos theta, e^t sin theta)
private noncomputable def expPolar (z : Plane) : Plane :=
  mkP (Real.exp (z 0) * Real.cos (z 1)) (Real.exp (z 0) * Real.sin (z 1))

private lemma radSq_expPolar (z : Plane) : radSq (expPolar z) = Real.exp (2 * z 0) := by
  unfold radSq expPolar
  simp only [mkP_zero, mkP_one]
  have hcs := Real.cos_sq_add_sin_sq (z 1)
  have hexp : Real.exp (2 * z 0) = Real.exp (z 0) ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  rw [hexp]
  nlinarith

private lemma expPolar_mem_U0 (z : Plane) : expPolar z ∈ U0 := by
  intro h
  have h1 : radSq (expPolar z) = 0 := by rw [h]; unfold radSq; simp
  rw [radSq_expPolar] at h1
  exact ne_of_gt (Real.exp_pos _) h1

private lemma expPolar_contDiff : ContDiff ℝ ∞ expPolar := by
  have h : expPolar = fun z =>
      (Real.exp (coord0 z) * Real.cos (coord1 z)) • e0 +
      (Real.exp (coord0 z) * Real.sin (coord1 z)) • e1 := rfl
  rw [h]
  exact (((Real.contDiff_exp.comp coord0.contDiff).mul
      (Real.contDiff_cos.comp coord1.contDiff)).smul contDiff_const).add
    (((Real.contDiff_exp.comp coord0.contDiff).mul
      (Real.contDiff_sin.comp coord1.contDiff)).smul contDiff_const)

private lemma expPolar_periodic (z : Plane) :
    expPolar (z + (2 * Real.pi) • e1) = expPolar z := by
  unfold expPolar
  apply plane_ext <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma hasFDerivAt_expPolar (z : Plane) :
    HasFDerivAt expPolar
      ((Real.exp (z 0) * Real.cos (z 1)) • coord0.smulRight e0 -
       (Real.exp (z 0) * Real.sin (z 1)) • coord1.smulRight e0 +
       ((Real.exp (z 0) * Real.sin (z 1)) • coord0.smulRight e1 +
        (Real.exp (z 0) * Real.cos (z 1)) • coord1.smulRight e1)) z := by
  have he := (Real.hasDerivAt_exp (z 0)).comp_hasFDerivAt z coord0.hasFDerivAt
  have hc := (Real.hasDerivAt_cos (z 1)).comp_hasFDerivAt z coord1.hasFDerivAt
  have hs := (Real.hasDerivAt_sin (z 1)).comp_hasFDerivAt z coord1.hasFDerivAt
  have hsum := ((he.mul hc).smul_const e0).add ((he.mul hs).smul_const e1)
  have hL : (((Real.exp ∘ ⇑coord0) z • -Real.sin (z 1) • coord1 +
        (Real.cos ∘ ⇑coord1) z • Real.exp (z 0) • coord0).smulRight e0 +
      ((Real.exp ∘ ⇑coord0) z • Real.cos (z 1) • coord1 +
        (Real.sin ∘ ⇑coord1) z • Real.exp (z 0) • coord0).smulRight e1) =
      (Real.exp (z 0) * Real.cos (z 1)) • coord0.smulRight e0 -
       (Real.exp (z 0) * Real.sin (z 1)) • coord1.smulRight e0 +
       ((Real.exp (z 0) * Real.sin (z 1)) • coord0.smulRight e1 +
        (Real.exp (z 0) * Real.cos (z 1)) • coord1.smulRight e1) := by
    apply ContinuousLinearMap.ext; intro v
    apply plane_ext <;> simp <;> ring
  rw [hL] at hsum
  exact hsum

private lemma fderiv_expPolar_e0 (z : Plane) :
    fderiv ℝ expPolar z e0 = expPolar z := by
  rw [(hasFDerivAt_expPolar z).fderiv]
  apply plane_ext <;> simp [expPolar]

private lemma fderiv_expPolar_e1 (z : Plane) :
    fderiv ℝ expPolar z e1 =
      mkP (- (Real.exp (z 0) * Real.sin (z 1))) (Real.exp (z 0) * Real.cos (z 1)) := by
  rw [(hasFDerivAt_expPolar z).fderiv]
  apply plane_ext <;> simp

private lemma X0_expPolar (z : Plane) :
    X0 (expPolar z) = (Real.exp (2 * z 0) + Real.exp (- (2 * z 0))) • fderiv ℝ expPolar z e1 := by
  unfold X0
  rw [radSq_expPolar, Real.exp_neg, fderiv_expPolar_e1]
  unfold expPolar
  simp

private lemma fderiv_expPolar_injective (z : Plane) :
    Function.Injective (fderiv ℝ expPolar z) := by
  intro v w hvw
  have hd : fderiv ℝ expPolar z (v - w) = 0 := by rw [map_sub, hvw, sub_self]
  set u := v - w
  have hu : fderiv ℝ expPolar z u = u 0 • fderiv ℝ expPolar z e0 + u 1 • fderiv ℝ expPolar z e1 := by
    conv_lhs => rw [plane_decomp u]
    simp [map_add, map_smul]
  rw [fderiv_expPolar_e0, fderiv_expPolar_e1] at hu
  rw [hu] at hd
  have h0 := congrArg (fun q : Plane => q 0) hd
  have h1 := congrArg (fun q : Plane => q 1) hd
  simp [expPolar] at h0 h1
  have hsq : Real.exp (z 0) ^ 2 * (u 0 ^ 2 + u 1 ^ 2) = 0 := by
    have hcs := Real.cos_sq_add_sin_sq (z 1)
    nlinarith [sq_nonneg (u 0 * (Real.exp (z 0) * Real.cos (z 1)) +
        u 1 * -(Real.exp (z 0) * Real.sin (z 1))),
      sq_nonneg (u 0 * (Real.exp (z 0) * Real.sin (z 1)) +
        u 1 * (Real.exp (z 0) * Real.cos (z 1)))]
  have hexp : 0 < Real.exp (z 0) ^ 2 := sq_pos_of_pos (Real.exp_pos _)
  have hsum0 : u 0 ^ 2 + u 1 ^ 2 = 0 := (mul_eq_zero.mp hsq).resolve_left (ne_of_gt hexp)
  have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have huz : u = 0 := plane_ext hu0 hu1
  exact sub_eq_zero.mp huz

-- Local developing maps on open sets W in Plane
private def IsLocalDevOn (g : MetricField) (W : Set Plane) (ψ : Plane → Plane) : Prop :=
  ContDiffOn ℝ ∞ ψ W ∧
    ∀ z ∈ W, ∀ u v : Plane,
      inner ℝ (fderiv ℝ ψ z u) (fderiv ℝ ψ z v) =
        g (expPolar z) (fderiv ℝ expPolar z u) (fderiv ℝ expPolar z v)

private lemma localDev_mono {g : MetricField} {W₁ W₂ : Set Plane} {ψ : Plane → Plane}
    (hsub : W₁ ⊆ W₂) (h : IsLocalDevOn g W₂ ψ) : IsLocalDevOn g W₁ ψ :=
  ⟨h.1.mono hsub, fun z hz => h.2 z (hsub hz)⟩

private lemma localDev_fderiv_inj {g : MetricField} (hg : IsRiemannianMetricOn U0 g)
    {W : Set Plane} {ψ : Plane → Plane} (hψ : IsLocalDevOn g W ψ) {z : Plane} (hz : z ∈ W) :
    Function.Injective (fderiv ℝ ψ z) := by
  intro u v huv
  have hd : fderiv ℝ ψ z (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have hinner := hψ.2 z hz (u - v) (u - v)
  rw [hd, inner_zero_left] at hinner
  by_contra hne
  have hsubne : u - v ≠ 0 := sub_ne_zero.mpr hne
  have hne' : fderiv ℝ expPolar z (u - v) ≠ 0 := by
    intro h0
    exact hsubne (fderiv_expPolar_injective z (by simpa using h0))
  have hpos := (hg.2 (expPolar z) (expPolar_mem_U0 z)).2 (fderiv ℝ expPolar z (u - v)) hne'
  linarith

private lemma localDev_cross_ne_zero {g : MetricField} (hg : IsRiemannianMetricOn U0 g)
    {W : Set Plane} {ψ : Plane → Plane} (hψ : IsLocalDevOn g W ψ) {z : Plane} (hz : z ∈ W) :
    cross (fderiv ℝ ψ z e0) (fderiv ℝ ψ z e1) ≠ 0 := by
  intro hc
  set u0 := fderiv ℝ ψ z e0
  set u1 := fderiv ℝ ψ z e1
  have hinj := localDev_fderiv_inj hg hψ hz
  have hv : fderiv ℝ ψ z (mkP (u1 0) (-u0 0)) = 0 := by
    have hlin : fderiv ℝ ψ z (mkP (u1 0) (-u0 0)) = u1 0 • u0 + (-u0 0) • u1 := by
      unfold mkP; simp [map_add, map_smul, u0, u1]
    rw [hlin]
    apply plane_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    · ring
    · unfold cross at hc; linarith
  have hw : fderiv ℝ ψ z (mkP (u1 1) (-u0 1)) = 0 := by
    have hlin : fderiv ℝ ψ z (mkP (u1 1) (-u0 1)) = u1 1 • u0 + (-u0 1) • u1 := by
      unfold mkP; simp [map_add, map_smul, u0, u1]
    rw [hlin]
    apply plane_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    · unfold cross at hc; linarith
    · ring
  have hv0 : mkP (u1 0) (-u0 0) = 0 := hinj (by simpa using hv)
  have hw0 : mkP (u1 1) (-u0 1) = 0 := hinj (by simpa using hw)
  have hu00 : u0 0 = 0 := by
    have := congrArg (fun q : Plane => q 1) hv0; simp at this; linarith
  have hu01 : u0 1 = 0 := by
    have := congrArg (fun q : Plane => q 1) hw0; simp at this; linarith
  have hu0z : u0 = 0 := plane_ext hu00 hu01
  have he0z : e0 = 0 := hinj (by simpa [u0] using hu0z)
  have := congrArg (fun q : Plane => q 0) he0z
  simp at this

-- Orthogonal affine composition preserves IsLocalDevOn
private noncomputable def orthMap (c0 c1 : Plane) (x : Plane) : Plane :=
  x 0 • c0 + x 1 • c1

private lemma orthMap_inner {c0 c1 : Plane}
    (h00 : inner ℝ c0 c0 = 1) (h11 : inner ℝ c1 c1 = 1) (h01 : inner ℝ c0 c1 = 0)
    (u v : Plane) :
    inner ℝ (orthMap c0 c1 u) (orthMap c0 c1 v) = inner ℝ u v := by
  unfold orthMap
  rw [inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      real_inner_comm c0 c1, h00, h11, h01, inner_plane]
  simp

private lemma localDev_comp_orth {g : MetricField} {W : Set Plane} {ψ : Plane → Plane}
    (hW : IsOpen W) (hψ : IsLocalDevOn g W ψ)
    {c0 c1 b : Plane}
    (h00 : inner ℝ c0 c0 = 1) (h11 : inner ℝ c1 c1 = 1) (h01 : inner ℝ c0 c1 = 0) :
    IsLocalDevOn g W (fun z => orthMap c0 c1 (ψ z) + b) := by
  let L : Plane →L[ℝ] Plane := coord0.smulRight c0 + coord1.smulRight c1
  have hL : ∀ x, L x = orthMap c0 c1 x := fun x => rfl
  have hfun : (fun z => orthMap c0 c1 (ψ z) + b) = fun z => L (ψ z) + b := by
    ext z; rfl
  rw [hfun]
  refine ⟨(L.contDiff.contDiffOn.comp hψ.1 (Set.mapsTo_univ _ _)).add contDiffOn_const, ?_⟩
  intro z hz u v
  have hψd : DifferentiableAt ℝ ψ z :=
    (hψ.1.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hz)
  have hfd : HasFDerivAt (fun w => L (ψ w) + b) (L.comp (fderiv ℝ ψ z)) z :=
    (L.hasFDerivAt.comp z hψd.hasFDerivAt).add_const b
  rw [hfd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, hL]
  rw [orthMap_inner h00 h11 h01, hψ.2 z hz u v]

private lemma le_infty_two : (2 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)

private lemma le_infty_three : (3 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤)

-- Master rigidity lemma: any two developing maps on a convex open set differ by an O(2) rigid motion
private lemma localDev_unique_on_convex {g : MetricField} (hg : IsRiemannianMetricOn U0 g)
    {W : Set Plane} (hW : IsOpen W) (hconv : Convex ℝ W) (hne : W.Nonempty)
    {ψ₁ ψ₂ : Plane → Plane} (h1 : IsLocalDevOn g W ψ₁) (h2 : IsLocalDevOn g W ψ₂) :
    ∃ (c0 c1 b : Plane),
      inner ℝ c0 c0 = 1 ∧ inner ℝ c1 c1 = 1 ∧ inner ℝ c0 c1 = 0 ∧
      ∀ z ∈ W, ψ₂ z = orthMap c0 c1 (ψ₁ z) + b := by
  let u0 : Plane → Plane := fun z => fderiv ℝ ψ₁ z e0
  let u1 : Plane → Plane := fun z => fderiv ℝ ψ₁ z e1
  let w0 : Plane → Plane := fun z => fderiv ℝ ψ₂ z e0
  let w1 : Plane → Plane := fun z => fderiv ℝ ψ₂ z e1
  let Δ : Plane → ℝ := fun z => cross (u0 z) (u1 z)
  let C0 : Plane → Plane := fun z =>
    ((u1 z 1 / Δ z) • w0 z) + ((- u0 z 1 / Δ z) • w1 z)
  let C1 : Plane → Plane := fun z =>
    ((- u1 z 0 / Δ z) • w0 z) + ((u0 z 0 / Δ z) • w1 z)
  have hΔne : ∀ z ∈ W, Δ z ≠ 0 := fun z hz => localDev_cross_ne_zero hg h1 hz
  have hΔ2ne : ∀ z ∈ W, cross (w0 z) (w1 z) ≠ 0 := fun z hz => localDev_cross_ne_zero hg h2 hz
  -- Smoothness of fderiv of psi1 and psi2 on W
  have hfd1_cd : ∀ z ∈ W, ContDiffAt ℝ 2 (fderiv ℝ ψ₁) z := fun z hz =>
    (h1.1.contDiffAt (hW.mem_nhds hz)).fderiv_right (m := 2) le_infty_three
  have hfd2_cd : ∀ z ∈ W, ContDiffAt ℝ 2 (fderiv ℝ ψ₂) z := fun z hz =>
    (h2.1.contDiffAt (hW.mem_nhds hz)).fderiv_right (m := 2) le_infty_three
  have hfd1_diff : ∀ z ∈ W, DifferentiableAt ℝ (fderiv ℝ ψ₁) z := fun z hz =>
    (hfd1_cd z hz).differentiableAt (by simp)
  have hfd2_diff : ∀ z ∈ W, DifferentiableAt ℝ (fderiv ℝ ψ₂) z := fun z hz =>
    (hfd2_cd z hz).differentiableAt (by simp)
  have hu0_diff : ∀ z ∈ W, DifferentiableAt ℝ u0 z := fun z hz =>
    (hfd1_diff z hz).clm_apply (differentiableAt_const e0)
  have hu1_diff : ∀ z ∈ W, DifferentiableAt ℝ u1 z := fun z hz =>
    (hfd1_diff z hz).clm_apply (differentiableAt_const e1)
  have hw0_diff : ∀ z ∈ W, DifferentiableAt ℝ w0 z := fun z hz =>
    (hfd2_diff z hz).clm_apply (differentiableAt_const e0)
  have hw1_diff : ∀ z ∈ W, DifferentiableAt ℝ w1 z := fun z hz =>
    (hfd2_diff z hz).clm_apply (differentiableAt_const e1)
  have hΔ_diff : ∀ z ∈ W, DifferentiableAt ℝ Δ z := fun z hz => by
    have h : Δ = fun y => coord0 (u0 y) * coord1 (u1 y) - coord1 (u0 y) * coord0 (u1 y) := rfl
    rw [h]
    exact ((coord0.differentiableAt.comp z (hu0_diff z hz)).mul
      (coord1.differentiableAt.comp z (hu1_diff z hz))).sub
      ((coord1.differentiableAt.comp z (hu0_diff z hz)).mul
      (coord0.differentiableAt.comp z (hu1_diff z hz)))
  have hΔinv_diff : ∀ z ∈ W, DifferentiableAt ℝ (fun y => (Δ y)⁻¹) z := fun z hz =>
    (differentiableAt_inv (hΔne z hz)).comp z (hΔ_diff z hz)
  have hC0_diff : ∀ z ∈ W, DifferentiableAt ℝ C0 z := fun z hz => by
    have h : C0 = fun y =>
        ((coord1 (u1 y) * (Δ y)⁻¹) • w0 y) + (((- coord1 (u0 y)) * (Δ y)⁻¹) • w1 y) := by
      funext y; simp only [C0, coord1_apply, div_eq_mul_inv]
    rw [h]
    exact (((coord1.differentiableAt.comp z (hu1_diff z hz)).mul
        (hΔinv_diff z hz)).smul (hw0_diff z hz)).add
      ((((coord1.differentiableAt.comp z (hu0_diff z hz)).neg).mul
        (hΔinv_diff z hz)).smul (hw1_diff z hz))
  have hC1_diff : ∀ z ∈ W, DifferentiableAt ℝ C1 z := fun z hz => by
    have h : C1 = fun y =>
        (((- coord0 (u1 y)) * (Δ y)⁻¹) • w0 y) + ((coord0 (u0 y) * (Δ y)⁻¹) • w1 y) := by
      funext y; simp only [C1, coord0_apply, div_eq_mul_inv]
    rw [h]
    exact ((((coord0.differentiableAt.comp z (hu1_diff z hz)).neg).mul
        (hΔinv_diff z hz)).smul (hw0_diff z hz)).add
      (((coord0.differentiableAt.comp z (hu0_diff z hz)).mul
        (hΔinv_diff z hz)).smul (hw1_diff z hz))
  -- Pointwise identity: orthMap (C0 z) (C1 z) (fderiv psi1 z v) = fderiv psi2 z v
  have hA_eq : ∀ z ∈ W, ∀ v : Plane,
      orthMap (C0 z) (C1 z) (fderiv ℝ ψ₁ z v) = fderiv ℝ ψ₂ z v := by
    intro z hz v
    have hΔ0 := hΔne z hz
    have hAu0 : orthMap (C0 z) (C1 z) (u0 z) = w0 z := by
      unfold orthMap C0 C1
      apply plane_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
        field_simp [hΔ0] <;> unfold Δ cross <;> ring
    have hAu1 : orthMap (C0 z) (C1 z) (u1 z) = w1 z := by
      unfold orthMap C0 C1
      apply plane_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
        field_simp [hΔ0] <;> unfold Δ cross <;> ring
    conv_lhs => rw [plane_decomp v]
    conv_rhs => rw [plane_decomp v]
    simp only [map_add, map_smul]
    have hlin : ∀ a b : ℝ, ∀ x y : Plane,
        orthMap (C0 z) (C1 z) (a • x + b • y) =
          a • orthMap (C0 z) (C1 z) x + b • orthMap (C0 z) (C1 z) y := by
      intro a b x y
      unfold orthMap
      apply plane_ext <;> simp <;> ring
    rw [hlin, hAu0, hAu1]
  -- Pointwise orthogonality of orthMap (C0 z) (C1 z)
  have hA_inner : ∀ z ∈ W, ∀ x y : Plane,
      inner ℝ (orthMap (C0 z) (C1 z) x) (orthMap (C0 z) (C1 z) y) = inner ℝ x y := by
    intro z hz x y
    have hΔ0 := hΔne z hz
    set αx := cross x (u1 z) / Δ z
    set βx := cross (u0 z) x / Δ z
    set αy := cross y (u1 z) / Δ z
    set βy := cross (u0 z) y / Δ z
    have hx : x = fderiv ℝ ψ₁ z (mkP αx βx) := by
      rw [plane_lin_decomp (u0 z) (u1 z) x hΔ0]
      unfold mkP; simp [map_add, map_smul, u0, u1, αx, βx, Δ]
    have hy : y = fderiv ℝ ψ₁ z (mkP αy βy) := by
      rw [plane_lin_decomp (u0 z) (u1 z) y hΔ0]
      unfold mkP; simp [map_add, map_smul, u0, u1, αy, βy, Δ]
    rw [hx, hy, hA_eq z hz, hA_eq z hz, h2.2 z hz, h1.2 z hz]
  -- Core Koszul step: fderiv C0 z = 0 and fderiv C1 z = 0 on W
  have hC_deriv_zero : ∀ z ∈ W, fderiv ℝ C0 z = 0 ∧ fderiv ℝ C1 z = 0 := by
    intro z hz
    let DA : Plane → Plane → Plane := fun a x =>
      x 0 • fderiv ℝ C0 z a + x 1 • fderiv ℝ C1 z a
    -- Step 1: symmetry DA a (Dpsi1 z b) = DA b (Dpsi1 z a)
    have hDA_symm : ∀ a b : Plane,
        DA a (fderiv ℝ ψ₁ z b) = DA b (fderiv ℝ ψ₁ z a) := by
      intro a b
      have heq : ∀ y ∈ W, fderiv ℝ ψ₂ y b =
          coord0 (fderiv ℝ ψ₁ y b) • C0 y + coord1 (fderiv ℝ ψ₁ y b) • C1 y :=
        fun y hy => (hA_eq y hy b).symm
      have hfd1b : HasFDerivAt (fun y => fderiv ℝ ψ₁ y b)
          ((fderiv ℝ (fderiv ℝ ψ₁) z).flip b) z := by
        simpa using (hfd1_diff z hz).hasFDerivAt.clm_apply (hasFDerivAt_const b z)
      have hfd2b : HasFDerivAt (fun y => fderiv ℝ ψ₂ y b)
          ((fderiv ℝ (fderiv ℝ ψ₂) z).flip b) z := by
        simpa using (hfd2_diff z hz).hasFDerivAt.clm_apply (hasFDerivAt_const b z)
      have hprod0 := (coord0.hasFDerivAt.comp z hfd1b).smul (hC0_diff z hz).hasFDerivAt
      have hprod1 := (coord1.hasFDerivAt.comp z hfd1b).smul (hC1_diff z hz).hasFDerivAt
      have hsum := hprod0.add hprod1
      have hfd_eq : HasFDerivAt (fun y => fderiv ℝ ψ₂ y b)
          (coord0 (fderiv ℝ ψ₁ z b) • fderiv ℝ C0 z +
           (coord0.comp ((fderiv ℝ (fderiv ℝ ψ₁) z).flip b)).smulRight (C0 z) +
           (coord1 (fderiv ℝ ψ₁ z b) • fderiv ℝ C1 z +
           (coord1.comp ((fderiv ℝ (fderiv ℝ ψ₁) z).flip b)).smulRight (C1 z))) z := by
        exact hsum.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hW.mem_nhds hz) heq)
      have huniq := hfd2b.unique hfd_eq
      have h1a := congrArg (fun L : Plane →L[ℝ] Plane => L a) huniq
      simp only [ContinuousLinearMap.flip_apply, add_apply,
        smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, coord0_apply, coord1_apply] at h1a
      -- Repeat with a and b swapped
      have heqa : ∀ y ∈ W, fderiv ℝ ψ₂ y a =
          coord0 (fderiv ℝ ψ₁ y a) • C0 y + coord1 (fderiv ℝ ψ₁ y a) • C1 y :=
        fun y hy => (hA_eq y hy a).symm
      have hfd1a : HasFDerivAt (fun y => fderiv ℝ ψ₁ y a)
          ((fderiv ℝ (fderiv ℝ ψ₁) z).flip a) z := by
        simpa using (hfd1_diff z hz).hasFDerivAt.clm_apply (hasFDerivAt_const a z)
      have hfd2a : HasFDerivAt (fun y => fderiv ℝ ψ₂ y a)
          ((fderiv ℝ (fderiv ℝ ψ₂) z).flip a) z := by
        simpa using (hfd2_diff z hz).hasFDerivAt.clm_apply (hasFDerivAt_const a z)
      have hsum' := ((coord0.hasFDerivAt.comp z hfd1a).smul (hC0_diff z hz).hasFDerivAt).add
        ((coord1.hasFDerivAt.comp z hfd1a).smul (hC1_diff z hz).hasFDerivAt)
      have hfd_eq' := hsum'.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hW.mem_nhds hz) heqa)
      have h2b := congrArg (fun L : Plane →L[ℝ] Plane => L b) (hfd2a.unique hfd_eq')
      simp only [ContinuousLinearMap.flip_apply, add_apply,
        smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, Function.comp_apply, coord0_apply, coord1_apply] at h2b
      have hsym1 : fderiv ℝ (fderiv ℝ ψ₁) z a b = fderiv ℝ (fderiv ℝ ψ₁) z b a :=
        ((h1.1.contDiffAt (hW.mem_nhds hz)).isSymmSndFDerivAt (by simpa using le_infty_two)).eq a b
      have hsym2 : fderiv ℝ (fderiv ℝ ψ₂) z a b = fderiv ℝ (fderiv ℝ ψ₂) z b a :=
        ((h2.1.contDiffAt (hW.mem_nhds hz)).isSymmSndFDerivAt (by simpa using le_infty_two)).eq a b
      rw [hsym2, hsym1] at h1a
      have heq_rhs : (fderiv ℝ ψ₁ z b) 0 • fderiv ℝ C0 z a +
          ((fderiv ℝ (fderiv ℝ ψ₁) z b a) 0 • C0 z) +
          ((fderiv ℝ ψ₁ z b) 1 • fderiv ℝ C1 z a +
          ((fderiv ℝ (fderiv ℝ ψ₁) z b a) 1 • C1 z)) =
          (fderiv ℝ ψ₁ z a) 0 • fderiv ℝ C0 z b +
          ((fderiv ℝ (fderiv ℝ ψ₁) z b a) 0 • C0 z) +
          ((fderiv ℝ ψ₁ z a) 1 • fderiv ℝ C1 z b +
          ((fderiv ℝ (fderiv ℝ ψ₁) z b a) 1 • C1 z)) := by
        rw [← h1a, h2b]
      -- Cancel the common second-derivative terms
      change (fderiv ℝ ψ₁ z b) 0 • fderiv ℝ C0 z a + (fderiv ℝ ψ₁ z b) 1 • fderiv ℝ C1 z a =
        (fderiv ℝ ψ₁ z a) 0 • fderiv ℝ C0 z b + (fderiv ℝ ψ₁ z a) 1 • fderiv ℝ C1 z b
      apply plane_ext
      · have k := congrArg (fun q : Plane => q 0) heq_rhs
        simp at k ⊢; linarith
      · have k := congrArg (fun q : Plane => q 1) heq_rhs
        simp at k ⊢; linarith
    -- Step 2: antisymmetry inner (DA a x) (A z y) + inner (A z x) (DA a y) = 0
    have hDA_anti : ∀ a x y : Plane,
        inner ℝ (DA a x) (orthMap (C0 z) (C1 z) y) +
          inner ℝ (orthMap (C0 z) (C1 z) x) (DA a y) = 0 := by
      intro a x y
      have hAx : HasFDerivAt (fun w => orthMap (C0 w) (C1 w) x)
          (x 0 • fderiv ℝ C0 z + x 1 • fderiv ℝ C1 z) z :=
        ((hC0_diff z hz).hasFDerivAt.const_smul (x 0)).add
          ((hC1_diff z hz).hasFDerivAt.const_smul (x 1))
      have hAy : HasFDerivAt (fun w => orthMap (C0 w) (C1 w) y)
          (y 0 • fderiv ℝ C0 z + y 1 • fderiv ℝ C1 z) z :=
        ((hC0_diff z hz).hasFDerivAt.const_smul (y 0)).add
          ((hC1_diff z hz).hasFDerivAt.const_smul (y 1))
      have hin := hAx.inner ℝ hAy
      have hconst : HasFDerivAt (fun w => inner ℝ (orthMap (C0 w) (C1 w) x) (orthMap (C0 w) (C1 w) y))
          (0 : Plane →L[ℝ] ℝ) z :=
        (hasFDerivAt_const (inner ℝ x y) z).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hW.mem_nhds hz) (fun w hw => hA_inner w hw x y))
      have h0 := congrArg (fun L : Plane →L[ℝ] ℝ => L a) (hin.unique hconst)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply, add_apply, smul_apply,
        zero_apply] at h0
      linarith
    -- Step 3: Koszul 3-term cancellation
    let S : Plane → Plane → Plane → ℝ := fun a b c =>
      inner ℝ (DA a (fderiv ℝ ψ₁ z b)) (orthMap (C0 z) (C1 z) (fderiv ℝ ψ₁ z c))
    have hS0 : ∀ a b c : Plane, S a b c = 0 := by
      intro a b c
      have h1 := hDA_anti a (fderiv ℝ ψ₁ z b) (fderiv ℝ ψ₁ z c)
      have h2 := hDA_anti b (fderiv ℝ ψ₁ z c) (fderiv ℝ ψ₁ z a)
      have h3 := hDA_anti c (fderiv ℝ ψ₁ z a) (fderiv ℝ ψ₁ z b)
      have hs1 : S b a c = S a b c := by simp only [S, hDA_symm b a]
      have hs2 : S c b a = S b c a := by simp only [S, hDA_symm c b]
      have hs3 : S c a b = S a c b := by simp only [S, hDA_symm c a]
      have hc1 : inner ℝ (orthMap (C0 z) (C1 z) (fderiv ℝ ψ₁ z b)) (DA a (fderiv ℝ ψ₁ z c)) = S a c b := by
        rw [real_inner_comm]
      have hc2 : inner ℝ (orthMap (C0 z) (C1 z) (fderiv ℝ ψ₁ z c)) (DA b (fderiv ℝ ψ₁ z a)) = S b a c := by
        rw [real_inner_comm]
      have hc3 : inner ℝ (orthMap (C0 z) (C1 z) (fderiv ℝ ψ₁ z a)) (DA c (fderiv ℝ ψ₁ z b)) = S c b a := by
        rw [real_inner_comm]
      change S a b c = 0
      linarith
    -- Step 4: surjectivity of fderiv psi2 z and fderiv psi1 z gives DA a x = 0
    have hDA_zero : ∀ a x : Plane, DA a x = 0 := by
      intro a x
      have hΔ0 := hΔne z hz
      set b := mkP (cross x (u1 z) / Δ z) (cross (u0 z) x / Δ z)
      have hxb : x = fderiv ℝ ψ₁ z b := by
        rw [plane_lin_decomp (u0 z) (u1 z) x hΔ0]
        unfold b mkP; simp [map_add, map_smul, u0, u1, Δ]
      have hΔ20 := hΔ2ne z hz
      set p := DA a x
      set c := mkP (cross p (w1 z) / cross (w0 z) (w1 z))
                   (cross (w0 z) p / cross (w0 z) (w1 z))
      have hpc : p = orthMap (C0 z) (C1 z) (fderiv ℝ ψ₁ z c) := by
        rw [hA_eq z hz c]
        rw [plane_lin_decomp (w0 z) (w1 z) p hΔ20]
        unfold c mkP; simp [map_add, map_smul, w0, w1]
      have hpp : inner ℝ p p = 0 := by
        conv_rhs => rw [← hS0 a b c]
        simp only [S, ← hxb, ← hpc]
        rfl
      exact inner_self_eq_zero.mp hpp
    constructor
    · apply ContinuousLinearMap.ext; intro a
      have := hDA_zero a e0
      simpa [DA] using this
    · apply ContinuousLinearMap.ext; intro a
      have := hDA_zero a e1
      simpa [DA] using this
  -- Constancy of C0 and C1 on convex open W
  rcases hne with ⟨z₀, hz₀⟩
  have hC0_const : ∀ z ∈ W, C0 z = C0 z₀ := fun z hz =>
    hconv.is_const_of_fderivWithin_eq_zero
      (fun y hy => (hC0_diff y hy).differentiableWithinAt)
      (fun y hy => by rw [fderivWithin_of_isOpen hW hy, (hC_deriv_zero y hy).1])
      hz hz₀
  have hC1_const : ∀ z ∈ W, C1 z = C1 z₀ := fun z hz =>
    hconv.is_const_of_fderivWithin_eq_zero
      (fun y hy => (hC1_diff y hy).differentiableWithinAt)
      (fun y hy => by rw [fderivWithin_of_isOpen hW hy, (hC_deriv_zero y hy).2])
      hz hz₀
  -- Constancy of psi2 - orthMap (C0 z0) (C1 z0) (psi1) on W
  let L : Plane →L[ℝ] Plane := coord0.smulRight (C0 z₀) + coord1.smulRight (C1 z₀)
  let diff : Plane → Plane := ψ₂ - (L ∘ ψ₁)
  have hdiff_fd : ∀ z ∈ W, HasFDerivAt diff (0 : Plane →L[ℝ] Plane) z := by
    intro z hz
    have hd1 : DifferentiableAt ℝ ψ₁ z :=
      (h1.1.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hz)
    have hd2 : DifferentiableAt ℝ ψ₂ z :=
      (h2.1.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hz)
    have hsub : HasFDerivAt diff (fderiv ℝ ψ₂ z - L.comp (fderiv ℝ ψ₁ z)) z :=
      hd2.hasFDerivAt.sub (L.hasFDerivAt.comp z hd1.hasFDerivAt)
    have h0 : fderiv ℝ ψ₂ z - L.comp (fderiv ℝ ψ₁ z) = 0 := by
      apply ContinuousLinearMap.ext; intro v
      simp only [zero_apply, sub_apply, ContinuousLinearMap.comp_apply]
      have hLv : L (fderiv ℝ ψ₁ z v) = orthMap (C0 z) (C1 z) (fderiv ℝ ψ₁ z v) := by
        simp [L, orthMap, hC0_const z hz, hC1_const z hz]
      rw [hLv, hA_eq z hz v, sub_self]
    rw [h0] at hsub
    exact hsub
  have hdiff_const : ∀ z ∈ W, diff z = diff z₀ := fun z hz =>
    hconv.is_const_of_fderivWithin_eq_zero
      (fun y hy => (hdiff_fd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [fderivWithin_of_isOpen hW hy, (hdiff_fd y hy).fderiv])
      hz hz₀
  refine ⟨C0 z₀, C1 z₀, diff z₀, ?_, ?_, ?_, ?_⟩
  · have h := hA_inner z₀ hz₀ e0 e0
    simp only [orthMap, e0_zero, e0_one, one_smul, zero_smul, add_zero] at h
    rw [h, inner_plane]; simp
  · have h := hA_inner z₀ hz₀ e1 e1
    simp only [orthMap, e1_zero, e1_one, one_smul, zero_smul, zero_add] at h
    rw [h, inner_plane]; simp
  · have h := hA_inner z₀ hz₀ e0 e1
    simp only [orthMap, e0_zero, e0_one, e1_zero, e1_one, one_smul, zero_smul, add_zero, zero_add] at h
    rw [h, inner_plane]; simp
  · intro z hz
    have hdz := hdiff_const z hz
    have hL1 : L (ψ₁ z) = orthMap (C0 z₀) (C1 z₀) (ψ₁ z) := rfl
    change ψ₂ z - L (ψ₁ z) = diff z₀ at hdz
    rw [← hL1, ← hdz]
    abel

-- Gluing two developing maps on overlapping open sets with convex nonempty intersection
private lemma glue_localDev {g : MetricField} (hg : IsRiemannianMetricOn U0 g)
    {R₁ R₂ : Set Plane} (hR₁ : IsOpen R₁) (hR₂ : IsOpen R₂)
    (hconv : Convex ℝ (R₁ ∩ R₂)) (hne : (R₁ ∩ R₂).Nonempty)
    {ψ₁ ψ₂ : Plane → Plane} (h1 : IsLocalDevOn g R₁ ψ₁) (h2 : IsLocalDevOn g R₂ ψ₂) :
    ∃ ψ : Plane → Plane, IsLocalDevOn g (R₁ ∪ R₂) ψ := by
  classical
  rcases localDev_unique_on_convex hg (hR₁.inter hR₂) hconv hne
      (localDev_mono Set.inter_subset_right h2) (localDev_mono Set.inter_subset_left h1)
    with ⟨c0, c1, b, h00, h11, h01, heq⟩
  let ψ₂' : Plane → Plane := fun z => orthMap c0 c1 (ψ₂ z) + b
  have h2' : IsLocalDevOn g R₂ ψ₂' := localDev_comp_orth hR₂ h2 h00 h11 h01
  let ψ : Plane → Plane := fun z => if z ∈ R₁ then ψ₁ z else ψ₂' z
  have hψ_R1 : ∀ z ∈ R₁, ψ z = ψ₁ z := fun z hz => if_pos hz
  have hψ_R2 : ∀ z ∈ R₂, ψ z = ψ₂' z := by
    intro z hz
    by_cases hz1 : z ∈ R₁
    · simp only [ψ, if_pos hz1, heq z ⟨hz1, hz⟩]; rfl
    · simp only [ψ, if_neg hz1]
  refine ⟨ψ, ?_, ?_⟩
  · intro z hz
    rcases hz with hz1 | hz2
    · exact ((h1.1.contDiffAt (hR₁.mem_nhds hz1)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hR₁.mem_nhds hz1) hψ_R1)).contDiffWithinAt
    · exact ((h2'.1.contDiffAt (hR₂.mem_nhds hz2)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hR₂.mem_nhds hz2) hψ_R2)).contDiffWithinAt
  · intro z hz u v
    rcases hz with hz1 | hz2
    · have hfd : fderiv ℝ ψ z = fderiv ℝ ψ₁ z :=
        (Filter.eventuallyEq_of_mem (hR₁.mem_nhds hz1) hψ_R1).fderiv_eq
      rw [hfd, h1.2 z hz1 u v]
    · have hfd : fderiv ℝ ψ z = fderiv ℝ ψ₂' z :=
        (Filter.eventuallyEq_of_mem (hR₂.mem_nhds hz2) hψ_R2).fderiv_eq
      rw [hfd, h2'.2 z hz2 u v]

-- Open and closed rectangles in Plane
private def openRect (a b c d : ℝ) : Set Plane :=
  {z : Plane | a < z 0 ∧ z 0 < b ∧ c < z 1 ∧ z 1 < d}

private def closedRect (a b c d : ℝ) : Set Plane :=
  {z : Plane | a ≤ z 0 ∧ z 0 ≤ b ∧ c ≤ z 1 ∧ z 1 ≤ d}

private lemma isOpen_openRect (a b c d : ℝ) : IsOpen (openRect a b c d) := by
  have h : openRect a b c d =
      (coord0 ⁻¹' Set.Ioi a) ∩ (coord0 ⁻¹' Set.Iio b) ∩
      ((coord1 ⁻¹' Set.Ioi c) ∩ (coord1 ⁻¹' Set.Iio d)) := by
    ext z; simp [openRect, and_assoc]
  rw [h]
  exact ((isOpen_Ioi.preimage coord0.continuous).inter (isOpen_Iio.preimage coord0.continuous)).inter
    ((isOpen_Ioi.preimage coord1.continuous).inter (isOpen_Iio.preimage coord1.continuous))

private lemma convex_openRect (a b c d : ℝ) : Convex ℝ (openRect a b c d) := by
  have hlt : ∀ {u v p s t : ℝ}, p < u → p < v → 0 ≤ s → 0 ≤ t → s + t = 1 →
      p < s * u + t * v := by
    intro u v p s t hu hv hs ht hst
    by_cases hs0 : s = 0
    · have ht1 : t = 1 := by linarith
      rw [hs0, ht1]; linarith
    · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      have h1 : 0 < s * (u - p) := mul_pos hspos (sub_pos.mpr hu)
      have h2 : 0 ≤ t * (v - p) := mul_nonneg ht (le_of_lt (sub_pos.mpr hv))
      have hsum : s * u + t * v - p = s * (u - p) + t * (v - p) := by linear_combination p * hst
      linarith
  have hgt : ∀ {u v q s t : ℝ}, u < q → v < q → 0 ≤ s → 0 ≤ t → s + t = 1 →
      s * u + t * v < q := by
    intro u v q s t hu hv hs ht hst
    by_cases hs0 : s = 0
    · have ht1 : t = 1 := by linarith
      rw [hs0, ht1]; linarith
    · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      have h1 : 0 < s * (q - u) := mul_pos hspos (sub_pos.mpr hu)
      have h2 : 0 ≤ t * (q - v) := mul_nonneg ht (le_of_lt (sub_pos.mpr hv))
      have hsum : q - (s * u + t * v) = s * (q - u) + t * (q - v) := by linear_combination -q * hst
      linarith
  intro x hx y hy s t hs ht hst
  simp only [openRect, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  exact ⟨hlt hx.1 hy.1 hs ht hst, hgt hx.2.1 hy.2.1 hs ht hst,
         hlt hx.2.2.1 hy.2.2.1 hs ht hst, hgt hx.2.2.2 hy.2.2.2 hs ht hst⟩

private lemma nonempty_openRect {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    (openRect a b c d).Nonempty := by
  refine ⟨mkP ((a + b) / 2) ((c + d) / 2), ?_⟩
  simp only [openRect, Set.mem_ofPred_eq, mkP_zero, mkP_one]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma isCompact_closedRect (a b c d : ℝ) : IsCompact (closedRect a b c d) := by
  have hcl : IsClosed (closedRect a b c d) := by
    have h : closedRect a b c d =
        (coord0 ⁻¹' Set.Ici a) ∩ (coord0 ⁻¹' Set.Iic b) ∩
        ((coord1 ⁻¹' Set.Ici c) ∩ (coord1 ⁻¹' Set.Iic d)) := by
      ext z; simp [closedRect, and_assoc]
    rw [h]
    exact ((isClosed_Ici.preimage coord0.continuous).inter (isClosed_Iic.preimage coord0.continuous)).inter
      ((isClosed_Ici.preimage coord1.continuous).inter (isClosed_Iic.preimage coord1.continuous))
  let R : ℝ := |a| + |b| + |c| + |d| + 1
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Plane) R) hcl ?_
  intro z hz
  simp only [closedRect, Set.mem_ofPred_eq] at hz
  simp only [Metric.mem_closedBall, dist_zero_right]
  have h0 : |z 0| ≤ |a| + |b| := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le a, abs_nonneg b]
    · linarith [le_abs_self b, abs_nonneg a]
  have h1 : |z 1| ≤ |c| + |d| := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le c, abs_nonneg d]
    · linarith [le_abs_self d, abs_nonneg c]
  linarith [norm_le_abs_add_abs z]

-- Build a developing map on any open rectangle from IsFlatOn
private lemma exists_localDev_openRect {g : MetricField}
    (hg : IsRiemannianMetricOn U0 g) (hflat : IsFlatOn U0 g)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    ∃ ψ : Plane → Plane, IsLocalDevOn g (openRect a b c d) ψ := by
  -- For every z in Plane, IsFlatOn at expPolar z gives a flat chart neighborhood
  have hcov : ∀ z : Plane, ∃ (W : Set Plane) (ψ : Plane → Plane),
      IsOpen W ∧ z ∈ W ∧ IsLocalDevOn g W ψ := by
    intro z
    rcases hflat (expPolar z) (expPolar_mem_U0 z) with ⟨e, hmem, _, hce, _, heq⟩
    refine ⟨expPolar ⁻¹' e.source, e ∘ expPolar,
      e.open_source.preimage expPolar_contDiff.continuous, hmem, ?_, ?_⟩
    · exact hce.comp expPolar_contDiff.contDiffOn (Set.mapsTo_preimage _ _)
    · intro w hw u v
      have hed : DifferentiableAt ℝ e (expPolar w) :=
        (hce.differentiableOn (by simp)).differentiableAt (e.open_source.mem_nhds hw)
      have hfd : fderiv ℝ (e ∘ expPolar) w = (fderiv ℝ e (expPolar w)).comp (fderiv ℝ expPolar w) :=
        (hed.hasFDerivAt.comp w (expPolar_contDiff.differentiable (by simp) w).hasFDerivAt).fderiv
      rw [hfd]
      simp only [ContinuousLinearMap.comp_apply]
      exact (heq (expPolar w) hw (fderiv ℝ expPolar w u) (fderiv ℝ expPolar w v)).symm
  choose Wloc ψloc hWopen hWmem hWdev using hcov
  have hsub : closedRect a b c d ⊆ ⋃ z : Plane, Wloc z := fun z _ =>
    Set.mem_iUnion.mpr ⟨z, hWmem z⟩
  rcases lebesgue_number_lemma_of_metric (isCompact_closedRect a b c d) hWopen hsub with
    ⟨δ, hδpos, hδ⟩
  -- Choose N large enough that grid cell half-diameter < delta
  obtain ⟨N, hN⟩ := exists_nat_gt ((4 * ((b - a) + (d - c))) / δ + 1)
  have hNpos : 0 < N := by
    have hpos : (0 : ℝ) < (4 * ((b - a) + (d - c))) / δ + 1 := by
      have : 0 < 4 * ((b - a) + (d - c)) / δ := div_pos (by linarith) hδpos
      linarith
    exact Nat.cast_pos.mp (lt_trans hpos hN)
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  set ht : ℝ := (b - a) / N
  set hθ : ℝ := (d - c) / N
  set εt : ℝ := ht / 4
  set εθ : ℝ := hθ / 4
  have hht : 0 < ht := div_pos (sub_pos.mpr hab) hNreal
  have hhθ : 0 < hθ := div_pos (sub_pos.mpr hcd) hNreal
  have hεt : 0 < εt := div_pos hht (by norm_num)
  have hεθ : 0 < εθ := div_pos hhθ (by norm_num)
  have hsmall : ht + hθ < δ / 4 := by
    have h1 : (4 * ((b - a) + (d - c))) / δ < N := by linarith
    have h2 : 4 * ((b - a) + (d - c)) < (N : ℝ) * δ := (div_lt_iff₀ hδpos).mp h1
    have h3 : (b - a) / N + (d - c) / N = ((b - a) + (d - c)) / N := by ring
    rw [show ht + hθ = ((b - a) + (d - c)) / N from h3, div_lt_iff₀ hNreal]
    linarith
  -- Every grid cell (i < N, j < N) has a developing map
  have hcell : ∀ i < N, ∀ j < N,
      ∃ ψ : Plane → Plane, IsLocalDevOn g
        (openRect (a + i * ht - εt) (a + (i + 1) * ht + εt)
                  (c + j * hθ - εθ) (c + (j + 1) * hθ + εθ)) ψ := by
    intro i hi j hj
    let ctr : Plane := mkP (a + (i + 1 / 2) * ht) (c + (j + 1 / 2) * hθ)
    have hctr : ctr ∈ closedRect a b c d := by
      have hi' : (i : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hi
      have hj' : (j : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hj
      have hNht : (N : ℝ) * ht = b - a := mul_div_cancel₀ _ (ne_of_gt hNreal)
      have hNhθ : (N : ℝ) * hθ = d - c := mul_div_cancel₀ _ (ne_of_gt hNreal)
      simp only [closedRect, Set.mem_ofPred_eq, ctr, mkP_zero, mkP_one]
      refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) i],
              by nlinarith,
              by nlinarith [Nat.cast_nonneg (α := ℝ) j],
              by nlinarith⟩
    rcases hδ ctr hctr with ⟨z0, hball⟩
    refine ⟨ψloc z0, localDev_mono (Set.Subset.trans ?_ hball) (hWdev z0)⟩
    intro z hz
    simp only [openRect, Set.mem_ofPred_eq] at hz
    simp only [Metric.mem_ball, dist_eq_norm]
    have h0 : |(z - ctr) 0| ≤ 3 * ht / 4 := by
      simp only [PiLp.sub_apply, ctr, mkP_zero]
      have hεt_eq : εt = ht / 4 := rfl
      rw [abs_le]
      constructor <;> linarith
    have h1 : |(z - ctr) 1| ≤ 3 * hθ / 4 := by
      simp only [PiLp.sub_apply, ctr, mkP_one]
      have hεθ_eq : εθ = hθ / 4 := rfl
      rw [abs_le]
      constructor <;> linarith
    linarith [norm_le_abs_add_abs (z - ctr)]
  -- Step 1: glue along theta for each fixed row i < N
  have hrow : ∀ i < N, ∀ k < N,
      ∃ ψ : Plane → Plane, IsLocalDevOn g
        (openRect (a + i * ht - εt) (a + (i + 1) * ht + εt)
                  (c - εθ) (c + (k + 1) * hθ + εθ)) ψ := by
    intro i hi k
    induction k with
    | zero =>
      intro h0
      simpa using hcell i hi 0 h0
    | succ k ih =>
      intro hk
      rcases ih (Nat.lt_of_succ_lt hk) with ⟨ψA, hψA⟩
      rcases hcell i hi (k + 1) hk with ⟨ψB, hψB⟩
      set tlo := a + i * ht - εt
      set thi := a + (i + 1) * ht + εt
      set R₁ := openRect tlo thi (c - εθ) (c + ((k : ℝ) + 1) * hθ + εθ)
      set R₂ := openRect tlo thi (c + ((k : ℝ) + 1) * hθ - εθ) (c + ((k : ℝ) + 2) * hθ + εθ)
      have hψB' : IsLocalDevOn g R₂ ψB := by
        convert hψB using 2 <;> (push_cast; ring)
      have hinter : R₁ ∩ R₂ = openRect tlo thi
          (c + ((k : ℝ) + 1) * hθ - εθ) (c + ((k : ℝ) + 1) * hθ + εθ) := by
        ext z
        simp only [Set.mem_inter_iff, R₁, R₂, openRect, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨h1, h2, _, h4⟩, ⟨_, _, h3, _⟩⟩; exact ⟨h1, h2, h3, h4⟩
        · rintro ⟨h1, h2, h3, h4⟩
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          exact ⟨⟨h1, h2, by nlinarith, h4⟩, ⟨h1, h2, h3, by nlinarith⟩⟩
      have hunion : R₁ ∪ R₂ = openRect tlo thi (c - εθ) (c + ((k : ℝ) + 2) * hθ + εθ) := by
        ext z
        simp only [Set.mem_union, R₁, R₂, openRect, Set.mem_ofPred_eq]
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        constructor
        · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
          · exact ⟨h1, h2, h3, by nlinarith⟩
          · exact ⟨h1, h2, by nlinarith, h4⟩
        · rintro ⟨h1, h2, h3, h4⟩
          by_cases hmid : z 1 < c + ((k : ℝ) + 1) * hθ + εθ
          · exact Or.inl ⟨h1, h2, h3, hmid⟩
          · exact Or.inr ⟨h1, h2, by linarith, h4⟩
      rcases glue_localDev hg (isOpen_openRect _ _ _ _) (isOpen_openRect _ _ _ _)
          (hinter ▸ convex_openRect _ _ _ _)
          (hinter ▸ nonempty_openRect (by linarith) (by linarith)) hψA hψB' with ⟨ψ, hψ⟩
      rw [hunion] at hψ
      refine ⟨ψ, ?_⟩
      convert hψ using 2
      push_cast; ring_nf
  have hrow_full : ∀ i < N,
      ∃ ψ : Plane → Plane, IsLocalDevOn g
        (openRect (a + i * ht - εt) (a + (i + 1) * ht + εt) (c - εθ) (d + εθ)) ψ := by
    intro i hi
    rcases hrow i hi (N - 1) (Nat.sub_lt hNpos Nat.one_pos) with ⟨ψ, hψ⟩
    refine ⟨ψ, ?_⟩
    have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = N := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hNpos)]; simp
    have hNhθ : (N : ℝ) * hθ = d - c := mul_div_cancel₀ _ (ne_of_gt hNreal)
    convert hψ using 2
    rw [hN1, hNhθ]; ring
  -- Step 2: glue along t across rows i = 0..N-1
  have hgrid : ∀ m < N,
      ∃ ψ : Plane → Plane, IsLocalDevOn g
        (openRect (a - εt) (a + (m + 1) * ht + εt) (c - εθ) (d + εθ)) ψ := by
    intro m
    induction m with
    | zero =>
      intro h0
      simpa using hrow_full 0 h0
    | succ m ih =>
      intro hm
      rcases ih (Nat.lt_of_succ_lt hm) with ⟨ψA, hψA⟩
      rcases hrow_full (m + 1) hm with ⟨ψB, hψB⟩
      set R₁ := openRect (a - εt) (a + ((m : ℝ) + 1) * ht + εt) (c - εθ) (d + εθ)
      set R₂ := openRect (a + ((m : ℝ) + 1) * ht - εt) (a + ((m : ℝ) + 2) * ht + εt) (c - εθ) (d + εθ)
      have hψB' : IsLocalDevOn g R₂ ψB := by
        convert hψB using 2 <;> (push_cast; ring)
      have hinter : R₁ ∩ R₂ = openRect
          (a + ((m : ℝ) + 1) * ht - εt) (a + ((m : ℝ) + 1) * ht + εt) (c - εθ) (d + εθ) := by
        ext z
        simp only [Set.mem_inter_iff, R₁, R₂, openRect, Set.mem_ofPred_eq]
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        constructor
        · rintro ⟨⟨_, h2, h3, h4⟩, ⟨h1, _, _, _⟩⟩; exact ⟨h1, h2, h3, h4⟩
        · rintro ⟨h1, h2, h3, h4⟩
          exact ⟨⟨by nlinarith, h2, h3, h4⟩, ⟨h1, by nlinarith, h3, h4⟩⟩
      have hunion : R₁ ∪ R₂ = openRect (a - εt) (a + ((m : ℝ) + 2) * ht + εt) (c - εθ) (d + εθ) := by
        ext z
        simp only [Set.mem_union, R₁, R₂, openRect, Set.mem_ofPred_eq]
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        constructor
        · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
          · exact ⟨h1, by nlinarith, h3, h4⟩
          · exact ⟨by nlinarith, h2, h3, h4⟩
        · rintro ⟨h1, h2, h3, h4⟩
          by_cases hmid : z 0 < a + ((m : ℝ) + 1) * ht + εt
          · exact Or.inl ⟨h1, hmid, h3, h4⟩
          · exact Or.inr ⟨by linarith, h2, h3, h4⟩
      rcases glue_localDev hg (isOpen_openRect _ _ _ _) (isOpen_openRect _ _ _ _)
          (hinter ▸ convex_openRect _ _ _ _)
          (hinter ▸ nonempty_openRect (by linarith) (by linarith)) hψA hψB' with ⟨ψ, hψ⟩
      rw [hunion] at hψ
      refine ⟨ψ, ?_⟩
      convert hψ using 2
      push_cast; ring_nf
  rcases hgrid (N - 1) (Nat.sub_lt hNpos Nat.one_pos) with ⟨ψ, hψ⟩
  refine ⟨ψ, localDev_mono ?_ hψ⟩
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = N := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt hNpos)]; simp
  have hNht : (N : ℝ) * ht = b - a := mul_div_cancel₀ _ (ne_of_gt hNreal)
  intro z hz
  simp only [openRect, Set.mem_ofPred_eq] at hz ⊢
  rw [hN1, hNht]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩


-- Smoothness and shift-derivative helpers
private lemma contDiffAt_fderiv_one {G : Plane → Plane} {z : Plane}
    (hG : ContDiffAt ℝ ∞ G z) : ContDiffAt ℝ 1 (fderiv ℝ G) z :=
  hG.fderiv_right (m := 1) le_infty_two

private lemma contDiffAt_fderiv_two {G : Plane → Plane} {z : Plane}
    (hG : ContDiffAt ℝ ∞ G z) : ContDiffAt ℝ 2 (fderiv ℝ G) z :=
  hG.fderiv_right (m := 2) le_infty_three

private lemma fderiv_continuousOn {G : Plane → Plane} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ ∞ G Ω) : ContinuousOn (fderiv ℝ G) Ω :=
  fun _ hz => (contDiffAt_fderiv_one (hG.contDiffAt (hΩ.mem_nhds hz))).continuousAt.continuousWithinAt

private lemma fderiv2_continuousOn {G : Plane → Plane} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ ∞ G Ω) : ContinuousOn (fderiv ℝ (fderiv ℝ G)) Ω :=
  fun _ hz => ((contDiffAt_fderiv_two (hG.contDiffAt (hΩ.mem_nhds hz))).fderiv_right (m := 0)
    (by norm_num)).continuousAt.continuousWithinAt

private lemma continuousOn_slice_snd {F : ℝ × ℝ → ℝ} {S T : Set ℝ}
    (hF : ContinuousOn F (S ×ˢ T)) {t : ℝ} (ht : t ∈ S) :
    ContinuousOn (fun θ => F (t, θ)) T :=
  hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hθ => ⟨ht, hθ⟩)

private lemma continuousOn_slice_fst {F : ℝ × ℝ → ℝ} {S T : Set ℝ}
    (hF : ContinuousOn F (S ×ˢ T)) {θ : ℝ} (hθ : θ ∈ T) :
    ContinuousOn (fun t => F (t, θ)) S :=
  hF.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht, hθ⟩)

private lemma mkP_mem_openRect {a b c d t θ : ℝ}
    (ht1 : a < t) (ht2 : t < b) (hθ1 : c < θ) (hθ2 : θ < d) :
    mkP t θ ∈ openRect a b c d := by
  simp only [openRect, Set.mem_ofPred_eq, mkP_zero, mkP_one]
  exact ⟨ht1, ht2, hθ1, hθ2⟩

private lemma hasDerivAt_mkP_t (t θ : ℝ) : HasDerivAt (fun s => mkP s θ) e0 t := by
  have h := ((hasDerivAt_id t).smul_const e0).add_const (θ • e1)
  simpa [mkP] using h

private lemma hasDerivAt_mkP_θ (t θ : ℝ) : HasDerivAt (fun φ => mkP t φ) e1 θ := by
  have h := ((hasDerivAt_id θ).smul_const e1).const_add (t • e0)
  simpa [mkP] using h

private lemma hasFDerivAt_shift_2pi (z : Plane) :
    HasFDerivAt (fun w : Plane => w + (2 * Real.pi) • e1)
      (ContinuousLinearMap.id ℝ Plane) z :=
  (hasFDerivAt_id z).add_const ((2 * Real.pi) • e1)

private lemma hasFDerivAt_comp_shift {F : Plane → Plane} {z : Plane}
    (hF : DifferentiableAt ℝ F (z + (2 * Real.pi) • e1)) :
    HasFDerivAt (fun w => F (w + (2 * Real.pi) • e1))
      (fderiv ℝ F (z + (2 * Real.pi) • e1)) z := by
  have h := hF.hasFDerivAt.comp z (hasFDerivAt_shift_2pi z)
  rw [ContinuousLinearMap.comp_id] at h
  exact h

private lemma hasDerivAt_cross {f1 f2 : ℝ → Plane} {v1 v2 : Plane} {x : ℝ}
    (h1 : HasDerivAt f1 v1 x) (h2 : HasDerivAt f2 v2 x) :
    HasDerivAt (fun s => cross (f1 s) (f2 s)) (cross v1 (f2 x) + cross (f1 x) v2) x := by
  have hf10 := coord0.hasFDerivAt.comp_hasDerivAt x h1
  have hf11 := coord1.hasFDerivAt.comp_hasDerivAt x h1
  have hf20 := coord0.hasFDerivAt.comp_hasDerivAt x h2
  have hf21 := coord1.hasFDerivAt.comp_hasDerivAt x h2
  have hsub := (hf10.mul hf21).sub (hf11.mul hf20)
  refine hsub.congr_deriv ?_
  simp only [cross, Function.comp_apply, coord0_apply, coord1_apply]
  ring

private lemma continuousOn_cross {α : Type*} [TopologicalSpace α]
    {f1 f2 : α → Plane} {S : Set α}
    (hf1 : ContinuousOn f1 S) (hf2 : ContinuousOn f2 S) :
    ContinuousOn (fun p => cross (f1 p) (f2 p)) S := by
  have h : (fun p => cross (f1 p) (f2 p)) =
      fun p => coord0 (f1 p) * coord1 (f2 p) - coord1 (f1 p) * coord0 (f2 p) := rfl
  rw [h]
  exact ((coord0.continuous.comp_continuousOn hf1).mul
    (coord1.continuous.comp_continuousOn hf2)).sub
    ((coord1.continuous.comp_continuousOn hf1).mul
    (coord0.continuous.comp_continuousOn hf2))

-- Green theorem integrands as top-level defs so isDefEq stays instant
private noncomputable def greenDPhi (G : Plane → Plane) (t θ : ℝ) : ℝ :=
  cross (fderiv ℝ G (mkP t θ) e0) (fderiv ℝ G (mkP t θ) e1) +
  cross (G (mkP t θ)) (fderiv ℝ (fderiv ℝ G) (mkP t θ) e0 e1)

private noncomputable def greenDPsi (G : Plane → Plane) (t θ : ℝ) : ℝ :=
  cross (fderiv ℝ G (mkP t θ) e1) (fderiv ℝ G (mkP t θ) e0) +
  cross (G (mkP t θ)) (fderiv ℝ (fderiv ℝ G) (mkP t θ) e1 e0)

private lemma greenDPhi_continuousOn {M : ℝ} {G : Plane → Plane}
    (hG : ContDiffOn ℝ ∞ G (openRect (-M - 1) (M + 1) (-1) (2 * Real.pi + 1))) :
    ContinuousOn (fun p : ℝ × ℝ => greenDPhi G p.1 p.2)
      (Set.Icc (-M) M ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
  let Ω := openRect (-M - 1) (M + 1) (-1) (2 * Real.pi + 1)
  have hΩopen : IsOpen Ω := isOpen_openRect _ _ _ _
  have hmkP : Continuous (fun p : ℝ × ℝ => mkP p.1 p.2) :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have hmaps : Set.MapsTo (fun p : ℝ × ℝ => mkP p.1 p.2)
      (Set.Icc (-M) M ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) Ω := fun p hp =>
    mkP_mem_openRect (by linarith [hp.1.1]) (by linarith [hp.1.2])
      (by linarith [hp.2.1]) (by linarith [hp.2.2])
  have hfd := fderiv_continuousOn hΩopen hG
  have hfd2 := fderiv2_continuousOn hΩopen hG
  have h0 := (ContinuousLinearMap.apply ℝ Plane e0).continuous.comp_continuousOn
    (hfd.comp hmkP.continuousOn hmaps)
  have h1 := (ContinuousLinearMap.apply ℝ Plane e1).continuous.comp_continuousOn
    (hfd.comp hmkP.continuousOn hmaps)
  have hG' := hG.continuousOn.comp hmkP.continuousOn hmaps
  have h2 := (ContinuousLinearMap.apply ℝ Plane e1).continuous.comp_continuousOn
    ((ContinuousLinearMap.apply ℝ (Plane →L[ℝ] Plane) e0).continuous.comp_continuousOn
      (hfd2.comp hmkP.continuousOn hmaps))
  exact (continuousOn_cross h0 h1).add (continuousOn_cross hG' h2)

private lemma greenDPsi_continuousOn {M : ℝ} {G : Plane → Plane}
    (hG : ContDiffOn ℝ ∞ G (openRect (-M - 1) (M + 1) (-1) (2 * Real.pi + 1))) :
    ContinuousOn (fun p : ℝ × ℝ => greenDPsi G p.1 p.2)
      (Set.Icc (-M) M ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
  let Ω := openRect (-M - 1) (M + 1) (-1) (2 * Real.pi + 1)
  have hΩopen : IsOpen Ω := isOpen_openRect _ _ _ _
  have hmkP : Continuous (fun p : ℝ × ℝ => mkP p.1 p.2) :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have hmaps : Set.MapsTo (fun p : ℝ × ℝ => mkP p.1 p.2)
      (Set.Icc (-M) M ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) Ω := fun p hp =>
    mkP_mem_openRect (by linarith [hp.1.1]) (by linarith [hp.1.2])
      (by linarith [hp.2.1]) (by linarith [hp.2.2])
  have hfd := fderiv_continuousOn hΩopen hG
  have hfd2 := fderiv2_continuousOn hΩopen hG
  have h0 := (ContinuousLinearMap.apply ℝ Plane e0).continuous.comp_continuousOn
    (hfd.comp hmkP.continuousOn hmaps)
  have h1 := (ContinuousLinearMap.apply ℝ Plane e1).continuous.comp_continuousOn
    (hfd.comp hmkP.continuousOn hmaps)
  have hG' := hG.continuousOn.comp hmkP.continuousOn hmaps
  have h2 := (ContinuousLinearMap.apply ℝ Plane e0).continuous.comp_continuousOn
    ((ContinuousLinearMap.apply ℝ (Plane →L[ℝ] Plane) e1).continuous.comp_continuousOn
      (hfd2.comp hmkP.continuousOn hmaps))
  exact (continuousOn_cross h1 h0).add (continuousOn_cross hG' h2)

-- Green theorem on [-M, M] x [0, 2*pi] via Fubini + FTC + symmetry of second derivatives
private lemma green_rect {M : ℝ} (hM : 0 ≤ M) {G : Plane → Plane}
    (hG : ContDiffOn ℝ ∞ G (openRect (-M - 1) (M + 1) (-1) (2 * Real.pi + 1)))
    (hper : ∀ t ∈ Set.Icc (-M) M,
      cross (G (mkP t (2 * Real.pi))) (fderiv ℝ G (mkP t (2 * Real.pi)) e0) =
      cross (G (mkP t 0)) (fderiv ℝ G (mkP t 0) e0)) :
    2 * ∫ t in (-M)..M, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        cross (fderiv ℝ G (mkP t θ) e0) (fderiv ℝ G (mkP t θ) e1) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), cross (G (mkP M θ)) (fderiv ℝ G (mkP M θ) e1)) -
      (∫ θ in (0 : ℝ)..(2 * Real.pi), cross (G (mkP (-M) θ)) (fderiv ℝ G (mkP (-M) θ) e1)) := by
  let Ω := openRect (-M - 1) (M + 1) (-1) (2 * Real.pi + 1)
  have hΩopen : IsOpen Ω := isOpen_openRect _ _ _ _
  have hmem : ∀ t ∈ Set.Icc (-M) M, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), mkP t θ ∈ Ω :=
    fun t ht θ hθ => mkP_mem_openRect (by linarith [ht.1]) (by linarith [ht.2])
      (by linarith [hθ.1]) (by linarith [hθ.2])
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hmle : -M ≤ M := by linarith
  have hdΦ_cont := greenDPhi_continuousOn hG
  have hdΨ_cont := greenDPsi_continuousOn hG
  have hΦ_deriv : ∀ t ∈ Set.Icc (-M) M, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s => cross (G (mkP s θ)) (fderiv ℝ G (mkP s θ) e1))
        (greenDPhi G t θ) t := by
    intro t ht θ hθ
    have hcd : ContDiffAt ℝ ∞ G (mkP t θ) := hG.contDiffAt (hΩopen.mem_nhds (hmem t ht θ hθ))
    have hG1 : HasDerivAt (fun s => G (mkP s θ)) (fderiv ℝ G (mkP t θ) e0) t :=
      (hcd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_mkP_t t θ)
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ G) (mkP t θ) :=
      (contDiffAt_fderiv_one hcd).differentiableAt (by simp)
    have hG2 : HasDerivAt (fun s => fderiv ℝ G (mkP s θ) e1)
        (fderiv ℝ (fderiv ℝ G) (mkP t θ) e0 e1) t := by
      have hclm : HasFDerivAt (fun w => fderiv ℝ G w e1)
          ((fderiv ℝ (fderiv ℝ G) (mkP t θ)).flip e1) (mkP t θ) := by
        simpa using hfd_diff.hasFDerivAt.clm_apply (hasFDerivAt_const e1 (mkP t θ))
      have h := hclm.comp_hasDerivAt t (hasDerivAt_mkP_t t θ)
      rw [ContinuousLinearMap.flip_apply] at h
      exact h
    exact hasDerivAt_cross hG1 hG2
  have hΨ_deriv : ∀ t ∈ Set.Icc (-M) M, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun φ => cross (G (mkP t φ)) (fderiv ℝ G (mkP t φ) e0))
        (greenDPsi G t θ) θ := by
    intro t ht θ hθ
    have hcd : ContDiffAt ℝ ∞ G (mkP t θ) := hG.contDiffAt (hΩopen.mem_nhds (hmem t ht θ hθ))
    have hG1 : HasDerivAt (fun φ => G (mkP t φ)) (fderiv ℝ G (mkP t θ) e1) θ :=
      (hcd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_mkP_θ t θ)
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ G) (mkP t θ) :=
      (contDiffAt_fderiv_one hcd).differentiableAt (by simp)
    have hG2 : HasDerivAt (fun φ => fderiv ℝ G (mkP t φ) e0)
        (fderiv ℝ (fderiv ℝ G) (mkP t θ) e1 e0) θ := by
      have hclm : HasFDerivAt (fun w => fderiv ℝ G w e0)
          ((fderiv ℝ (fderiv ℝ G) (mkP t θ)).flip e0) (mkP t θ) := by
        simpa using hfd_diff.hasFDerivAt.clm_apply (hasFDerivAt_const e0 (mkP t θ))
      have h := hclm.comp_hasDerivAt θ (hasDerivAt_mkP_θ t θ)
      rw [ContinuousLinearMap.flip_apply] at h
      exact h
    exact hasDerivAt_cross hG1 hG2
  have hdiff_eq : ∀ t ∈ Set.Icc (-M) M, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      greenDPhi G t θ - greenDPsi G t θ =
        2 * cross (fderiv ℝ G (mkP t θ) e0) (fderiv ℝ G (mkP t θ) e1) := by
    intro t ht θ hθ
    have hcd : ContDiffAt ℝ ∞ G (mkP t θ) := hG.contDiffAt (hΩopen.mem_nhds (hmem t ht θ hθ))
    have hsym : fderiv ℝ (fderiv ℝ G) (mkP t θ) e0 e1 = fderiv ℝ (fderiv ℝ G) (mkP t θ) e1 e0 :=
      (hcd.isSymmSndFDerivAt (by simpa using le_infty_two)).eq e0 e1
    simp only [greenDPhi, greenDPsi, hsym,
      cross_antisymm (fderiv ℝ G (mkP t θ) e1) (fderiv ℝ G (mkP t θ) e0)]
    ring
  -- Step A: theta-integral of greenDPsi is 0
  have hdΨ_int_zero : ∀ t ∈ Set.Icc (-M) M,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), greenDPsi G t θ = 0 := by
    intro t ht
    have hcont : ContinuousOn (fun θ => greenDPsi G t θ) (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      continuousOn_slice_snd hdΨ_cont ht
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ hθ => hΨ_deriv t ht θ (by rwa [Set.uIcc_of_le h2pi] at hθ))
      (hcont.intervalIntegrable_of_Icc h2pi)]
    simp only [hper t ht, sub_self]
  -- Step B: swap double integral of greenDPhi
  have hswap : ∫ t in (-M)..M, ∫ θ in (0 : ℝ)..(2 * Real.pi), greenDPhi G t θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t in (-M)..M, greenDPhi G t θ := by
    simp_rw [intervalIntegral.integral_of_le hmle, intervalIntegral.integral_of_le h2pi]
    have hprod_int : MeasureTheory.Integrable (fun p : ℝ × ℝ => greenDPhi G p.1 p.2)
        ((MeasureTheory.volume.restrict (Set.Ioc (-M) M)).prod
         (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
      rw [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod]
      exact (hdΦ_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    exact MeasureTheory.integral_integral_swap hprod_int
  -- Step C: evaluate inner t-integral of greenDPhi by FTC
  have hdΦ_eval : ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t in (-M)..M, greenDPhi G t θ =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), cross (G (mkP M θ)) (fderiv ℝ G (mkP M θ) e1)) -
      (∫ θ in (0 : ℝ)..(2 * Real.pi), cross (G (mkP (-M) θ)) (fderiv ℝ G (mkP (-M) θ) e1)) := by
    have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ∫ t in (-M)..M, greenDPhi G t θ =
          cross (G (mkP M θ)) (fderiv ℝ G (mkP M θ) e1) -
          cross (G (mkP (-M) θ)) (fderiv ℝ G (mkP (-M) θ) e1) := by
      intro θ hθ
      have hcont : ContinuousOn (fun t => greenDPhi G t θ) (Set.Icc (-M) M) :=
        continuousOn_slice_fst hdΦ_cont hθ
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hΦ_deriv t (by rwa [Set.uIcc_of_le hmle] at ht) θ hθ)
        (hcont.intervalIntegrable_of_Icc hmle)
    rw [intervalIntegral.integral_congr (fun θ hθ => hpt θ (by rwa [Set.uIcc_of_le h2pi] at hθ))]
    have hΦ_cont : ∀ s ∈ Set.Icc (-M) M,
        ContinuousOn (fun θ => cross (G (mkP s θ)) (fderiv ℝ G (mkP s θ) e1))
          (Set.Icc (0 : ℝ) (2 * Real.pi)) := by
      intro s hs
      have hmk : Continuous (fun θ : ℝ => mkP s θ) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hG' := hG.continuousOn.comp hmk.continuousOn (fun θ hθ => hmem s hs θ hθ)
      have h1' := (ContinuousLinearMap.apply ℝ Plane e1).continuous.comp_continuousOn
        ((fderiv_continuousOn hΩopen hG).comp hmk.continuousOn (fun θ hθ => hmem s hs θ hθ))
      exact continuousOn_cross hG' h1'
    exact intervalIntegral.integral_sub
      ((hΦ_cont M ⟨by linarith, le_rfl⟩).intervalIntegrable_of_Icc h2pi)
      ((hΦ_cont (-M) ⟨le_rfl, by linarith⟩).intervalIntegrable_of_Icc h2pi)
  have hmain : ∫ t in (-M)..M, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      2 * cross (fderiv ℝ G (mkP t θ) e0) (fderiv ℝ G (mkP t θ) e1) =
      ∫ t in (-M)..M, ∫ θ in (0 : ℝ)..(2 * Real.pi), greenDPhi G t θ := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc (-M) M := by rwa [Set.uIcc_of_le hmle] at ht
    have hcongr_θ : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        2 * cross (fderiv ℝ G (mkP t θ) e0) (fderiv ℝ G (mkP t θ) e1) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (greenDPhi G t θ - greenDPsi G t θ) :=
      intervalIntegral.integral_congr (fun θ hθ =>
        (hdiff_eq t ht' θ (by rwa [Set.uIcc_of_le h2pi] at hθ)).symm)
    dsimp only
    rw [hcongr_θ]
    have hcont1 : ContinuousOn (fun θ => greenDPhi G t θ) (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      continuousOn_slice_snd hdΦ_cont ht'
    have hcont2 : ContinuousOn (fun θ => greenDPsi G t θ) (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      continuousOn_slice_snd hdΨ_cont ht'
    rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable_of_Icc h2pi)
        (hcont2.intervalIntegrable_of_Icc h2pi), hdΨ_int_zero t ht', sub_zero]
  have hpull : 2 * ∫ t in (-M)..M, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      cross (fderiv ℝ G (mkP t θ) e0) (fderiv ℝ G (mkP t θ) e1) =
      ∫ t in (-M)..M, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        2 * cross (fderiv ℝ G (mkP t θ) e0) (fderiv ℝ G (mkP t θ) e1) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext t
    rw [← intervalIntegral.integral_const_mul]
  rw [hpull, hmain, hswap, hdΦ_eval]

-- Modularized Part 2 of mo-278166 disproof

private lemma localDev_J_cont {g : MetricField} {W : Set Plane} {ψ : Plane → Plane}
    (hW : IsOpen W) (hψ : IsLocalDevOn g W ψ) :
    ContinuousOn (fun z => cross (fderiv ℝ ψ z e0) (fderiv ℝ ψ z e1)) W := by
  have hfd := fderiv_continuousOn hW hψ.1
  have h0 := (ContinuousLinearMap.apply ℝ Plane e0).continuous.comp_continuousOn hfd
  have h1 := (ContinuousLinearMap.apply ℝ Plane e1).continuous.comp_continuousOn hfd
  exact continuousOn_cross h0 h1

private lemma localDev_J_pos_of_pos {g : MetricField} (hg : IsRiemannianMetricOn U0 g)
    {W : Set Plane} {ψ : Plane → Plane} (hW : IsOpen W) (hconv : Convex ℝ W)
    (hψ : IsLocalDevOn g W ψ) {z₀ : Plane} (hz₀ : z₀ ∈ W)
    (hpos : 0 < cross (fderiv ℝ ψ z₀ e0) (fderiv ℝ ψ z₀ e1)) :
    ∀ z ∈ W, 0 < cross (fderiv ℝ ψ z e0) (fderiv ℝ ψ z e1) := by
  intro z hz
  by_contra hle
  push Not at hle
  have hne := localDev_cross_ne_zero hg hψ hz
  have hlt : cross (fderiv ℝ ψ z e0) (fderiv ℝ ψ z e1) < 0 := lt_of_le_of_ne hle hne
  let γ : ℝ → Plane := fun s => (1 - s) • z₀ + s • z
  have hγ_maps : Set.MapsTo γ (Set.Icc 0 1) W := fun s hs =>
    hconv hz₀ hz (by linarith [hs.2]) hs.1 (by ring)
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hcomp : ContinuousOn (fun s => cross (fderiv ℝ ψ (γ s) e0) (fderiv ℝ ψ (γ s) e1))
      (Set.Icc 0 1) := (localDev_J_cont hW hψ).comp hγ_cont.continuousOn hγ_maps
  have h0in : (0 : ℝ) ∈ Set.Icc (cross (fderiv ℝ ψ (γ 1) e0) (fderiv ℝ ψ (γ 1) e1))
      (cross (fderiv ℝ ψ (γ 0) e0) (fderiv ℝ ψ (γ 0) e1)) := by
    simp only [γ, sub_self, zero_smul, one_smul, zero_add, sub_zero, add_zero]
    exact ⟨le_of_lt hlt, le_of_lt hpos⟩
  rcases intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcomp h0in with ⟨s, hs, hs0⟩
  exact localDev_cross_ne_zero hg hψ (hγ_maps hs) hs0

private lemma exists_pos_localDev_base {g : MetricField}
    (hg : IsRiemannianMetricOn U0 g) (hflat : IsFlatOn U0 g) :
    ∃ F2 : Plane → Plane,
      IsLocalDevOn g (openRect (-3) 3 (-1) (2 * Real.pi + 1)) F2 ∧
      ∀ z ∈ openRect (-3) 3 (-1) (2 * Real.pi + 1),
        0 < cross (fderiv ℝ F2 z e0) (fderiv ℝ F2 z e1) := by
  rcases exists_localDev_openRect hg hflat (by linarith : (-3 : ℝ) < 3)
      (by linarith [Real.pi_pos] : (-1 : ℝ) < 2 * Real.pi + 1) with ⟨F2raw, hF2raw⟩
  have hz0 : mkP 0 0 ∈ openRect (-3) 3 (-1) (2 * Real.pi + 1) :=
    mkP_mem_openRect (by norm_num) (by norm_num) (by norm_num) (by linarith [Real.pi_pos])
  rcases lt_or_gt_of_ne (localDev_cross_ne_zero hg hF2raw hz0) with hneg | hpos
  · let F2 : Plane → Plane := fun z => orthMap e0 (-e1) (F2raw z) + 0
    have h00 : inner ℝ e0 e0 = 1 := by rw [inner_plane]; simp
    have h11 : inner ℝ (-e1) (-e1) = 1 := by rw [inner_plane]; simp
    have h01 : inner ℝ e0 (-e1) = 0 := by rw [inner_plane]; simp
    have hF2 : IsLocalDevOn g (openRect (-3) 3 (-1) (2 * Real.pi + 1)) F2 :=
      localDev_comp_orth (isOpen_openRect _ _ _ _) hF2raw h00 h11 h01
    have hfd_F2 : ∀ z ∈ openRect (-3) 3 (-1) (2 * Real.pi + 1),
        ∀ v : Plane, fderiv ℝ F2 z v = orthMap e0 (-e1) (fderiv ℝ F2raw z v) := by
      intro z hz v
      let L : Plane →L[ℝ] Plane := coord0.smulRight e0 + coord1.smulRight (-e1)
      have hd := (hF2raw.1.differentiableOn (by simp)).differentiableAt
        ((isOpen_openRect _ _ _ _).mem_nhds hz)
      have hF2eq : F2 = L ∘ F2raw := by ext w; simp [F2, L, orthMap]
      rw [hF2eq, (L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv]
      rfl
    have hpos0 : 0 < cross (fderiv ℝ F2 (mkP 0 0) e0) (fderiv ℝ F2 (mkP 0 0) e1) := by
      rw [hfd_F2 _ hz0 e0, hfd_F2 _ hz0 e1]
      unfold cross orthMap
      simp; unfold cross at hneg; linarith
    exact ⟨F2, hF2, localDev_J_pos_of_pos hg (isOpen_openRect _ _ _ _)
      (convex_openRect _ _ _ _) hF2 hz0 hpos0⟩
  · exact ⟨F2raw, hF2raw, localDev_J_pos_of_pos hg (isOpen_openRect _ _ _ _)
      (convex_openRect _ _ _ _) hF2raw hz0 hpos⟩

private lemma double_integral_pos_of_pos {J : ℝ × ℝ → ℝ}
    (hJ_cont : ContinuousOn J (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)))
    (hJ_pos : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi), 0 < J p) :
    0 < ∫ t in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), J (t, θ) := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hne : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
    ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, h2pi⟩⟩⟩
  rcases (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hne hJ_cont with
    ⟨p0, hp0_mem, hp0_min⟩
  have hm_pos : 0 < J p0 := hJ_pos p0 hp0_mem
  have hinner_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      2 * Real.pi * J p0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), J (t, θ) := by
    intro t ht
    have hcont : ContinuousOn (fun θ => J (t, θ)) (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      continuousOn_slice_snd hJ_cont ht
    have hle := intervalIntegral.integral_mono_on h2pi (intervalIntegrable_const (μ := MeasureTheory.volume))
      (hcont.intervalIntegrable_of_Icc h2pi) (fun θ hθ => hp0_min ⟨ht, hθ⟩)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    exact hle
  have hprod : MeasureTheory.Integrable J
      ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
       (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
    rw [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod]
    exact (hJ_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have houter_int : IntervalIntegrable (fun t : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), J (t, θ))
      MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    change MeasureTheory.Integrable _ (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))
    have hfeq : (fun t : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), J (t, θ)) =
        fun x => ∫ y in Set.Ioc (0 : ℝ) (2 * Real.pi), J (x, y) := by
      funext x; exact intervalIntegral.integral_of_le h2pi
    rw [hfeq]
    exact hprod.integral_prod_left
  have hle := intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_const (μ := MeasureTheory.volume)) houter_int hinner_ge
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at hle
  have hpos : 0 < 2 * Real.pi * J p0 := by positivity
  linarith

private lemma base_area_pos {g : MetricField} {F2 : Plane → Plane}
    (hF2 : IsLocalDevOn g (openRect (-3) 3 (-1) (2 * Real.pi + 1)) F2)
    (hF2_pos : ∀ z ∈ openRect (-3) 3 (-1) (2 * Real.pi + 1),
      0 < cross (fderiv ℝ F2 z e0) (fderiv ℝ F2 z e1)) :
    0 < ∫ t in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      cross (fderiv ℝ F2 (mkP t θ) e0) (fderiv ℝ F2 (mkP t θ) e1) := by
  have hmkP_cont : Continuous (fun p : ℝ × ℝ => mkP p.1 p.2) :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have hJ2_cont : ContinuousOn (fun p : ℝ × ℝ =>
      cross (fderiv ℝ F2 (mkP p.1 p.2) e0) (fderiv ℝ F2 (mkP p.1 p.2) e1))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
    refine (localDev_J_cont (isOpen_openRect _ _ _ _) hF2).comp hmkP_cont.continuousOn ?_
    intro p hp
    exact mkP_mem_openRect (by linarith [hp.1.1]) (by linarith [hp.1.2])
      (by linarith [hp.2.1]) (by linarith [hp.2.2])
  exact double_integral_pos_of_pos hJ2_cont (fun p hp =>
    hF2_pos _ (mkP_mem_openRect (by linarith [hp.1.1]) (by linarith [hp.1.2])
      (by linarith [hp.2.1]) (by linarith [hp.2.2])))

private lemma localDev_shift_2pi {g : MetricField} {a b : ℝ} {F : Plane → Plane}
    (hF : IsLocalDevOn g (openRect a b (-1) (2 * Real.pi + 1)) F) :
    IsLocalDevOn g (openRect a b (-1) 1) (fun z => F (z + (2 * Real.pi) • e1)) := by
  have hmaps : Set.MapsTo (fun z => z + (2 * Real.pi) • e1)
      (openRect a b (-1) 1) (openRect a b (-1) (2 * Real.pi + 1)) := by
    intro z hz
    simp only [openRect, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, e1_zero, e1_one, mul_zero, mul_one, add_zero] at hz ⊢
    exact ⟨hz.1, hz.2.1, by linarith [Real.pi_pos], by linarith⟩
  refine ⟨hF.1.comp (contDiffOn_id.add contDiffOn_const) hmaps, ?_⟩
  intro z hz u v
  have hFd : DifferentiableAt ℝ F (z + (2 * Real.pi) • e1) :=
    (hF.1.differentiableOn (by simp)).differentiableAt
      ((isOpen_openRect _ _ _ _).mem_nhds (hmaps hz))
  have hfd : fderiv ℝ (fun w => F (w + (2 * Real.pi) • e1)) z =
      fderiv ℝ F (z + (2 * Real.pi) • e1) := (hasFDerivAt_comp_shift hFd).fderiv
  have hfd_ep : fderiv ℝ expPolar (z + (2 * Real.pi) • e1) = fderiv ℝ expPolar z := by
    have h1 := (hasFDerivAt_comp_shift (expPolar_contDiff.differentiable (by simp)
      (z + (2 * Real.pi) • e1))).fderiv
    have heq : (fun w => expPolar (w + (2 * Real.pi) • e1)) = expPolar := by
      funext w; exact expPolar_periodic w
    rw [heq] at h1
    exact h1.symm
  rw [hfd, hF.2 _ (hmaps hz) u v, expPolar_periodic z, hfd_ep]

private lemma holonomy_det_one {g : MetricField} {F2 : Plane → Plane}
    (hF2 : IsLocalDevOn g (openRect (-3) 3 (-1) (2 * Real.pi + 1)) F2)
    (hF2_pos : ∀ z ∈ openRect (-3) 3 (-1) (2 * Real.pi + 1),
      0 < cross (fderiv ℝ F2 z e0) (fderiv ℝ F2 z e1))
    {q0 q1 b0 : Plane}
    (hq00 : inner ℝ q0 q0 = 1) (hq11 : inner ℝ q1 q1 = 1) (hq01 : inner ℝ q0 q1 = 0)
    (hhol2 : ∀ z ∈ openRect (-3) 3 (-1) 1,
      F2 (z + (2 * Real.pi) • e1) = orthMap q0 q1 (F2 z) + b0) :
    cross q0 q1 = 1 := by
  have hdet_sq : (cross q0 q1) ^ 2 = 1 := by
    have h00 := hq00; have h11 := hq11; have h01 := hq01
    rw [inner_plane] at h00 h11 h01
    unfold cross
    nlinarith
  have hz0 : mkP 0 0 ∈ openRect (-3) 3 (-1) 1 :=
    mkP_mem_openRect (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hz0_big : mkP 0 0 ∈ openRect (-3) 3 (-1) (2 * Real.pi + 1) :=
    mkP_mem_openRect (by norm_num) (by norm_num) (by norm_num) (by linarith [Real.pi_pos])
  have hz0s_big : mkP 0 0 + (2 * Real.pi) • e1 ∈ openRect (-3) 3 (-1) (2 * Real.pi + 1) := by
    have : mkP 0 0 + (2 * Real.pi) • e1 = mkP 0 (2 * Real.pi) := by apply plane_ext <;> simp
    rw [this]
    exact mkP_mem_openRect (by norm_num) (by norm_num) (by linarith [Real.pi_pos]) (by linarith)
  let L : Plane →L[ℝ] Plane := coord0.smulRight q0 + coord1.smulRight q1
  have hF2d1 : DifferentiableAt ℝ F2 (mkP 0 0) :=
    (hF2.1.differentiableOn (by simp)).differentiableAt ((isOpen_openRect _ _ _ _).mem_nhds hz0_big)
  have hF2d2 : DifferentiableAt ℝ F2 (mkP 0 0 + (2 * Real.pi) • e1) :=
    (hF2.1.differentiableOn (by simp)).differentiableAt ((isOpen_openRect _ _ _ _).mem_nhds hz0s_big)
  have hlhs := hasFDerivAt_comp_shift hF2d2
  have hrhs : HasFDerivAt (fun w => L (F2 w) + b0)
      (L.comp (fderiv ℝ F2 (mkP 0 0))) (mkP 0 0) :=
    (L.hasFDerivAt.comp (mkP 0 0) hF2d1.hasFDerivAt).add_const b0
  have hfd_eq := hlhs.unique (hrhs.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem ((isOpen_openRect _ _ _ _).mem_nhds hz0) hhol2))
  have hcross_L : ∀ x y : Plane, cross (L x) (L y) = cross q0 q1 * cross x y := by
    intro x y
    unfold cross
    simp only [L, add_apply, ContinuousLinearMap.smulRight_apply, coord0_apply, coord1_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have heq_j : cross (fderiv ℝ F2 (mkP 0 0 + (2 * Real.pi) • e1) e0)
      (fderiv ℝ F2 (mkP 0 0 + (2 * Real.pi) • e1) e1) =
      cross q0 q1 * cross (fderiv ℝ F2 (mkP 0 0) e0) (fderiv ℝ F2 (mkP 0 0) e1) := by
    rw [hfd_eq]
    exact hcross_L _ _
  have hp1 := hF2_pos _ hz0_big
  have hp2 := hF2_pos _ hz0s_big
  have hqpos : 0 < cross q0 q1 := by nlinarith
  nlinarith

private lemma exists_aligned_FM {g : MetricField}
    (hg : IsRiemannianMetricOn U0 g) (hflat : IsFlatOn U0 g)
    {F2 : Plane → Plane}
    (hF2 : IsLocalDevOn g (openRect (-3) 3 (-1) (2 * Real.pi + 1)) F2)
    (hF2_pos : ∀ z ∈ openRect (-3) 3 (-1) (2 * Real.pi + 1),
      0 < cross (fderiv ℝ F2 z e0) (fderiv ℝ F2 z e1))
    {q0 q1 b0 : Plane}
    (hhol2 : ∀ z ∈ openRect (-3) 3 (-1) 1,
      F2 (z + (2 * Real.pi) • e1) = orthMap q0 q1 (F2 z) + b0)
    {M : ℝ} (hM : 2 ≤ M) :
    ∃ FM : Plane → Plane,
      IsLocalDevOn g (openRect (-M - 1) (M + 1) (-1) (2 * Real.pi + 1)) FM ∧
      (∀ z ∈ openRect (-2) 2 (-1) (2 * Real.pi + 1), FM z = F2 z) ∧
      (∀ z ∈ openRect (-M - 1) (M + 1) (-1) (2 * Real.pi + 1),
        0 < cross (fderiv ℝ FM z e0) (fderiv ℝ FM z e1)) ∧
      (∀ z ∈ openRect (-M - 1) (M + 1) (-1) 1,
        FM (z + (2 * Real.pi) • e1) = orthMap q0 q1 (FM z) + b0) := by
  rcases exists_localDev_openRect hg hflat (by linarith : -M - 1 < M + 1)
      (by linarith [Real.pi_pos] : (-1 : ℝ) < 2 * Real.pi + 1) with ⟨FMraw, hFMraw⟩
  have hsub2 : openRect (-2) 2 (-1) (2 * Real.pi + 1) ⊆
      openRect (-M - 1) (M + 1) (-1) (2 * Real.pi + 1) := by
    intro z hz; exact ⟨by linarith [hz.1], by linarith [hz.2.1], hz.2.2.1, hz.2.2.2⟩
  have hsub3 : openRect (-2) 2 (-1) (2 * Real.pi + 1) ⊆
      openRect (-3) 3 (-1) (2 * Real.pi + 1) := by
    intro z hz; exact ⟨by linarith [hz.1], by linarith [hz.2.1], hz.2.2.1, hz.2.2.2⟩
  rcases localDev_unique_on_convex hg (isOpen_openRect _ _ _ _) (convex_openRect _ _ _ _)
      (nonempty_openRect (by norm_num) (by linarith [Real.pi_pos]))
      (localDev_mono hsub2 hFMraw) (localDev_mono hsub3 hF2) with
    ⟨r0, r1, v0, hr00, hr11, hr01, halign⟩
  let FM : Plane → Plane := fun z => orthMap r0 r1 (FMraw z) + v0
  have hFM : IsLocalDevOn g (openRect (-M - 1) (M + 1) (-1) (2 * Real.pi + 1)) FM :=
    localDev_comp_orth (isOpen_openRect _ _ _ _) hFMraw hr00 hr11 hr01
  have hFM_eq : ∀ z ∈ openRect (-2) 2 (-1) (2 * Real.pi + 1), FM z = F2 z :=
    fun z hz => (halign z hz).symm
  have hz0 : mkP 0 0 ∈ openRect (-2) 2 (-1) (2 * Real.pi + 1) :=
    mkP_mem_openRect (by norm_num) (by norm_num) (by norm_num) (by linarith [Real.pi_pos])
  have hfd0 : fderiv ℝ FM (mkP 0 0) = fderiv ℝ F2 (mkP 0 0) :=
    (Filter.eventuallyEq_of_mem ((isOpen_openRect _ _ _ _).mem_nhds hz0) hFM_eq).fderiv_eq
  have hpos0 : 0 < cross (fderiv ℝ FM (mkP 0 0) e0) (fderiv ℝ FM (mkP 0 0) e1) := by
    rw [hfd0]; exact hF2_pos _ (hsub3 hz0)
  have hFM_pos := localDev_J_pos_of_pos hg (isOpen_openRect _ _ _ _)
    (convex_openRect _ _ _ _) hFM (hsub2 hz0) hpos0
  rcases localDev_unique_on_convex hg (isOpen_openRect _ _ _ _) (convex_openRect _ _ _ _)
      (nonempty_openRect (by linarith) (by norm_num))
      (localDev_mono (show openRect (-M - 1) (M + 1) (-1) 1 ⊆
        openRect (-M - 1) (M + 1) (-1) (2 * Real.pi + 1) from
        fun z hz => ⟨hz.1, hz.2.1, hz.2.2.1, by linarith [hz.2.2.2, Real.pi_pos]⟩) hFM)
      (localDev_shift_2pi hFM) with ⟨q0', q1', b0', _, _, _, hholM⟩
  have hq_eq : q0' = q0 ∧ q1' = q1 ∧ b0' = b0 := by
    have heq_small : ∀ z ∈ openRect (-2) 2 (-1) 1,
        orthMap q0' q1' (F2 z) + b0' = orthMap q0 q1 (F2 z) + b0 := by
      intro z hz
      have hz2 : z ∈ openRect (-2) 2 (-1) (2 * Real.pi + 1) :=
        ⟨hz.1, hz.2.1, hz.2.2.1, by linarith [hz.2.2.2, Real.pi_pos]⟩
      have hz2s : z + (2 * Real.pi) • e1 ∈ openRect (-2) 2 (-1) (2 * Real.pi + 1) := by
        simp only [openRect, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, e1_zero, e1_one, mul_zero, mul_one, add_zero] at hz ⊢
        exact ⟨hz.1, hz.2.1, by linarith [Real.pi_pos], by linarith⟩
      have hzM : z ∈ openRect (-M - 1) (M + 1) (-1) 1 :=
        ⟨by linarith [hz.1], by linarith [hz.2.1], hz.2.2.1, hz.2.2.2⟩
      have hz3 : z ∈ openRect (-3) 3 (-1) 1 :=
        ⟨by linarith [hz.1], by linarith [hz.2.1], hz.2.2.1, hz.2.2.2⟩
      rw [← hFM_eq z hz2, ← hholM z hzM, hFM_eq _ hz2s, hhol2 z hz3, hFM_eq z hz2]
    let L' : Plane →L[ℝ] Plane := coord0.smulRight q0' + coord1.smulRight q1'
    let L : Plane →L[ℝ] Plane := coord0.smulRight q0 + coord1.smulRight q1
    have hz0' : mkP 0 0 ∈ openRect (-2) 2 (-1) 1 :=
      mkP_mem_openRect (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hF2d : DifferentiableAt ℝ F2 (mkP 0 0) :=
      (hF2.1.differentiableOn (by simp)).differentiableAt
        ((isOpen_openRect _ _ _ _).mem_nhds (hsub3 hz0))
    have h1 : HasFDerivAt (fun w => L' (F2 w) + b0') (L'.comp (fderiv ℝ F2 (mkP 0 0))) (mkP 0 0) :=
      (L'.hasFDerivAt.comp (mkP 0 0) hF2d.hasFDerivAt).add_const b0'
    have h2 : HasFDerivAt (fun w => L (F2 w) + b0) (L.comp (fderiv ℝ F2 (mkP 0 0))) (mkP 0 0) :=
      (L.hasFDerivAt.comp (mkP 0 0) hF2d.hasFDerivAt).add_const b0
    have hL_eq : L'.comp (fderiv ℝ F2 (mkP 0 0)) = L.comp (fderiv ℝ F2 (mkP 0 0)) :=
      h1.unique (h2.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem ((isOpen_openRect _ _ _ _).mem_nhds hz0') heq_small))
    have hΔ0 : cross (fderiv ℝ F2 (mkP 0 0) e0) (fderiv ℝ F2 (mkP 0 0) e1) ≠ 0 :=
      ne_of_gt (hF2_pos _ (hsub3 hz0))
    have hLpt : ∀ x : Plane, L' x = L x := by
      intro x
      set u0 := fderiv ℝ F2 (mkP 0 0) e0
      set u1 := fderiv ℝ F2 (mkP 0 0) e1
      set v := mkP (cross x u1 / cross u0 u1) (cross u0 x / cross u0 u1)
      have hxv : x = fderiv ℝ F2 (mkP 0 0) v := by
        rw [plane_lin_decomp u0 u1 x hΔ0]
        change (cross x u1 / cross u0 u1) • u0 + (cross u0 x / cross u0 u1) • u1 =
          fderiv ℝ F2 (mkP 0 0) ((cross x u1 / cross u0 u1) • e0 + (cross u0 x / cross u0 u1) • e1)
        rw [map_add, map_smul, map_smul]
      rw [hxv]
      exact congrArg (fun T : Plane →L[ℝ] Plane => T v) hL_eq
    have hq0e : q0' = q0 := by simpa [L', L] using hLpt e0
    have hq1e : q1' = q1 := by simpa [L', L] using hLpt e1
    have hb0e : b0' = b0 := by
      have := heq_small (mkP 0 0) hz0'
      rw [hq0e, hq1e] at this
      exact add_left_cancel this
    exact ⟨hq0e, hq1e, hb0e⟩
  refine ⟨FM, hFM, hFM_eq, hFM_pos, ?_⟩
  intro z hz
  rw [hholM z hz, hq_eq.1, hq_eq.2.1, hq_eq.2.2]

private lemma localDev_norm_e1 {g : MetricField}
    (hXunit : ∀ p ∈ U0, g p (X0 p) (X0 p) = 1)
    {W : Set Plane} {ψ : Plane → Plane} (hψ : IsLocalDevOn g W ψ)
    {z : Plane} (hz : z ∈ W) :
    ‖fderiv ℝ ψ z e1‖ ≤ Real.exp (-2 * |z 0|) := by
  have hsq : ‖fderiv ℝ ψ z e1‖ ^ 2 = (Real.exp (2 * z 0) + Real.exp (- (2 * z 0)))⁻¹ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hψ.2 z hz e1 e1]
    have hX := X0_expPolar z
    set s := Real.exp (2 * z 0) + Real.exp (- (2 * z 0))
    have hspos : 0 < s := add_pos (Real.exp_pos _) (Real.exp_pos _)
    have he1_eq : fderiv ℝ expPolar z e1 = s⁻¹ • X0 (expPolar z) := by
      rw [hX, smul_smul, inv_mul_cancel₀ (ne_of_gt hspos), one_smul]
    rw [he1_eq, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
        hXunit (expPolar z) (expPolar_mem_U0 z)]
    ring
  have hspos : 0 < Real.exp (2 * z 0) + Real.exp (- (2 * z 0)) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hnorm_eq : ‖fderiv ℝ ψ z e1‖ = (Real.exp (2 * z 0) + Real.exp (- (2 * z 0)))⁻¹ := by
    have h1 : 0 ≤ ‖fderiv ℝ ψ z e1‖ := norm_nonneg _
    have h2 : 0 ≤ (Real.exp (2 * z 0) + Real.exp (- (2 * z 0)))⁻¹ := inv_nonneg.mpr (le_of_lt hspos)
    nlinarith
  rw [hnorm_eq]
  have hge : Real.exp (2 * |z 0|) ≤ Real.exp (2 * z 0) + Real.exp (- (2 * z 0)) := by
    rcases le_or_gt 0 (z 0) with hnn | hneg
    · rw [abs_of_nonneg hnn]; linarith [Real.exp_pos (- (2 * z 0))]
    · rw [abs_of_neg hneg, mul_neg]
      linarith [Real.exp_pos (2 * z 0)]
  calc (Real.exp (2 * z 0) + Real.exp (- (2 * z 0)))⁻¹
      ≤ (Real.exp (2 * |z 0|))⁻¹ := inv_anti₀ (Real.exp_pos _) hge
    _ = Real.exp (-2 * |z 0|) := by rw [← Real.exp_neg]; ring_nf

private lemma localDev_disp_bound {g : MetricField}
    (hXunit : ∀ p ∈ U0, g p (X0 p) (X0 p) = 1)
    {M : ℝ} {G : Plane → Plane}
    (hG : IsLocalDevOn g (openRect (-M - 1) (M + 1) (-1) (2 * Real.pi + 1)) G)
    {t : ℝ} (ht : t ∈ Set.Icc (-M) M) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    ‖G (mkP t θ) - G (mkP t 0)‖ ≤ 2 * Real.pi * Real.exp (-2 * |t|) := by
  have hΩ := isOpen_openRect (-M - 1) (M + 1) (-1) (2 * Real.pi + 1)
  have hmem : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      mkP t φ ∈ openRect (-M - 1) (M + 1) (-1) (2 * Real.pi + 1) := fun φ hφ =>
    mkP_mem_openRect (by linarith [ht.1]) (by linarith [ht.2])
      (by linarith [hφ.1]) (by linarith [hφ.2])
  have hd : ∀ φ ∈ Set.uIcc (0 : ℝ) θ,
      HasDerivAt (fun s => G (mkP t s)) (fderiv ℝ G (mkP t φ) e1) φ := by
    intro φ hφ
    rw [Set.uIcc_of_le hθ.1] at hφ
    have hφ' : φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨hφ.1, le_trans hφ.2 hθ.2⟩
    have hGd := (hG.1.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds (hmem φ hφ'))
    exact hGd.hasFDerivAt.comp_hasDerivAt φ (hasDerivAt_mkP_θ t φ)
  have hcont : ContinuousOn (fun φ => fderiv ℝ G (mkP t φ) e1) (Set.Icc (0 : ℝ) θ) := by
    have hfd := fderiv_continuousOn hΩ hG.1
    have hmk : Continuous (fun φ : ℝ => mkP t φ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (ContinuousLinearMap.apply ℝ Plane e1).continuous.comp_continuousOn
      (hfd.comp hmk.continuousOn (fun φ hφ => hmem φ ⟨hφ.1, le_trans hφ.2 hθ.2⟩))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable_of_Icc hθ.1)
  rw [← hftc]
  have hbn : ∀ φ ∈ Set.uIoc (0 : ℝ) θ, ‖fderiv ℝ G (mkP t φ) e1‖ ≤ Real.exp (-2 * |t|) := by
    intro φ hφ
    rw [Set.uIoc_of_le hθ.1] at hφ
    have hφ' : φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨le_of_lt hφ.1, le_trans hφ.2 hθ.2⟩
    simpa using localDev_norm_e1 hXunit hG (hmem φ hφ')
  calc ‖∫ φ in (0 : ℝ)..θ, fderiv ℝ G (mkP t φ) e1‖
      ≤ Real.exp (-2 * |t|) * |θ - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbn
    _ = θ * Real.exp (-2 * |t|) := by rw [sub_zero, abs_of_nonneg hθ.1, mul_comm]
    _ ≤ 2 * Real.pi * Real.exp (-2 * |t|) :=
        mul_le_mul_of_nonneg_right hθ.2 (le_of_lt (Real.exp_pos _))

private lemma area_lower_bound {g : MetricField} {M : ℝ} (hM : 2 ≤ M)
    {F2 FM : Plane → Plane}
    (hFM : IsLocalDevOn g (openRect (-M - 1) (M + 1) (-1) (2 * Real.pi + 1)) FM)
    (hFM_eq : ∀ z ∈ openRect (-2) 2 (-1) (2 * Real.pi + 1), FM z = F2 z)
    (hFM_pos : ∀ z ∈ openRect (-M - 1) (M + 1) (-1) (2 * Real.pi + 1),
      0 < cross (fderiv ℝ FM z e0) (fderiv ℝ FM z e1)) :
    (∫ t in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        cross (fderiv ℝ F2 (mkP t θ) e0) (fderiv ℝ F2 (mkP t θ) e1)) ≤
      ∫ t in (-M)..M, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        cross (fderiv ℝ FM (mkP t θ) e0) (fderiv ℝ FM (mkP t θ) e1) := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hmle : -M ≤ M := by linarith
  have hA0_eq : (∫ t in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        cross (fderiv ℝ F2 (mkP t θ) e0) (fderiv ℝ F2 (mkP t θ) e1)) =
      ∫ t in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        cross (fderiv ℝ FM (mkP t θ) e0) (fderiv ℝ FM (mkP t θ) e1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [Set.uIcc_of_le h2pi] at hθ
    have hz : mkP t θ ∈ openRect (-2) 2 (-1) (2 * Real.pi + 1) :=
      mkP_mem_openRect (by linarith [ht.1]) (by linarith [ht.2]) (by linarith [hθ.1]) (by linarith [hθ.2])
    have hfd : fderiv ℝ FM (mkP t θ) = fderiv ℝ F2 (mkP t θ) :=
      (Filter.eventuallyEq_of_mem ((isOpen_openRect _ _ _ _).mem_nhds hz) hFM_eq).fderiv_eq
    dsimp only
    rw [← hfd]
  rw [hA0_eq, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hmle]
  let f : ℝ → ℝ := fun t => ∫ θ in (0 : ℝ)..(2 * Real.pi),
    cross (fderiv ℝ FM (mkP t θ) e0) (fderiv ℝ FM (mkP t θ) e1)
  have hf_nn : ∀ t ∈ Set.Icc (-M) M, 0 ≤ f t := by
    intro t ht
    apply intervalIntegral.integral_nonneg h2pi
    intro θ hθ
    exact le_of_lt (hFM_pos _ (mkP_mem_openRect (by linarith [ht.1]) (by linarith [ht.2])
      (by linarith [hθ.1]) (by linarith [hθ.2])))
  have hf_int : MeasureTheory.IntegrableOn f (Set.Ioc (-M) M) := by
    have hmkP_cont : Continuous (fun p : ℝ × ℝ => mkP p.1 p.2) :=
      (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
    have hJM_cont : ContinuousOn (fun p : ℝ × ℝ =>
        cross (fderiv ℝ FM (mkP p.1 p.2) e0) (fderiv ℝ FM (mkP p.1 p.2) e1))
        (Set.Icc (-M) M ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
      refine (localDev_J_cont (isOpen_openRect _ _ _ _) hFM).comp hmkP_cont.continuousOn ?_
      intro p hp
      exact mkP_mem_openRect (by linarith [hp.1.1]) (by linarith [hp.1.2])
        (by linarith [hp.2.1]) (by linarith [hp.2.2])
    have hprod : MeasureTheory.Integrable (fun p : ℝ × ℝ =>
        cross (fderiv ℝ FM (mkP p.1 p.2) e0) (fderiv ℝ FM (mkP p.1 p.2) e1))
        ((MeasureTheory.volume.restrict (Set.Ioc (-M) M)).prod
         (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
      rw [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod]
      exact (hJM_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    change MeasureTheory.Integrable f (MeasureTheory.volume.restrict (Set.Ioc (-M) M))
    have hfeq : f = fun x => ∫ y in Set.Ioc (0 : ℝ) (2 * Real.pi),
        cross (fderiv ℝ FM (mkP x y) e0) (fderiv ℝ FM (mkP x y) e1) := by
      ext x; exact intervalIntegral.integral_of_le h2pi
    rw [hfeq]
    exact hprod.integral_prod_left
  exact MeasureTheory.setIntegral_mono_set hf_int
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc
      (fun t ht => hf_nn t (Set.Ioc_subset_Icc_self ht)))
    (Filter.Eventually.of_forall (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))

private lemma case_periodic {g : MetricField}
    (hg : IsRiemannianMetricOn U0 g) (hflat : IsFlatOn U0 g)
    (hXunit : ∀ p ∈ U0, g p (X0 p) (X0 p) = 1)
    {F2 : Plane → Plane}
    (hF2 : IsLocalDevOn g (openRect (-3) 3 (-1) (2 * Real.pi + 1)) F2)
    (hF2_pos : ∀ z ∈ openRect (-3) 3 (-1) (2 * Real.pi + 1),
      0 < cross (fderiv ℝ F2 z e0) (fderiv ℝ F2 z e1))
    {q0 q1 : Plane}
    (hQ_id : ∀ x : Plane, orthMap q0 q1 x = x)
    (hhol2 : ∀ z ∈ openRect (-3) 3 (-1) 1,
      F2 (z + (2 * Real.pi) • e1) = orthMap q0 q1 (F2 z) + 0) : False := by
  let A0 : ℝ := ∫ t in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
    cross (fderiv ℝ F2 (mkP t θ) e0) (fderiv ℝ F2 (mkP t θ) e1)
  have hA0_pos : 0 < A0 := base_area_pos hF2 hF2_pos
  obtain ⟨M0, hM0⟩ := exists_nat_gt ((2 * Real.pi) ^ 2 / A0 + 2)
  set M : ℝ := max 2 M0
  have hM2 : 2 ≤ M := le_max_left _ _
  rcases exists_aligned_FM hg hflat hF2 hF2_pos hhol2 hM2 with
    ⟨FM, hFM, hFM_eq, hFM_pos, hFM_hol⟩
  have hper : ∀ t ∈ Set.Icc (-M) M,
      cross (FM (mkP t (2 * Real.pi))) (fderiv ℝ FM (mkP t (2 * Real.pi)) e0) =
      cross (FM (mkP t 0)) (fderiv ℝ FM (mkP t 0) e0) := by
    intro t ht
    have hz : mkP t 0 ∈ openRect (-M - 1) (M + 1) (-1) 1 :=
      mkP_mem_openRect (by linarith [ht.1]) (by linarith [ht.2]) (by norm_num) (by norm_num)
    have hmk : mkP t (2 * Real.pi) = mkP t 0 + (2 * Real.pi) • e1 := by
      apply plane_ext <;> simp
    rw [hmk]
    have hval : FM (mkP t 0 + (2 * Real.pi) • e1) = FM (mkP t 0) := by
      rw [hFM_hol _ hz, hQ_id, add_zero]
    have hmem2 : mkP t 0 + (2 * Real.pi) • e1 ∈ openRect (-M - 1) (M + 1) (-1) (2 * Real.pi + 1) := by
      rw [← hmk]
      exact mkP_mem_openRect (by linarith [ht.1]) (by linarith [ht.2])
        (by linarith [Real.pi_pos]) (by linarith)
    have hmem1 : mkP t 0 ∈ openRect (-M - 1) (M + 1) (-1) (2 * Real.pi + 1) :=
      mkP_mem_openRect (by linarith [ht.1]) (by linarith [ht.2]) (by norm_num) (by linarith [Real.pi_pos])
    have hFMd2 : DifferentiableAt ℝ FM (mkP t 0 + (2 * Real.pi) • e1) :=
      (hFM.1.differentiableOn (by simp)).differentiableAt ((isOpen_openRect _ _ _ _).mem_nhds hmem2)
    have hFMd1 : DifferentiableAt ℝ FM (mkP t 0) :=
      (hFM.1.differentiableOn (by simp)).differentiableAt ((isOpen_openRect _ _ _ _).mem_nhds hmem1)
    have hlhs := hasFDerivAt_comp_shift hFMd2
    have hfeq : ∀ w ∈ openRect (-M - 1) (M + 1) (-1) 1,
        FM (w + (2 * Real.pi) • e1) = FM w := fun w hw => by
      rw [hFM_hol w hw, hQ_id, add_zero]
    have hfd_eq := hlhs.unique (hFMd1.hasFDerivAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem ((isOpen_openRect _ _ _ _).mem_nhds hz) hfeq))
    rw [hval, hfd_eq]
  have hgreen := green_rect (by linarith : 0 ≤ M) hFM.1 hper
  have hbd : ∀ s ∈ ({M, -M} : Set ℝ),
      |∫ θ in (0 : ℝ)..(2 * Real.pi), cross (FM (mkP s θ)) (fderiv ℝ FM (mkP s θ) e1)| ≤
        (2 * Real.pi * Real.exp (-2 * M)) ^ 2 := by
    intro s hs
    have hsM : s ∈ Set.Icc (-M) M := by
      rcases hs with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    have habs : |s| = M := by
      rcases hs with rfl | rfl
      · exact abs_of_nonneg (by linarith)
      · rw [abs_neg]; exact abs_of_nonneg (by linarith)
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hΩ := isOpen_openRect (-M - 1) (M + 1) (-1) (2 * Real.pi + 1)
    have hmem : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        mkP s θ ∈ openRect (-M - 1) (M + 1) (-1) (2 * Real.pi + 1) := fun θ hθ =>
      mkP_mem_openRect (by linarith [hsM.1]) (by linarith [hsM.2])
        (by linarith [hθ.1]) (by linarith [hθ.2])
    have hfd_cont := fderiv_continuousOn hΩ hFM.1
    have hmk : Continuous (fun φ : ℝ => mkP s φ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h1c := (ContinuousLinearMap.apply ℝ Plane e1).continuous.comp_continuousOn
      (hfd_cont.comp hmk.continuousOn hmem)
    have hc2 : ContinuousOn (fun θ => cross (FM (mkP s 0)) (fderiv ℝ FM (mkP s θ) e1))
        (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      continuousOn_cross continuousOn_const h1c
    have hshift0 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        cross (FM (mkP s 0)) (fderiv ℝ FM (mkP s θ) e1) = 0 := by
      have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun φ => cross (FM (mkP s 0)) (FM (mkP s φ)))
            (cross (FM (mkP s 0)) (fderiv ℝ FM (mkP s θ) e1)) θ := by
        intro θ hθ
        rw [Set.uIcc_of_le h2pi] at hθ
        have hGd := (hFM.1.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds (hmem θ hθ))
        have hGθ := hGd.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_mkP_θ s θ)
        have hcr := hasDerivAt_cross (hasDerivAt_const θ (FM (mkP s 0))) hGθ
        refine hcr.congr_deriv ?_
        simp [cross]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc2.intervalIntegrable_of_Icc h2pi)]
      have hmk2 : mkP s (2 * Real.pi) = mkP s 0 + (2 * Real.pi) • e1 := by
        apply plane_ext <;> simp
      have hz0 : mkP s 0 ∈ openRect (-M - 1) (M + 1) (-1) 1 :=
        mkP_mem_openRect (by linarith [hsM.1]) (by linarith [hsM.2]) (by norm_num) (by norm_num)
      rw [hmk2, hFM_hol _ hz0, hQ_id, add_zero, sub_self]
    have hsub_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), cross (FM (mkP s θ)) (fderiv ℝ FM (mkP s θ) e1) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          cross (FM (mkP s θ) - FM (mkP s 0)) (fderiv ℝ FM (mkP s θ) e1) := by
      have hGc := hFM.1.continuousOn.comp hmk.continuousOn hmem
      have hc1 : ContinuousOn (fun θ => cross (FM (mkP s θ)) (fderiv ℝ FM (mkP s θ) e1))
          (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
        continuousOn_cross hGc h1c
      have hlin : ∀ θ, cross (FM (mkP s θ) - FM (mkP s 0)) (fderiv ℝ FM (mkP s θ) e1) =
          cross (FM (mkP s θ)) (fderiv ℝ FM (mkP s θ) e1) -
          cross (FM (mkP s 0)) (fderiv ℝ FM (mkP s θ) e1) := by
        intro θ; unfold cross; simp; ring
      simp_rw [hlin]
      rw [intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc h2pi)
          (hc2.intervalIntegrable_of_Icc h2pi), hshift0, sub_zero]
    rw [hsub_int]
    have hpt : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
        ‖cross (FM (mkP s θ) - FM (mkP s 0)) (fderiv ℝ FM (mkP s θ) e1)‖ ≤
          (2 * Real.pi * Real.exp (-2 * M)) * Real.exp (-2 * M) := by
      intro θ hθ
      rw [Set.uIoc_of_le h2pi] at hθ
      have hθ' : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨le_of_lt hθ.1, hθ.2⟩
      rw [Real.norm_eq_abs]
      have h1 := abs_cross_le (FM (mkP s θ) - FM (mkP s 0)) (fderiv ℝ FM (mkP s θ) e1)
      have h2 := localDev_disp_bound hXunit hFM hsM hθ'
      have h3 := localDev_norm_e1 hXunit hFM (hmem θ hθ')
      simp only [mkP_zero] at h3
      rw [habs] at h2 h3
      exact le_trans h1 (mul_le_mul h2 h3 (norm_nonneg _) (by positivity))
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg h2pi] at hle
    calc |∫ θ in (0 : ℝ)..(2 * Real.pi),
            cross (FM (mkP s θ) - FM (mkP s 0)) (fderiv ℝ FM (mkP s θ) e1)|
        ≤ (2 * Real.pi * Real.exp (-2 * M)) * Real.exp (-2 * M) * (2 * Real.pi) := hle
      _ = (2 * Real.pi * Real.exp (-2 * M)) ^ 2 := by ring
  have hA_le : A0 ≤ ∫ t in (-M)..M, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      cross (fderiv ℝ FM (mkP t θ) e0) (fderiv ℝ FM (mkP t θ) e1) :=
    area_lower_bound hM2 hFM hFM_eq hFM_pos
  have h1 := hbd M (Set.mem_insert _ _)
  have h2 := hbd (-M) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hbound : 2 * A0 ≤ 2 * (2 * Real.pi * Real.exp (-2 * M)) ^ 2 := by
    have := le_abs_self (∫ θ in (0 : ℝ)..(2 * Real.pi), cross (FM (mkP M θ)) (fderiv ℝ FM (mkP M θ) e1))
    have := neg_le_abs (∫ θ in (0 : ℝ)..(2 * Real.pi), cross (FM (mkP (-M) θ)) (fderiv ℝ FM (mkP (-M) θ) e1))
    linarith
  have hexp_le : (2 * Real.pi) ^ 2 / A0 < Real.exp (4 * M) := by
    have hM_gt : (2 * Real.pi) ^ 2 / A0 < M := by
      have : (M0 : ℝ) ≤ M := le_max_right _ _
      linarith
    have hadd := Real.add_one_lt_exp (by linarith : (4 * M : ℝ) ≠ 0)
    linarith
  have hsq_lt : (2 * Real.pi * Real.exp (-2 * M)) ^ 2 < A0 := by
    have hrew : (2 * Real.pi * Real.exp (-2 * M)) ^ 2 = (2 * Real.pi) ^ 2 / Real.exp (4 * M) := by
      rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-2 * M) = -(4 * M) by push_cast; ring,
          Real.exp_neg, div_eq_mul_inv]
    rw [hrew, div_lt_iff₀ (Real.exp_pos _)]
    have := (div_lt_iff₀ hA0_pos).mp hexp_le
    linarith
  linarith

private lemma case_translation {g : MetricField}
    (hg : IsRiemannianMetricOn U0 g) (hflat : IsFlatOn U0 g)
    (hXunit : ∀ p ∈ U0, g p (X0 p) (X0 p) = 1)
    {F2 : Plane → Plane}
    (hF2 : IsLocalDevOn g (openRect (-3) 3 (-1) (2 * Real.pi + 1)) F2)
    (hF2_pos : ∀ z ∈ openRect (-3) 3 (-1) (2 * Real.pi + 1),
      0 < cross (fderiv ℝ F2 z e0) (fderiv ℝ F2 z e1))
    {q0 q1 b0 : Plane}
    (hQ_id : ∀ x : Plane, orthMap q0 q1 x = x)
    (hb0 : b0 ≠ 0)
    (hhol2 : ∀ z ∈ openRect (-3) 3 (-1) 1,
      F2 (z + (2 * Real.pi) • e1) = orthMap q0 q1 (F2 z) + b0) : False := by
  have hb_pos : 0 < ‖b0‖ := norm_pos_iff.mpr hb0
  obtain ⟨M0, hM0⟩ := exists_nat_gt (2 * Real.pi / ‖b0‖ + 2)
  set M : ℝ := max 2 M0
  have hM2 : 2 ≤ M := le_max_left _ _
  rcases exists_aligned_FM hg hflat hF2 hF2_pos hhol2 hM2 with ⟨FM, hFM, _, _, hFM_hol⟩
  have hz0 : mkP M 0 ∈ openRect (-M - 1) (M + 1) (-1) 1 :=
    mkP_mem_openRect (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hmk : mkP M (2 * Real.pi) = mkP M 0 + (2 * Real.pi) • e1 := by
    apply plane_ext <;> simp
  have hdiff : FM (mkP M (2 * Real.pi)) - FM (mkP M 0) = b0 := by
    rw [hmk, hFM_hol _ hz0, hQ_id, add_sub_cancel_left]
  have hle := localDev_disp_bound hXunit hFM
    (⟨by linarith, le_rfl⟩ : M ∈ Set.Icc (-M) M)
    (⟨by positivity, le_rfl⟩ : 2 * Real.pi ∈ Set.Icc (0 : ℝ) (2 * Real.pi))
  rw [hdiff, abs_of_nonneg (by linarith : 0 ≤ M)] at hle
  have hexp_gt : 2 * Real.pi / ‖b0‖ < Real.exp (2 * M) := by
    have hM_gt : 2 * Real.pi / ‖b0‖ < M := by
      have : (M0 : ℝ) ≤ M := le_max_right _ _
      linarith
    have hadd := Real.add_one_lt_exp (by linarith : (2 * M : ℝ) ≠ 0)
    linarith
  have hlt : 2 * Real.pi * Real.exp (-2 * M) < ‖b0‖ := by
    have hrew : 2 * Real.pi * Real.exp (-2 * M) = 2 * Real.pi / Real.exp (2 * M) := by
      rw [show -2 * M = -(2 * M) by ring, Real.exp_neg, div_eq_mul_inv]
    rw [hrew, div_lt_iff₀ (Real.exp_pos _)]
    have := (div_lt_iff₀ hb_pos).mp hexp_gt
    linarith
  linarith

private lemma case_rotation {g : MetricField}
    (hg : IsRiemannianMetricOn U0 g) (hflat : IsFlatOn U0 g)
    (hXunit : ∀ p ∈ U0, g p (X0 p) (X0 p) = 1)
    {F2 : Plane → Plane}
    (hF2 : IsLocalDevOn g (openRect (-3) 3 (-1) (2 * Real.pi + 1)) F2)
    (hF2_pos : ∀ z ∈ openRect (-3) 3 (-1) (2 * Real.pi + 1),
      0 < cross (fderiv ℝ F2 z e0) (fderiv ℝ F2 z e1))
    {q0 q1 b0 : Plane}
    (hcs : q0 0 ^ 2 + q0 1 ^ 2 = 1)
    (hq1_0 : q1 0 = -q0 1) (hq1_1 : q1 1 = q0 0)
    (hdetQ : cross q0 q1 = 1)
    (hrc : q0 0 ≠ 1)
    (hhol2 : ∀ z ∈ openRect (-3) 3 (-1) 1,
      F2 (z + (2 * Real.pi) • e1) = orthMap q0 q1 (F2 z) + b0) : False := by
  let A0 : ℝ := ∫ t in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
    cross (fderiv ℝ F2 (mkP t θ) e0) (fderiv ℝ F2 (mkP t θ) e1)
  have hA0_pos : 0 < A0 := base_area_pos hF2 hF2_pos
  set rc : ℝ := q0 0
  set rs : ℝ := q0 1
  have h1mc : 0 < 1 - rc := by
    have hle : rc ≤ 1 := by nlinarith [hcs, sq_nonneg rs]
    exact sub_pos.mpr (lt_of_le_of_ne hle hrc)
  set denom : ℝ := 2 * (1 - rc)
  have hdenom : 0 < denom := by linarith
  let z0 : Plane := mkP (((1 - rc) * b0 0 - rs * b0 1) / denom)
                        ((rs * b0 0 + (1 - rc) * b0 1) / denom)
  have hz0_fix : orthMap q0 q1 z0 + b0 = z0 := by
    apply plane_ext
    · simp only [orthMap, z0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        mkP_zero, mkP_one, hq1_0]
      change (((1 - rc) * b0 0 - rs * b0 1) / denom) * rc +
        ((rs * b0 0 + (1 - rc) * b0 1) / denom) * (-rs) + b0 0 =
        ((1 - rc) * b0 0 - rs * b0 1) / denom
      have hd : denom ≠ 0 := ne_of_gt hdenom
      field_simp [hd]
      unfold denom
      linear_combination -(b0 0) * hcs
    · simp only [orthMap, z0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        mkP_zero, mkP_one, hq1_1]
      change (((1 - rc) * b0 0 - rs * b0 1) / denom) * rs +
        ((rs * b0 0 + (1 - rc) * b0 1) / denom) * rc + b0 1 =
        (rs * b0 0 + (1 - rc) * b0 1) / denom
      have hd : denom ≠ 0 := ne_of_gt hdenom
      field_simp [hd]
      unfold denom
      linear_combination -(b0 1) * hcs
  have hrot_norm : ∀ w : Plane, ‖orthMap q0 q1 w - w‖ ^ 2 = denom * ‖w‖ ^ 2 := by
    intro w
    rw [norm_sq_plane, norm_sq_plane]
    simp only [PiLp.sub_apply, orthMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      hq1_0, hq1_1]
    change (w 0 * rc + w 1 * (-rs) - w 0) ^ 2 + (w 0 * rs + w 1 * rc - w 1) ^ 2 =
      denom * (w 0 ^ 2 + w 1 ^ 2)
    unfold denom
    linear_combination (w 0 ^ 2 + w 1 ^ 2) * hcs
  set κ : ℝ := (Real.sqrt denom)⁻¹ + 1
  have hκ_pos : 0 < κ := by positivity
  obtain ⟨M0, hM0⟩ := exists_nat_gt (κ * (2 * Real.pi) ^ 2 / A0 + 2)
  set M : ℝ := max 2 M0
  have hM2 : 2 ≤ M := le_max_left _ _
  rcases exists_aligned_FM hg hflat hF2 hF2_pos hhol2 hM2 with
    ⟨FM, hFM, hFM_eq, hFM_pos, hFM_hol⟩
  let G : Plane → Plane := fun z => FM z - z0
  have hG_cd : ContDiffOn ℝ ∞ G (openRect (-M - 1) (M + 1) (-1) (2 * Real.pi + 1)) :=
    hFM.1.sub contDiffOn_const
  have hG_fd : ∀ z ∈ openRect (-M - 1) (M + 1) (-1) (2 * Real.pi + 1),
      fderiv ℝ G z = fderiv ℝ FM z := by
    intro z hz
    have hd := (hFM.1.differentiableOn (by simp)).differentiableAt
      ((isOpen_openRect _ _ _ _).mem_nhds hz)
    exact (hd.hasFDerivAt.sub_const z0).fderiv
  have hG_hol : ∀ z ∈ openRect (-M - 1) (M + 1) (-1) 1,
      G (z + (2 * Real.pi) • e1) = orthMap q0 q1 (G z) := by
    intro z hz
    have hlin : orthMap q0 q1 (FM z - z0) = orthMap q0 q1 (FM z) - orthMap q0 q1 z0 := by
      unfold orthMap; apply plane_ext <;> simp <;> ring
    have hfix' : b0 - z0 = - orthMap q0 q1 z0 := by
      have := congrArg (fun x => x - orthMap q0 q1 z0 - z0) hz0_fix
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    simp only [G, hFM_hol z hz, hlin]
    rw [add_sub_assoc, hfix', sub_eq_add_neg]
  have hper : ∀ t ∈ Set.Icc (-M) M,
      cross (G (mkP t (2 * Real.pi))) (fderiv ℝ G (mkP t (2 * Real.pi)) e0) =
      cross (G (mkP t 0)) (fderiv ℝ G (mkP t 0) e0) := by
    intro t ht
    have hz : mkP t 0 ∈ openRect (-M - 1) (M + 1) (-1) 1 :=
      mkP_mem_openRect (by linarith [ht.1]) (by linarith [ht.2]) (by norm_num) (by norm_num)
    have hmk : mkP t (2 * Real.pi) = mkP t 0 + (2 * Real.pi) • e1 := by
      apply plane_ext <;> simp
    rw [hmk]
    let L : Plane →L[ℝ] Plane := coord0.smulRight q0 + coord1.smulRight q1
    have hmem2 : mkP t 0 + (2 * Real.pi) • e1 ∈ openRect (-M - 1) (M + 1) (-1) (2 * Real.pi + 1) := by
      rw [← hmk]
      exact mkP_mem_openRect (by linarith [ht.1]) (by linarith [ht.2])
        (by linarith [Real.pi_pos]) (by linarith)
    have hmem1 : mkP t 0 ∈ openRect (-M - 1) (M + 1) (-1) (2 * Real.pi + 1) :=
      mkP_mem_openRect (by linarith [ht.1]) (by linarith [ht.2]) (by norm_num) (by linarith [Real.pi_pos])
    have hGd2 : DifferentiableAt ℝ G (mkP t 0 + (2 * Real.pi) • e1) :=
      (hG_cd.differentiableOn (by simp)).differentiableAt ((isOpen_openRect _ _ _ _).mem_nhds hmem2)
    have hGd1 : DifferentiableAt ℝ G (mkP t 0) :=
      (hG_cd.differentiableOn (by simp)).differentiableAt ((isOpen_openRect _ _ _ _).mem_nhds hmem1)
    have hlhs := hasFDerivAt_comp_shift hGd2
    have hrhs : HasFDerivAt (fun w => L (G w)) (L.comp (fderiv ℝ G (mkP t 0))) (mkP t 0) :=
      L.hasFDerivAt.comp (mkP t 0) hGd1.hasFDerivAt
    have hfd_eq := hlhs.unique (hrhs.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem ((isOpen_openRect _ _ _ _).mem_nhds hz) hG_hol))
    rw [hG_hol _ hz, hfd_eq]
    change cross (L (G (mkP t 0))) (L (fderiv ℝ G (mkP t 0) e0)) =
      cross (G (mkP t 0)) (fderiv ℝ G (mkP t 0) e0)
    have hcross_L : ∀ x y : Plane, cross (L x) (L y) = cross q0 q1 * cross x y := by
      intro x y
      unfold cross
      simp only [L, add_apply, ContinuousLinearMap.smulRight_apply, coord0_apply, coord1_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hcross_L, hdetQ, one_mul]
  have hgreen := green_rect (by linarith : 0 ≤ M) hG_cd hper
  have hbd : ∀ s ∈ ({M, -M} : Set ℝ),
      |∫ θ in (0 : ℝ)..(2 * Real.pi), cross (G (mkP s θ)) (fderiv ℝ G (mkP s θ) e1)| ≤
        κ * (2 * Real.pi * Real.exp (-2 * M)) ^ 2 := by
    intro s hs
    have hsM : s ∈ Set.Icc (-M) M := by
      rcases hs with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    have habs : |s| = M := by
      rcases hs with rfl | rfl
      · exact abs_of_nonneg (by linarith)
      · rw [abs_neg]; exact abs_of_nonneg (by linarith)
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hmem : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        mkP s θ ∈ openRect (-M - 1) (M + 1) (-1) (2 * Real.pi + 1) := fun θ hθ =>
      mkP_mem_openRect (by linarith [hsM.1]) (by linarith [hsM.2])
        (by linarith [hθ.1]) (by linarith [hθ.2])
    have hG0_norm : ‖G (mkP s 0)‖ ≤ (Real.sqrt denom)⁻¹ * (2 * Real.pi * Real.exp (-2 * M)) := by
      have hz0 : mkP s 0 ∈ openRect (-M - 1) (M + 1) (-1) 1 :=
        mkP_mem_openRect (by linarith [hsM.1]) (by linarith [hsM.2]) (by norm_num) (by norm_num)
      have hmk : mkP s (2 * Real.pi) = mkP s 0 + (2 * Real.pi) • e1 := by
        apply plane_ext <;> simp
      have hdiff : G (mkP s (2 * Real.pi)) - G (mkP s 0) =
          orthMap q0 q1 (G (mkP s 0)) - G (mkP s 0) := by
        rw [hmk, hG_hol _ hz0]
      have hGdiff : G (mkP s (2 * Real.pi)) - G (mkP s 0) =
          FM (mkP s (2 * Real.pi)) - FM (mkP s 0) := by
        simp only [G]; abel
      have hdisp := localDev_disp_bound hXunit hFM hsM
        (⟨h2pi, le_rfl⟩ : 2 * Real.pi ∈ Set.Icc (0 : ℝ) (2 * Real.pi))
      rw [habs, ← hGdiff, hdiff] at hdisp
      have hsq := hrot_norm (G (mkP s 0))
      have hsqrt_pos : 0 < Real.sqrt denom := Real.sqrt_pos.mpr hdenom
      have hmul_eq : Real.sqrt denom * ‖G (mkP s 0)‖ = ‖orthMap q0 q1 (G (mkP s 0)) - G (mkP s 0)‖ := by
        have h1 : (Real.sqrt denom * ‖G (mkP s 0)‖) ^ 2 =
            ‖orthMap q0 q1 (G (mkP s 0)) - G (mkP s 0)‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (le_of_lt hdenom), hsq]
        have hnn : 0 ≤ Real.sqrt denom * ‖G (mkP s 0)‖ :=
          mul_nonneg (le_of_lt hsqrt_pos) (norm_nonneg _)
        nlinarith [norm_nonneg (orthMap q0 q1 (G (mkP s 0)) - G (mkP s 0))]
      rw [← hmul_eq] at hdisp
      calc ‖G (mkP s 0)‖ = (Real.sqrt denom)⁻¹ * (Real.sqrt denom * ‖G (mkP s 0)‖) := by
            field_simp [ne_of_gt hsqrt_pos]
        _ ≤ (Real.sqrt denom)⁻¹ * (2 * Real.pi * Real.exp (-2 * M)) :=
            mul_le_mul_of_nonneg_left hdisp (inv_nonneg.mpr (le_of_lt hsqrt_pos))
    have hpt : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
        ‖cross (G (mkP s θ)) (fderiv ℝ G (mkP s θ) e1)‖ ≤
          (κ * (2 * Real.pi * Real.exp (-2 * M))) * Real.exp (-2 * M) := by
      intro θ hθ
      rw [Set.uIoc_of_le h2pi] at hθ
      have hθ' : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨le_of_lt hθ.1, hθ.2⟩
      rw [Real.norm_eq_abs, hG_fd _ (hmem θ hθ')]
      have h1 := abs_cross_le (G (mkP s θ)) (fderiv ℝ FM (mkP s θ) e1)
      have htri : ‖G (mkP s θ)‖ ≤ ‖G (mkP s 0)‖ + ‖FM (mkP s θ) - FM (mkP s 0)‖ := by
        have : G (mkP s θ) = G (mkP s 0) + (FM (mkP s θ) - FM (mkP s 0)) := by
          simp only [G]; abel
        rw [this]; exact norm_add_le _ _
      have hdisp := localDev_disp_bound hXunit hFM hsM hθ'
      rw [habs] at hdisp
      have hGnorm : ‖G (mkP s θ)‖ ≤ κ * (2 * Real.pi * Real.exp (-2 * M)) := by
        have : κ * (2 * Real.pi * Real.exp (-2 * M)) =
            (Real.sqrt denom)⁻¹ * (2 * Real.pi * Real.exp (-2 * M)) +
            (2 * Real.pi * Real.exp (-2 * M)) := by unfold κ; ring
        linarith
      have h3 := localDev_norm_e1 hXunit hFM (hmem θ hθ')
      simp only [mkP_zero] at h3
      rw [habs] at h3
      exact le_trans h1 (mul_le_mul hGnorm h3 (norm_nonneg _) (by positivity))
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg h2pi] at hle
    calc |∫ θ in (0 : ℝ)..(2 * Real.pi), cross (G (mkP s θ)) (fderiv ℝ G (mkP s θ) e1)|
        ≤ (κ * (2 * Real.pi * Real.exp (-2 * M))) * Real.exp (-2 * M) * (2 * Real.pi) := hle
      _ = κ * (2 * Real.pi * Real.exp (-2 * M)) ^ 2 := by ring
  have hG_eq_FM : ∫ t in (-M)..M, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      cross (fderiv ℝ G (mkP t θ) e0) (fderiv ℝ G (mkP t θ) e1) =
      ∫ t in (-M)..M, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        cross (fderiv ℝ FM (mkP t θ) e0) (fderiv ℝ FM (mkP t θ) e1) := by
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hmle : -M ≤ M := by linarith
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hmle] at ht
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [Set.uIcc_of_le h2pi] at hθ
    dsimp only
    rw [hG_fd _ (mkP_mem_openRect (by linarith [ht.1]) (by linarith [ht.2])
      (by linarith [hθ.1]) (by linarith [hθ.2]))]
  have hA_le : A0 ≤ ∫ t in (-M)..M, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      cross (fderiv ℝ G (mkP t θ) e0) (fderiv ℝ G (mkP t θ) e1) := by
    rw [hG_eq_FM]; exact area_lower_bound hM2 hFM hFM_eq hFM_pos
  have h1 := hbd M (Set.mem_insert _ _)
  have h2 := hbd (-M) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hbound : 2 * A0 ≤ 2 * (κ * (2 * Real.pi * Real.exp (-2 * M)) ^ 2) := by
    have := le_abs_self (∫ θ in (0 : ℝ)..(2 * Real.pi), cross (G (mkP M θ)) (fderiv ℝ G (mkP M θ) e1))
    have := neg_le_abs (∫ θ in (0 : ℝ)..(2 * Real.pi), cross (G (mkP (-M) θ)) (fderiv ℝ G (mkP (-M) θ) e1))
    linarith
  have hexp_le : κ * (2 * Real.pi) ^ 2 / A0 < Real.exp (4 * M) := by
    have hM_gt : κ * (2 * Real.pi) ^ 2 / A0 < M := by
      have : (M0 : ℝ) ≤ M := le_max_right _ _
      linarith
    have hadd := Real.add_one_lt_exp (by linarith : (4 * M : ℝ) ≠ 0)
    linarith
  have hsq_lt : κ * (2 * Real.pi * Real.exp (-2 * M)) ^ 2 < A0 := by
    have hrew : κ * (2 * Real.pi * Real.exp (-2 * M)) ^ 2 =
        κ * (2 * Real.pi) ^ 2 / Real.exp (4 * M) := by
      rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-2 * M) = -(4 * M) by push_cast; ring,
          Real.exp_neg, mul_div_assoc, div_eq_mul_inv]
    rw [hrew, div_lt_iff₀ (Real.exp_pos _)]
    have := (div_lt_iff₀ hA0_pos).mp hexp_le
    linarith
  linarith

-- Main disproof
theorem disproof_main : ¬ (type_of% @OMA.S_mo_278166.main) := by
  intro hmain
  rcases hmain U0 isOpen_U0 X0 ⟨X0_contDiffOn, fun _ hp => X0_ne_zero hp⟩ with
    ⟨_Y, _, _, g, hg, hflat, hframe⟩
  have hXunit : ∀ p ∈ U0, g p (X0 p) (X0 p) = 1 := fun p hp => (hframe p hp).1
  rcases exists_pos_localDev_base hg hflat with ⟨F2, hF2, hF2_pos⟩
  rcases localDev_unique_on_convex hg (isOpen_openRect _ _ _ _) (convex_openRect _ _ _ _)
      (nonempty_openRect (by norm_num) (by norm_num))
      (localDev_mono (show openRect (-3) 3 (-1) 1 ⊆ openRect (-3) 3 (-1) (2 * Real.pi + 1) from
        fun z hz => ⟨hz.1, hz.2.1, hz.2.2.1, by linarith [hz.2.2.2, Real.pi_pos]⟩) hF2)
      (localDev_shift_2pi hF2) with ⟨q0, q1, b0, hq00, hq11, hq01, hhol2⟩
  have hdetQ : cross q0 q1 = 1 := holonomy_det_one hF2 hF2_pos hq00 hq11 hq01 hhol2
  have hcs : q0 0 ^ 2 + q0 1 ^ 2 = 1 := by
    have := hq00; rw [inner_plane] at this; nlinarith
  have hq1_0 : q1 0 = -q0 1 := by
    have h01 := hq01; rw [inner_plane] at h01
    have hdet := hdetQ; unfold cross at hdet
    linear_combination q0 0 * h01 - q0 1 * hdet - q1 0 * hcs
  have hq1_1 : q1 1 = q0 0 := by
    have h01 := hq01; rw [inner_plane] at h01
    have hdet := hdetQ; unfold cross at hdet
    linear_combination q0 1 * h01 + q0 0 * hdet - q1 1 * hcs
  by_cases hrc : q0 0 = 1
  · have hrs : q0 1 = 0 := by nlinarith [hcs, hrc]
    have hQ_id : ∀ x : Plane, orthMap q0 q1 x = x := by
      intro x
      apply plane_ext <;> simp [orthMap, hq1_0, hq1_1, hrc, hrs]
    by_cases hb0 : b0 = 0
    · subst hb0
      exact case_periodic hg hflat hXunit hF2 hF2_pos hQ_id hhol2
    · exact case_translation hg hflat hXunit hF2 hF2_pos hQ_id hb0 hhol2
  · exact case_rotation hg hflat hXunit hF2 hF2_pos hcs hq1_0 hq1_1 hdetQ hrc hhol2

end MO278166Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278166.main) :=
  MO278166Disproof.disproof_main
