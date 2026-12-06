import OMAStatements.S_mo_108146
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Banach

namespace LocalVolumeExpansion

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The derivative at `(x, 0)` of the normal equation for nearest points on a fiber. -/
noncomputable def normalLinearization (D : E →L[ℝ] F) : (E × F) →L[ℝ] (F × E) :=
  (D.comp (ContinuousLinearMap.fst ℝ E F)).prod
    (ContinuousLinearMap.fst ℝ E F - D.adjoint.comp (ContinuousLinearMap.snd ℝ E F))

@[simp] theorem normalLinearization_apply (D : E →L[ℝ] F) (p : E × F) :
    normalLinearization D p = (D p.1, p.1 - D.adjoint p.2) := rfl

private theorem adjoint_injective_of_surjective (D : E →L[ℝ] F)
    (hD : Function.Surjective D) : Function.Injective D.adjoint := by
  intro u v huv
  obtain ⟨x, hx⟩ := hD (u - v)
  have hadjoint : D.adjoint (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have h : inner ℝ (u - v) (u - v) = 0 := by
    calc
      inner ℝ (u - v) (u - v) = inner ℝ (u - v) (D x) :=
        congrArg (inner ℝ (u - v)) hx.symm
      _ = inner ℝ (D.adjoint (u - v)) x := (D.adjoint_inner_left x (u - v)).symm
      _ = 0 := by rw [hadjoint, inner_zero_left]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h)

/-- A surjective differential makes the canonical normal system invertible. -/
noncomputable def normalLinearizationEquiv [FiniteDimensional ℝ F]
    (D : E →L[ℝ] F) (hD : Function.Surjective D) : (E × F) ≃L[ℝ] (F × E) := by
  let gram := D.comp D.adjoint
  have hgram : Function.Injective gram :=
    (D.self_comp_adjoint_injective_iff).mpr (adjoint_injective_of_surjective D hD)
  have hgramSurj : Function.Surjective gram :=
    (LinearMap.injective_iff_surjective (f := gram.toLinearMap)).mp hgram
  refine ContinuousLinearEquiv.ofBijective (normalLinearization D)
    (LinearMap.ker_eq_bot.mpr ?_) (LinearMap.range_eq_top.mpr ?_)
  · rintro ⟨u, lam⟩ ⟨v, mu⟩ h
    change (D u, u - D.adjoint lam) = (D v, v - D.adjoint mu) at h
    have hfirst : D u = D v := congrArg Prod.fst h
    have hsecond : u - D.adjoint lam = v - D.adjoint mu := congrArg Prod.snd h
    have hdiff : gram lam = gram mu := by
      have hd := congrArg D hsecond
      change D (u - D.adjoint lam) = D (v - D.adjoint mu) at hd
      rw [map_sub, map_sub, hfirst] at hd
      exact sub_right_inj.mp hd
    have hl : lam = mu := hgram hdiff
    rw [hl] at hsecond
    exact Prod.ext (sub_left_inj.mp hsecond) hl
  · rintro ⟨a, b⟩
    obtain ⟨lam, hlam⟩ := hgramSurj (a - D b)
    change D (D.adjoint lam) = a - D b at hlam
    refine ⟨(b + D.adjoint lam, lam), Prod.ext ?_ ?_⟩
    · change D (b + D.adjoint lam) = a
      rw [map_add, hlam, add_sub_cancel]
    · change b + D.adjoint lam - D.adjoint lam = b
      exact add_sub_cancel_right _ _

@[simp] theorem normalLinearizationEquiv_apply [FiniteDimensional ℝ F]
    (D : E →L[ℝ] F) (hD : Function.Surjective D) (p : E × F) :
    normalLinearizationEquiv D hD p = (D p.1, p.1 - D.adjoint p.2) := rfl

open Filter Topology
open scoped ContDiff

private noncomputable def realAdjoint : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) where
  toLinearMap := {
    toFun := fun T => T.adjoint
    map_add' := fun T S => map_add ContinuousLinearMap.adjoint T S
    map_smul' := by
      intro r T
      simp }
  cont := ContinuousLinearMap.adjoint.continuous

/-- The normal equation maps the original point and multiplier to its level and residual. -/
noncomputable def normalMap (f : E → F) (x : E) (p : E × F) : F × E :=
  (f p.1 - f x, (p.1 - x) - (fderiv ℝ f p.1).adjoint p.2)

private theorem contDiff_normalField {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : E × F => (fderiv ℝ f p.1).adjoint) :=
  realAdjoint.contDiff.comp ((hf.fderiv_right (by simp)).comp contDiff_fst)

private theorem contDiff_normalMap {f : E → F} (hf : ContDiff ℝ ∞ f) (x : E) :
    ContDiff ℝ ∞ (normalMap f x) := by
  exact ((hf.comp contDiff_fst).sub contDiff_const).prodMk
    ((contDiff_fst.sub contDiff_const).sub ((contDiff_normalField hf).clm_apply contDiff_snd))

private theorem hasFDerivAt_normalMap {f : E → F} (hf : ContDiff ℝ ∞ f) (x : E) :
    HasFDerivAt (normalMap f x) (normalLinearization (fderiv ℝ f x)) (x, 0) := by
  have hfield := ((contDiff_normalField (F := F) hf).differentiable (by simp) (x, 0)).hasFDerivAt
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ E F) (x, 0) :=
    (ContinuousLinearMap.fst ℝ E F).hasFDerivAt
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ E F) (x, 0) :=
    (ContinuousLinearMap.snd ℝ E F).hasFDerivAt
  have happly : HasFDerivAt (fun p : E × F => (fderiv ℝ f p.1).adjoint p.2)
      ((fderiv ℝ f x).adjoint.comp (ContinuousLinearMap.snd ℝ E F)) (x, 0) := by
    have hz : (fderiv ℝ (fun p : E × F => (fderiv ℝ f p.1).adjoint) (x, 0)).flip
        (0 : F) = 0 := by
      apply ContinuousLinearMap.ext
      intro p
      change (fderiv ℝ (fun q : E × F => (fderiv ℝ f q.1).adjoint) (x, 0)) p 0 = 0
      exact map_zero _
    simpa only [Prod.fst, Prod.snd, hz, add_zero] using hfield.clm_apply hsnd
  have hleft := ((hf.differentiable (by simp) x).hasFDerivAt.comp (x, (0 : F)) hfst).sub_const (f x)
  exact hleft.prodMk ((hfst.sub_const x).sub happly)

/-- Surjectivity gives a smooth local solution to the normal equation for the original fibers. -/
theorem exists_smooth_normal_solution [FiniteDimensional ℝ F] {f : E → F}
    (hf : ContDiff ℝ ∞ f) (x : E) (hsurj : Function.Surjective (fderiv ℝ f x)) :
    ∃ z : F → E, ∃ multiplier : F → F,
      z (f x) = x ∧ multiplier (f x) = 0 ∧
      ContDiffAt ℝ ∞ z (f x) ∧ ContDiffAt ℝ ∞ multiplier (f x) ∧
      ∀ᶠ y in 𝓝 (f x), f (z y) = y ∧
        z y - x = (fderiv ℝ f (z y)).adjoint (multiplier y) := by
  let e := normalLinearizationEquiv (fderiv ℝ f x) hsurj
  have hd : HasFDerivAt (normalMap f x) (e : (E × F) →L[ℝ] (F × E)) (x, 0) :=
    hasFDerivAt_normalMap hf x
  have hc := (contDiff_normalMap hf x).contDiffAt (x := (x, (0 : F)))
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let g := hc.localInverse hd hn
  let p : F → F × E := fun y => (y - f x, 0)
  have hp : ContDiff ℝ ∞ p := (contDiff_id.sub contDiff_const).prodMk contDiff_const
  have hp0 : p (f x) = normalMap f x (x, 0) := by simp [p, normalMap]
  have h0 : g (p (f x)) = (x, 0) := hp0 ▸ hc.localInverse_apply_image hd hn
  have hg : ContDiffAt ℝ ∞ g (p (f x)) := by
    rw [hp0]
    exact hc.to_localInverse hd hn
  have hcomp : ContDiffAt ℝ ∞ (g ∘ p) (f x) := hg.comp (f x) hp.contDiffAt
  refine ⟨fun y => (g (p y)).1, fun y => (g (p y)).2,
    congrArg Prod.fst h0, congrArg Prod.snd h0, hcomp.fst, hcomp.snd, ?_⟩
  have ht : Tendsto p (𝓝 (f x)) (𝓝 (normalMap f x (x, 0))) :=
    hp0 ▸ hp.continuous.continuousAt
  have he := ht.eventually ((hc.hasStrictFDerivAt' hd hn).eventually_right_inverse)
  filter_upwards [he] with y hy
  change normalMap f x (g (p y)) = p y at hy
  have hy₁ := congrArg Prod.fst hy
  have hy₂ := congrArg Prod.snd hy
  exact ⟨sub_left_inj.mp hy₁, sub_eq_zero.mp hy₂⟩

omit [CompleteSpace E] [CompleteSpace F] in
private theorem local_quadratic_remainder {f : E → F} (hf : ContDiff ℝ ∞ f) (x : E) :
    ∃ δ > 0, ∃ C > 0, ∀ a ∈ Metric.ball x δ, ∀ b ∈ Metric.ball x δ,
      ‖f b - f a - (fderiv ℝ f a) (b - a)‖ ≤ C * ‖b - a‖ ^ 2 := by
  let G := fderiv ℝ f
  have hg : ContDiff ℝ ∞ G := hf.fderiv_right (by simp)
  have hG' : Continuous (fderiv ℝ G) := (hg.fderiv_right (m := ∞) (by simp)).continuous
  let C : ℝ := ‖fderiv ℝ G x‖ + 1
  have hmem : Metric.ball (fderiv ℝ G x) 1 ∈ 𝓝 (fderiv ℝ G x) :=
    Metric.ball_mem_nhds (fderiv ℝ G x) (ε := 1) zero_lt_one
  have hnear : ∀ᶠ w in 𝓝 x, ‖fderiv ℝ G w‖ < C := by
    filter_upwards [hG'.continuousAt.eventually hmem] with w hw
    have hd : ‖fderiv ℝ G w - fderiv ℝ G x‖ < 1 :=
      (dist_eq_norm (fderiv ℝ G w) (fderiv ℝ G x)) ▸ (Metric.mem_ball.mp hw)
    calc
      ‖fderiv ℝ G w‖ = ‖fderiv ℝ G w - fderiv ℝ G x + fderiv ℝ G x‖ := by
        rw [sub_add_cancel]
      _ ≤ ‖fderiv ℝ G w - fderiv ℝ G x‖ + ‖fderiv ℝ G x‖ :=
        norm_add_le (fderiv ℝ G w - fderiv ℝ G x) (fderiv ℝ G x)
      _ < C := by dsimp [C]; linarith
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  refine ⟨δ, hδ, C, by dsimp [C]; positivity, ?_⟩
  intro a ha b hb
  let s := Metric.ball x δ ∩ Metric.closedBall a (dist b a)
  have hsa : a ∈ s := ⟨ha, by simp⟩
  have hsb : b ∈ s := ⟨hb, by simp⟩
  have hc : Convex ℝ s := (convex_ball x δ).inter (convex_closedBall a (dist b a))
  let R : E → F := fun w => f w - G a w
  have hR' (w : E) : HasFDerivAt R (G w - G a) w :=
    ((hf.differentiable (by simp) w).hasFDerivAt).sub (G a).hasFDerivAt
  have hRbound (w : E) (hw : w ∈ s) : ‖fderiv ℝ R w‖ ≤ C * ‖b - a‖ := by
    rw [(hR' w).fderiv]
    have h₁ : ‖G w - G a‖ ≤ C * ‖w - a‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le (fun _ _ => hg.differentiable (by simp) _)
        (fun p hp => (hbound p hp).le) (convex_ball x δ) ha hw.1
    have h₂ : ‖w - a‖ ≤ ‖b - a‖ := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hw.2
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (by dsimp [C]; positivity))
  calc
    ‖f b - f a - (fderiv ℝ f a) (b - a)‖ = ‖R b - R a‖ := by
      dsimp [R, G]
      rw [map_sub]
      abel_nf
    _ ≤ (C * ‖b - a‖) * ‖b - a‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le (fun w _ => (hR' w).differentiableAt)
        hRbound hc hsa hsb
    _ = C * ‖b - a‖ ^ 2 := by ring

private theorem nearest_of_normal_solution {f : E → F} {x a b : E} {lam : F} {C : ℝ}
    (hstrength : 2 * ‖lam‖ * C ≤ 1) (hfiber : f b = f a)
    (hnormal : a - x = (fderiv ℝ f a).adjoint lam)
    (hR : ‖f b - f a - (fderiv ℝ f a) (b - a)‖ ≤ C * ‖b - a‖ ^ 2) :
    dist a x ≤ dist b x := by
  have hnormD : ‖(fderiv ℝ f a) (b - a)‖ ≤ C * ‖b - a‖ ^ 2 := by
    simpa only [hfiber, sub_self, zero_sub, norm_neg] using hR
  have hlower : -(‖lam‖ * (C * ‖b - a‖ ^ 2)) ≤ inner ℝ (a - x) (b - a) := by
    rw [hnormal, (fderiv ℝ f a).adjoint_inner_left]
    have habs := abs_real_inner_le_norm lam ((fderiv ℝ f a) (b - a))
    exact neg_le_of_abs_le (habs.trans (mul_le_mul_of_nonneg_left hnormD (norm_nonneg _)))
  have split : b - x = (a - x) + (b - a) := by abel
  rw [dist_eq_norm, dist_eq_norm]
  apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
  calc
    ‖a - x‖ ^ 2 ≤ ‖a - x‖ ^ 2 + 2 * inner ℝ (a - x) (b - a) + ‖b - a‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hstrength (sq_nonneg ‖b - a‖)]
    _ = ‖a - x + (b - a)‖ ^ 2 := (norm_add_sq_real _ _).symm
    _ = ‖b - x‖ ^ 2 := congrArg (fun v : E => ‖v‖ ^ 2) split.symm

/-- A smooth normal solution realizes the distance to the original fiber locally. -/
theorem ball_image_via_normal_solution {f : E → F} (hf : ContDiff ℝ ∞ f) {x : E}
    {z : F → E} {mult : F → F} (hz0 : z (f x) = x) (hm0 : mult (f x) = 0)
    (hzs : ContinuousAt z (f x)) (hms : ContinuousAt mult (f x))
    (hEq : ∀ᶠ y in 𝓝 (f x), f (z y) = y ∧
      z y - x = (fderiv ℝ f (z y)).adjoint (mult y)) :
    ∃ ε > 0, ∃ η > 0,
      (∀ y ∈ Metric.ball (f x) η, f (z y) = y ∧
        z y - x = (fderiv ℝ f (z y)).adjoint (mult y)) ∧
      ∀ r : ℝ, r < ε → f '' Metric.ball x r =
        {y ∈ Metric.ball (f x) η | z y ∈ Metric.ball x r} := by
  obtain ⟨δ, hδ, C, hC, hR⟩ := local_quadratic_remainder hf x
  have hzδ : ∀ᶠ y in 𝓝 (f x), z y ∈ Metric.ball x δ := by
    have hmem : Metric.ball x δ ∈ 𝓝 (z (f x)) := by rw [hz0]; exact Metric.ball_mem_nhds _ hδ
    exact hzs.eventually hmem
  have hmC : ∀ᶠ y in 𝓝 (f x), ‖mult y‖ < (2 * C)⁻¹ := by
    exact hms.norm.eventually_lt (show ContinuousAt (fun _ : F => (2 * C)⁻¹) (f x) from continuousAt_const)
      (by rw [hm0, norm_zero]; positivity)
  obtain ⟨η, hη, hnear⟩ := Metric.eventually_nhds_iff_ball.mp (hEq.and (hzδ.and hmC))
  have hF : ∀ᶠ a in 𝓝 x, f a ∈ Metric.ball (f x) η :=
    hf.continuous.continuousAt.eventually (Metric.ball_mem_nhds _ hη)
  obtain ⟨ε₀, hε₀, hF⟩ := Metric.eventually_nhds_iff_ball.mp hF
  refine ⟨min ε₀ δ, lt_min hε₀ hδ, η, hη, fun y hy => (hnear y hy).1, ?_⟩
  intro r hr
  ext y
  constructor
  · rintro ⟨b, hb, rfl⟩
    have hb₀ := Metric.ball_subset_ball (hr.le.trans (min_le_left _ _)) hb
    have hbδ := Metric.ball_subset_ball (hr.le.trans (min_le_right _ _)) hb
    have hy := hF b hb₀
    obtain ⟨⟨hfiber, hn⟩, hzδ, hmC⟩ := hnear (f b) hy
    have hstrength : 2 * ‖mult (f b)‖ * C ≤ 1 := by
      have hp : 0 < 2 * C := by positivity
      have hmul := mul_le_mul_of_nonneg_right hmC.le hp.le
      rw [inv_mul_cancel₀ hp.ne'] at hmul
      simpa only [mul_assoc, mul_left_comm] using hmul
    have hx := nearest_of_normal_solution hstrength hfiber.symm hn (hR _ hzδ _ hbδ)
    exact ⟨hy, hx.trans_lt hb⟩
  · rintro ⟨hy, hb⟩
    exact ⟨z y, hb, (hnear y hy).1.1⟩

open MeasureTheory Set

private theorem polarMeasure [FiniteDimensional ℝ F] [Nontrivial F]
    [MeasurableSpace F] [BorelSpace F] (vol : Measure F) [vol.IsAddHaarMeasure] (s : Set F) :
    vol s = (vol.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ F - 1)))
      {p | p.2.1 • p.1.1 ∈ s} := by
  let e := homeomorphUnitSphereProd F
  let polarSet : Set (Metric.sphere (0 : F) 1 × Ioi (0 : ℝ)) := {p | p.2.1 • p.1.1 ∈ s}
  have hpre : e ⁻¹' polarSet = Subtype.val ⁻¹' s := by
    ext t
    have he := congrArg (fun w : ({0}ᶜ : Set F) => w.1) (e.symm_apply_apply t)
    change (e t).2.1 • (e t).1.1 ∈ s ↔ t.1 ∈ s
    rw [← homeomorphUnitSphereProd_symm_apply_coe, he]
  have hmeasure := (vol.measurePreserving_homeomorphUnitSphereProd).map_eq
  change Measure.map e (vol.comap Subtype.val) =
    vol.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ F - 1)) at hmeasure
  calc
    vol s = vol (s ∩ ({0}ᶜ : Set F)) := (measure_inter_conull (by simp)).symm
    _ = (vol.comap Subtype.val) (Subtype.val ⁻¹' s : Set ({0}ᶜ : Set F)) := by
      rw [comap_subtype_coe_apply (measurableSet_singleton _).compl,
        image_preimage_eq_inter_range, Subtype.range_coe]
    _ = (vol.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ F - 1))) polarSet := by
      rw [← hpre, ← e.measurableEmbedding.map_apply, hmeasure]

/-- The small ball volume is obtained by polar quadrature of the original normal equation. -/
theorem volume_ball_image_via_normal_solution [FiniteDimensional ℝ F] [Nontrivial F]
    [MeasurableSpace F] [BorelSpace F] (vol : Measure F) [vol.IsAddHaarMeasure]
    {f : E → F} (hf : ContDiff ℝ ∞ f) {x : E} {z : F → E} {mult : F → F}
    (hz0 : z (f x) = x) (hm0 : mult (f x) = 0)
    (hzs : ContinuousAt z (f x)) (hms : ContinuousAt mult (f x))
    (hEq : ∀ᶠ y in 𝓝 (f x), f (z y) = y ∧
      z y - x = (fderiv ℝ f (z y)).adjoint (mult y)) :
    ∃ ε > 0, ∃ η > 0,
      (∀ y ∈ Metric.ball (f x) η, f (z y) = y ∧
        z y - x = (fderiv ℝ f (z y)).adjoint (mult y)) ∧
      ∀ r : ℝ, r < ε → vol (f '' Metric.ball x r) =
        (vol.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ F - 1)))
          {p | p.2.1 < η ∧ z (f x + p.2.1 • p.1.1) ∈ Metric.ball x r} := by
  obtain ⟨ε, he, η, hn, hfiber, hball⟩ := ball_image_via_normal_solution hf hz0 hm0 hzs hms hEq
  refine ⟨ε, he, η, hn, hfiber, ?_⟩
  intro r hr
  rw [hball r hr, ← measure_preimage_add vol (f x), polarMeasure]
  congr 1
  ext p
  have hp : 0 < (p.2 : ℝ) := p.2.2
  simp only [mem_ofPred_eq, mem_preimage, Metric.mem_ball, dist_eq_norm,
    add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hp,
    mem_sphere_zero_iff_norm.1 p.1.2, mul_one]

open scoped Pointwise

omit [CompleteSpace E] [CompleteSpace F] in
/-- At a rank-deficient point, every sufficiently small ball image has strictly smaller volume. -/
theorem eventually_shrinks_of_not_surjective [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (vol : Measure F) [vol.IsAddHaarMeasure]
    [vol.InnerRegularCompactLTTop] {f : E → F} {x : E} {D : E →L[ℝ] F}
    (hf : HasFDerivAt f D x) (hD : ¬ Function.Surjective D) :
    ∃ ε > 0, ∀ r : ℝ, 0 < r → r < ε → vol (f '' Metric.ball x r) < vol (Metric.ball 0 r) := by
  let K := (D.range : Set F) ∩ Metric.closedBall 0 ‖D‖
  have hK : IsCompact K := by
    exact (isCompact_closedBall (0 : F) ‖D‖).of_isClosed_subset
      (D.range.closed_of_finiteDimensional.inter Metric.isClosed_closedBall) inter_subset_right
  have hnull : vol K = 0 := by
    have hnull' : vol (D.range : Set F) = 0 :=
      Measure.addHaar_submodule vol D.range (fun h => hD (LinearMap.range_eq_top.mp h))
    exact measure_mono_null inter_subset_left hnull'
  have hpos : 0 < vol (Metric.ball (0 : F) 1) := Metric.measure_ball_pos _ _ zero_lt_one
  obtain ⟨U, hKU, hUopen, hU⟩ := hK.exists_isOpen_lt_of_lt _ (hnull ▸ hpos)
  obtain ⟨δ, hδ, ht⟩ := hK.exists_thickening_subset_open hUopen hKU
  have hnear := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hf) (half_pos hδ)
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  refine ⟨ε, hε, ?_⟩
  intro r hr hsmall
  have hcontains : f '' Metric.ball x r ⊆ (fun v : F => f x + v) '' (r • U) := by
    rintro _ ⟨a, ha, rfl⟩
    let v : F := r⁻¹ • (f a - f x)
    let w : F := D (r⁻¹ • (a - x))
    have ha' : ‖a - x‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using ha
    have hstep : ‖r⁻¹ • (a - x)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      calc
        r⁻¹ * ‖a - x‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left ha'.le (inv_nonneg.mpr hr.le)
        _ = 1 := inv_mul_cancel₀ hr.ne'
    have hw : w ∈ K := by
      refine ⟨⟨r⁻¹ • (a - x), rfl⟩, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (D.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_left hstep (norm_nonneg D))
    have hvw : dist v w < δ := by
      have hbound := hnear a (Metric.ball_subset_ball hsmall.le ha)
      rw [dist_eq_norm]
      change ‖r⁻¹ • (f a - f x) - D (r⁻¹ • (a - x))‖ < δ
      rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      calc
        r⁻¹ * ‖f a - f x - D (a - x)‖ ≤ r⁻¹ * (δ / 2 * ‖a - x‖) :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hr.le)
        _ = δ / 2 * (r⁻¹ * ‖a - x‖) := by ring
        _ ≤ δ / 2 * 1 := by
          apply mul_le_mul_of_nonneg_left _ (half_pos hδ).le
          simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)] using hstep
        _ < δ := by linarith
    have hv : v ∈ U := ht (Metric.mem_thickening_iff.mpr ⟨w, hw, hvw⟩)
    refine ⟨r • v, smul_mem_smul_set hv, ?_⟩
    dsimp [v]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have htrans (s : Set F) : vol ((fun v : F => f x + v) '' s) = vol s := by
    rw [image_add_left, measure_preimage_add]
  have hball : r • Metric.ball (0 : F) 1 = Metric.ball 0 r := by
    rw [smul_ball hr.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hr, mul_one]
  have hfactorPos : 0 < ENNReal.ofReal (r ^ Module.finrank ℝ F) := ENNReal.ofReal_pos.mpr (pow_pos hr _)
  calc
    vol (f '' Metric.ball x r) ≤ vol ((fun v : F => f x + v) '' (r • U)) := measure_mono hcontains
    _ = ENNReal.ofReal (r ^ Module.finrank ℝ F) * vol U := by
      rw [htrans, vol.addHaar_smul_of_nonneg hr.le]
    _ < ENNReal.ofReal (r ^ Module.finrank ℝ F) * vol (Metric.ball 0 1) :=
      ENNReal.mul_lt_mul_right hfactorPos.ne' ENNReal.ofReal_ne_top hU
    _ = vol (Metric.ball 0 r) := by rw [← vol.addHaar_smul_of_nonneg hr.le, hball]

end LocalVolumeExpansion

open scoped ContDiff in
open OMA.S_mo_108146 in
private theorem characterization {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)) (hf : ContDiff ℝ ∞ f)
    (x : EuclideanSpace ℝ (Fin n)) :
    ExpandsAt f x ↔ k = 0 ∨ NormalCriterionAt f x := by
  classical
  by_cases hzero : k = 0
  · subst k
    simp only [true_or, iff_true]
    refine ⟨1, zero_lt_one, ?_⟩
    intro r hr _
    have hsource : x ∈ Metric.ball x r := Metric.mem_ball_self hr
    apply MeasureTheory.measure_mono
    intro y _
    exact ⟨x, hsource, Subsingleton.elim _ _⟩
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hzero)
  simp only [hzero, false_or]
  constructor
  · rintro ⟨r₀, hr₀, hbig⟩
    have hsurj : Function.Surjective (fderiv ℝ f x) := by
      by_contra hn
      obtain ⟨ε, hε, hsmall⟩ := LocalVolumeExpansion.eventually_shrinks_of_not_surjective
        MeasureTheory.volume ((hf.differentiable (by simp) x).hasFDerivAt) hn
      let r := min (ε / 2) r₀
      have hr : 0 < r := lt_min (half_pos hε) hr₀
      have hrε : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
      exact (not_lt_of_ge (hbig r hr (min_le_right _ _))) (hsmall r hr hrε)
    refine ⟨hsurj, ?_⟩
    obtain ⟨z, mult, hz0, hm0, hzs, hms, hnormal⟩ :=
      LocalVolumeExpansion.exists_smooth_normal_solution hf x hsurj
    obtain ⟨ε, hε, η, hη, hfiber, hformula⟩ :=
      LocalVolumeExpansion.volume_ball_image_via_normal_solution MeasureTheory.volume hf
        hz0 hm0 hzs.continuousAt hms.continuousAt hnormal
    refine ⟨z, mult, η, hη, hz0, hm0, hzs, hms, hfiber,
      min (ε / 2) r₀, lt_min (half_pos hε) hr₀, ?_⟩
    intro r hr hbound
    have hrε : r < ε := (hbound.trans (min_le_left _ _)).trans_lt (half_lt_self hε)
    have he := hformula r hrε
    rw [finrank_euclideanSpace_fin] at he
    rw [normalQuadrature, ← he]
    exact hbig r hr (hbound.trans (min_le_right _ _))
  · rintro ⟨_, z, mult, η, _, _, _, _, _, hfiber, r₀, hr₀, hpolar⟩
    refine ⟨r₀, hr₀, ?_⟩
    intro r hr hr₀'
    let μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin k)) := MeasureTheory.volume
    let s := (fun v => f x + v) ⁻¹' (f '' Metric.ball x r)
    have hformula := LocalVolumeExpansion.polarMeasure μ s
    rw [finrank_euclideanSpace_fin] at hformula
    refine (hpolar r hr hr₀').trans ?_
    change normalQuadrature z x (f x) η r ≤ μ (f '' Metric.ball x r)
    rw [← MeasureTheory.measure_preimage_add μ (f x), hformula]
    apply MeasureTheory.measure_mono
    rintro p ⟨hp, hz⟩
    have hb : f x + p.2.1 • p.1.1 ∈ Metric.ball (f x) η := by
      have hp0 : 0 < (p.2 : ℝ) := p.2.2
      simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos hp0, mem_sphere_zero_iff_norm.1 p.1.2, mul_one] using hp
    exact ⟨z (f x + p.2.1 • p.1.1), hz, (hfiber _ hb).1⟩

theorem OMA.solution : type_of% @OMA.S_mo_108146.main := by
  intro n k f hf x
  exact characterization f hf x
