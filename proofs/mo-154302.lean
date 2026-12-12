import OMAStatements.S_mo_154302
import Mathlib

-- Problem: mo-154302
-- Upstream: https://mathoverflow.net/questions/154302
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped ContDiff
open Complex Metric
noncomputable section

noncomputable section

namespace OMA.Aux_mo_154302

open OMA.S_mo_154302

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def assemble (u w : Space E → ℝ) (z : Space E) : ℂ :=
  Complex.equivRealProdCLM.symm (u z, w z)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem assemble_re (u w : Space E → ℝ) (z : Space E) :
    (assemble u w z).re = u z := by
  exact congrArg Prod.fst (Complex.equivRealProdCLM.apply_symm_apply (u z, w z))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem assemble_im (u w : Space E → ℝ) (z : Space E) :
    (assemble u w z).im = w z := by
  exact congrArg Prod.snd (Complex.equivRealProdCLM.apply_symm_apply (u z, w z))

private theorem assemble_smooth {u w : Space E → ℝ} {z : Space E}
    (hu : ContDiffAt ℝ ∞ u z) (hw : ContDiffAt ℝ ∞ w z) :
    ContDiffAt ℝ ∞ (assemble u w) z :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.contDiff.contDiffAt.comp z
    (hu.prodMk hw)

private theorem assemble_deriv {u w : Space E → ℝ} {z : Space E}
    {a b : Space E →L[ℝ] ℝ} (hu : HasFDerivAt u a z) (hw : HasFDerivAt w b z) :
    HasFDerivAt (assemble u w)
      (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp (a.prod b)) z :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp z
    (hu.prodMk hw)

private theorem cr_chars {F : Space E → ℂ}
    {J : Space E → Space E →L[ℝ] Space E} {z : Space E} :
    CR J F z ↔ ∀ v,
      (fderiv ℝ F z v).re = (fderiv ℝ F z (J z v)).im ∧
      (fderiv ℝ F z v).im = -(fderiv ℝ F z (J z v)).re := by
  unfold CR
  apply forall_congr'
  intro v
  rw [Complex.ext_iff]
  simp [Complex.mul_re, Complex.mul_im, sub_eq_add_neg, add_eq_zero_iff_eq_neg]

private theorem assemble_cr {u w : Space E → ℝ} {z : Space E}
    {J : Space E → Space E →L[ℝ] Space E} {a : Space E →L[ℝ] ℝ}
    (hu : HasFDerivAt u a z) (hw : HasFDerivAt w (-(a.comp (J z))) z)
    (hj : ∀ v, J z (J z v) = -v) : CR J (assemble u w) z := by
  rw [cr_chars, (assemble_deriv hu hw).fderiv]
  intro v
  change (assemble (⇑a) (⇑(-(a.comp (J z)))) v).re =
      (assemble (⇑a) (⇑(-(a.comp (J z)))) (J z v)).im ∧
    (assemble (⇑a) (⇑(-(a.comp (J z)))) v).im =
      -(assemble (⇑a) (⇑(-(a.comp (J z)))) (J z v)).re
  simp [assemble_re, assemble_im, hj]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem assemble_zero {u w : Space E → ℝ} {z : Space E} :
    assemble u w z = 0 ↔ u z = 0 ∧ w z = 0 := by
  rw [Complex.ext_iff, assemble_re, assemble_im, Complex.zero_re, Complex.zero_im]

private theorem real_part_deriv {J : Space E → Space E →L[ℝ] Space E}
    {F : Space E → ℂ} {z : Space E} (hs : ContDiffAt ℝ ∞ F z) (hc : CR J F z) :
    HasFDerivAt (fun y => (F y).im) (form J (fun y => (F y).re) z) z := by
  have hF' := (hs.differentiableAt (by simp)).hasFDerivAt
  have h_re := Complex.reCLM.hasFDerivAt.comp z hF'
  have h_im := Complex.imCLM.hasFDerivAt.comp z hF'
  have hre : fderiv ℝ (fun y => (F y).re) z =
      Complex.reCLM.comp (fderiv ℝ F z) := h_re.fderiv
  have hm : form J (fun y => (F y).re) z =
      Complex.imCLM.comp (fderiv ℝ F z) := by
    rw [form, hre]
    apply ContinuousLinearMap.ext
    intro v
    exact ((cr_chars.mp hc v).2).symm
  rw [hm]
  exact h_im

private theorem radial_eq_im {J : Space E → Space E →L[ℝ] Space E}
    {F : Space E → ℂ} {r : ℝ} (hr : 0 < r)
    (hF : ∀ z ∈ ball (0 : Space E) r, ContDiffAt ℝ ∞ F z ∧
      (F z = 0 ↔ divisor z) ∧ CR J F z) :
    ∀ z ∈ ball (0 : Space E) r, radial J (fun y => (F y).re) z = (F z).im := by
  intro z hz
  have ht_ball : ∀ t ∈ Set.uIcc (0 : ℝ) 1, t • z ∈ ball (0 : Space E) r := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hz' : ‖z‖ < r := by simpa [mem_ball, dist_zero_right] using hz
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz'
  let u := fun y => (F y).re
  let w := fun y => (F y).im
  have hw (y) (hy : y ∈ ball (0 : Space E) r) :
      HasFDerivAt w (form J u y) y := by
    exact real_part_deriv (hF y hy).1 (hF y hy).2.2
  have hline (t) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => w (s • z)) (form J u (t • z) z) t := by
    simpa [Function.comp_def] using
      (hw (t • z) (ht_ball t ht)).comp_hasDerivAt t ((hasDerivAt_id t).smul_const z)
  have hc : ContinuousOn (fun t : ℝ => form J u (t • z) z) (Set.uIcc 0 1) := by
    intro t ht
    have hsmul : ContinuousAt (fun s : ℝ => s • z) t :=
      continuousAt_id.smul continuousAt_const
    have hcw : ContDiffAt ℝ ∞ w (t • z) :=
      Complex.imCLM.contDiff.contDiffAt.comp _ (hF (t • z) (ht_ball t ht)).1
    have hcont : ContinuousAt (fun y => fderiv ℝ w y z) (t • z) :=
      (hcw.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
    refine (hcont.comp (f := fun s : ℝ => s • z) hsmul).continuousWithinAt.congr ?_ ?_
    · intro s hs
      exact congrArg (fun L : Space E →L[ℝ] ℝ => L z) (hw _ (ht_ball s hs)).fderiv |>.symm
    · exact congrArg (fun L : Space E →L[ℝ] ℝ => L z) (hw _ (ht_ball t ht)).fderiv |>.symm
  have hzero : F (0 : Space E) = 0 :=
    (hF 0 (mem_ball_self hr)).2.1.mpr rfl
  change (∫ t : ℝ in 0..1, form J u (t • z) z) = w z
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hline hc.intervalIntegrable]
  simp [w, hzero]

private def xCoord : Space E →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ E (ℝ × ℝ))

private def normal : Space E →L[ℝ] Space E :=
  (ContinuousLinearMap.inr ℝ E (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ E (ℝ × ℝ))

private theorem normal_coeff_ne_zero (A : Space E →L[ℝ] Space E)
    (hA : ∀ v, A (A v) = -v) (hinv : ∀ v, divisor v → divisor (A v)) :
    xCoord (A (0, 0, 1)) ≠ 0 := by
  intro hy
  let ex : Space E := (0, 1, 0)
  let ey : Space E := (0, 0, 1)
  let L : Space E →L[ℝ] ℝ := xCoord.comp A
  change L ey = 0 at hy
  have hform (v : Space E) : L v = v.2.1 * L ex := by
    have hv : divisor (v - v.2.1 • ex - v.2.2 • ey) := by
      change ((v.2.1 - v.2.1 * 1 - v.2.2 * 0),
        (v.2.2 - v.2.1 * 0 - v.2.2 * 1)) = (0, 0)
      simp
    have hzero : L (v - v.2.1 • ex - v.2.2 • ey) = 0 :=
      congrArg Prod.fst (hinv _ hv)
    simpa [map_sub, map_smul, smul_eq_mul, hy, sub_eq_zero] using hzero
  have hsq := hform (A ex)
  change xCoord (A (A ex)) = (A ex).2.1 * xCoord (A ex) at hsq
  rw [hA] at hsq
  change (-1 : ℝ) = (A ex).2.1 * (A ex).2.1 at hsq
  nlinarith [sq_nonneg (A ex).2.1]

private theorem weak_equation (J : Space E → Space E →L[ℝ] Space E) {R : ℝ}
    (hR : 0 < R)
    (hJ : ∀ z ∈ ball (0 : Space E) R, ContDiffAt ℝ ∞ J z ∧
      (∀ v, J z (J z v) = -v) ∧ (divisor z → ∀ v, divisor v → divisor (J z v))) :
    ∃ r > (0 : ℝ), r ≤ R ∧ ∃ F : Space E → ℂ, ∀ z ∈ ball (0 : Space E) r,
      ContDiffAt ℝ ∞ F z ∧ (F z = 0 ↔ divisor z) ∧
      (divisor z → CR J F z ∧ fderiv ℝ F z (0, 1, 0) ≠ 0) := by
  let ey : Space E := (0, 0, 1)
  have hzero := hJ 0 (mem_ball_self hR)
  have hc : ContinuousAt (fun z => xCoord (J z ey)) 0 :=
    xCoord.continuous.continuousAt.comp (hzero.1.continuousAt.clm_apply continuousAt_const)
  have hne := hc.eventually_ne (normal_coeff_ne_zero (J 0) hzero.2.1 (hzero.2.2 rfl))
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp hne
  let w := fun z => -xCoord (J z (normal z))
  refine ⟨min ε R, lt_min hε hR, min_le_right _ _, assemble (⇑xCoord) w, ?_⟩
  intro z hz
  have hzR := ball_subset_ball (min_le_right ε R) hz
  have hzε := ball_subset_ball (min_le_left ε R) hz
  have hcoef : xCoord (J z ey) ≠ 0 := hεball hzε
  have hjz := hJ z hzR
  have hw : ContDiffAt ℝ ∞ w z :=
    (xCoord.contDiff.contDiffAt.comp z
      (hjz.1.clm_apply normal.contDiff.contDiffAt)).neg
  have hxSmooth : ContDiffAt ℝ ∞ (⇑(xCoord (E := E))) z :=
    (xCoord (E := E)).contDiff.contDiffAt
  refine ⟨assemble_smooth hxSmooth hw, ?_, ?_⟩
  · rw [assemble_zero]
    constructor
    · rintro ⟨hx, him⟩
      have hn : normal z = z.2.2 • ey := by
        change (0, z.2.1, z.2.2) = (z.2.2 • (0 : E), z.2.2 * 0, z.2.2 * 1)
        change z.2.1 = 0 at hx
        simp [hx]
      change -xCoord (J z (normal z)) = 0 at him
      rw [hn, map_smul, map_smul, smul_eq_mul, neg_eq_zero, mul_eq_zero] at him
      exact Prod.ext hx (him.resolve_right hcoef)
    · intro hd
      change z.2 = 0 at hd
      have hn : normal z = 0 := by
        change (0, z.2) = (0, 0)
        rw [hd]
      refine ⟨congrArg Prod.fst hd, ?_⟩
      change -xCoord (J z (normal z)) = 0
      simp [hn]
  · intro hd
    have hn : normal z = 0 := by
      change (0, z.2) = (0, 0)
      rw [show z.2 = 0 from hd]
    have hker (v : Space E) : divisor (v - normal v) := by
      change v.2 - v.2 = 0
      exact sub_self _
    have hcomp : (xCoord.comp (J z)).comp normal = xCoord.comp (J z) := by
      apply ContinuousLinearMap.ext
      intro v
      have h := congrArg Prod.fst (hjz.2.2 hd _ (hker v))
      change xCoord (J z (v - normal v)) = 0 at h
      rw [map_sub, map_sub, sub_eq_zero] at h
      exact h.symm
    have hder : HasFDerivAt w (-(xCoord.comp (J z))) z := by
      have happly := (hjz.1.differentiableAt (by simp)).hasFDerivAt.clm_apply
        normal.hasFDerivAt
      have hp := (xCoord.hasFDerivAt.comp z happly).neg
      have hm : (xCoord (E := E)).comp
          ((J z).comp normal + (fderiv ℝ J z).flip (normal z)) =
          xCoord.comp (J z) := by
        apply ContinuousLinearMap.ext
        intro v
        have hv := congrArg (fun L : Space E →L[ℝ] ℝ => L v) hcomp
        change xCoord (J z (normal v)) = xCoord (J z v) at hv
        simp [hn, hv]
      have hp' : HasFDerivAt w
          (-(xCoord.comp ((J z).comp normal + (fderiv ℝ J z).flip (normal z)))) z := hp
      rwa [hm] at hp'
    have hxDeriv : HasFDerivAt (⇑(xCoord (E := E))) xCoord z :=
      (xCoord (E := E)).hasFDerivAt
    refine ⟨assemble_cr hxDeriv hder hjz.2.1, ?_⟩
    rw [(assemble_deriv hxDeriv hder).fderiv]
    intro h
    have hre := congrArg Complex.re h
    change xCoord (0, 1, 0) = (0 : ℂ).re at hre
    norm_num [xCoord] at hre

end OMA.Aux_mo_154302

open OMA.S_mo_154302 OMA.Aux_mo_154302 in
theorem OMA.solution : type_of% @OMA.S_mo_154302.main := by
  intro E _ _ _ J R hR hJ
  refine ⟨?_, weak_equation J hR hJ⟩
  constructor
  · rintro ⟨r, hr, hrR, F, hF⟩
    refine ⟨r, hr, hrR, fun z => (F z).re, ?_⟩
    intro z hz
    have hEq : radial J (fun y => (F y).re) =ᶠ[nhds z] fun y => (F y).im :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hz) (radial_eq_im hr hF)
    have hs := (hF z hz).1
    have hRe := Complex.reCLM.contDiff.contDiffAt.comp z hs
    have hIm := Complex.imCLM.contDiff.contDiffAt.comp z hs
    refine ⟨hRe, hIm.congr_of_eventuallyEq hEq,
      (real_part_deriv hs (hF z hz).2.2).congr_of_eventuallyEq hEq, ?_⟩
    simpa [radial_eq_im hr hF z hz, Complex.ext_iff] using (hF z hz).2.1
  · rintro ⟨r, hr, hrR, u, hu⟩
    refine ⟨r, hr, hrR, assemble u (radial J u), ?_⟩
    intro z hz
    have ⟨hs, ht, hd, hzero⟩ := hu z hz
    refine ⟨assemble_smooth hs ht, assemble_zero.trans hzero, ?_⟩
    exact assemble_cr (hs.differentiableAt (by simp)).hasFDerivAt hd
      (hJ z (ball_subset_ball hrR hz)).2.1
