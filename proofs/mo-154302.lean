import OMAStatements.S_mo_154302

open OMA.S_mo_154302
open Complex Metric Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace OMA.P_mo_154302

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {J : Space E → Space E →L[ℝ] Space E}

theorem radial_eq {r : ℝ} {u w : Space E → ℝ}
    (hw : ∀ y ∈ ball (0 : Space E) r, ContDiffAt ℝ ∞ w y)
    (hd : ∀ y ∈ ball (0 : Space E) r, fderiv ℝ w y = form J u y)
    {z : Space E} (hz : z ∈ ball (0 : Space E) r) :
    radial J u z = w z - w 0 := by
  have hmap : MapsTo (fun t : ℝ => t • z) (uIcc 0 1) (ball 0 r) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    rw [mem_ball, dist_zero_right] at hz ⊢
    rw [norm_smul_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz
  have hc : ContDiffOn ℝ ∞ w (ball 0 r) := fun y hy => (hw y hy).contDiffWithinAt
  have hi := hc.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
  have hcont : ContinuousOn (fun t : ℝ => fderiv ℝ w (t • z) z) (uIcc 0 1) :=
    (hi.comp (continuous_id.smul continuous_const).continuousOn hmap).clm_apply continuousOn_const
  unfold radial
  calc
    _ = ∫ t : ℝ in 0..1, fderiv ℝ w (t • z) z := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact congrArg (fun L : Space E →L[ℝ] ℝ => L z) (hd _ (hmap ht)).symm
    _ = _ := by
      simpa only [zero_smul, one_smul] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => w (t • z))
          (fun t ht =>
            have hwt := ((hw (t • z) (hmap ht)).differentiableAt (by simp)).hasFDerivAt
            hwt.comp_hasDerivAt t (by simpa using (hasDerivAt_id t).smul_const z)) hcont.intervalIntegrable

theorem pair_data {u w : Space E → ℝ} {z : Space E} {A B : Space E →L[ℝ] ℝ}
    (hu : ContDiffAt ℝ ∞ u z) (hw : ContDiffAt ℝ ∞ w z)
    (hA : HasFDerivAt u A z) (hB : HasFDerivAt w B z) :
    ContDiffAt ℝ ∞ (fun y => (u y : ℂ) + I * (w y : ℂ)) z ∧
      (∀ v, (fderiv ℝ (fun y => (u y : ℂ) + I * (w y : ℂ)) z v).re = A v) ∧
      (∀ v, (fderiv ℝ (fun y => (u y : ℂ) + I * (w y : ℂ)) z v).im = B v) := by
  refine ⟨(ofRealCLM.contDiff.contDiffAt.comp z hu).add
    (contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp z hw)), ?_⟩
  have hd : HasFDerivAt (fun y => (u y : ℂ) + I * (w y : ℂ))
      (ofRealCLM.comp A + I • ofRealCLM.comp B) z := (ofRealCLM.hasFDerivAt.comp z hA).add
    ((ofRealCLM.hasFDerivAt.comp z hB).const_mul I)
  constructor <;> intro v <;>
    rw [hd.fderiv] <;> simp [I_mul_re, I_mul_im]

theorem cr_pair {F : Space E → ℂ} {z : Space E} {A : Space E →L[ℝ] ℝ}
    (hJ : ∀ v, J z (J z v) = -v)
    (hr : ∀ v, (fderiv ℝ F z v).re = A v)
    (hi : ∀ v, (fderiv ℝ F z v).im = -A (J z v)) : CR J F z := by
  intro v
  apply Complex.ext
  · simp only [add_re, I_mul_re, zero_re, hr, hi, hJ, map_neg, neg_neg, add_neg_cancel]
  · simp only [add_im, I_mul_im, zero_im, hr, hi, neg_add_cancel]

end OMA.P_mo_154302

open OMA.P_mo_154302

theorem OMA.solution : type_of% @OMA.S_mo_154302.main := by
  classical
  intro E _ _ _ J R hR h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨r, hr, hrR, F, hF⟩
    let u := fun z => (F z).re
    let w := fun z => (F z).im
    have h0 : F 0 = 0 := (hF 0 (mem_ball_self hr)).2.1.mpr rfl
    have hu : ∀ z ∈ ball 0 r, ContDiffAt ℝ ∞ u z :=
      fun z hz => reCLM.contDiff.contDiffAt.comp z (hF z hz).1
    have hw : ∀ z ∈ ball 0 r, ContDiffAt ℝ ∞ w z :=
      fun z hz => imCLM.contDiff.contDiffAt.comp z (hF z hz).1
    have hd : ∀ z ∈ ball 0 r, fderiv ℝ w z = form J u z := by
      intro z hz
      have hf := ((hF z hz).1.differentiableAt (by simp)).hasFDerivAt
      have hwi : HasFDerivAt w (imCLM.comp (fderiv ℝ F z)) z := imCLM.hasFDerivAt.comp z hf
      have hui : HasFDerivAt u (reCLM.comp (fderiv ℝ F z)) z := reCLM.hasFDerivAt.comp z hf
      apply ContinuousLinearMap.ext
      intro v
      rw [hwi.fderiv, form, neg_apply, comp_apply, hui.fderiv]
      have he := congrArg Complex.im ((hF z hz).2.2 v)
      simpa only [comp_apply, imCLM_apply, reCLM_apply, add_im, I_mul_im, zero_im,
        eq_neg_iff_add_eq_zero] using he
    have he : ∀ z ∈ ball 0 r, radial J u z = w z := by
      intro z hz
      simpa [w, h0] using radial_eq hw hd hz
    refine ⟨r, hr, hrR, u, fun z hz => ?_⟩
    have he' : radial J u =ᶠ[𝓝 z] w :=
      (show ∀ᶠ y in 𝓝 z, y ∈ ball 0 r from isOpen_ball.mem_nhds hz).mono (fun y hy => he y hy)
    refine ⟨hu z hz, (hw z hz).congr_of_eventuallyEq he', ?_, ?_⟩
    · rw [← hd z hz]
      exact (((hw z hz).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq he'
    · rw [he z hz, ← (hF z hz).2.1]
      exact ⟨fun ha => Complex.ext ha.1 ha.2,
        fun ha => ⟨congrArg Complex.re ha, congrArg Complex.im ha⟩⟩
  · rintro ⟨r, hr, hrR, u, hu⟩
    refine ⟨r, hr, hrR, fun z => (u z : ℂ) + I * (radial J u z : ℂ), fun z hz => ?_⟩
    obtain ⟨hs, hr', hi⟩ := pair_data (hu z hz).1 (hu z hz).2.1
      (((hu z hz).1.differentiableAt (by simp)).hasFDerivAt) (hu z hz).2.2.1
    refine ⟨hs, ?_, cr_pair (h z (ball_subset_ball hrR hz)).2.1 hr' (by simpa [form] using hi)⟩
    rw [← (hu z hz).2.2.2]
    constructor
    · intro hh
      exact ⟨by simpa [I_mul_re] using congrArg Complex.re hh,
        by simpa [I_mul_im] using congrArg Complex.im hh⟩
    · rintro ⟨ha, hb⟩
      simp [ha, hb]
  · let p := (fst ℝ ℝ ℝ).comp (snd ℝ E (ℝ × ℝ))
    let N := (inr ℝ E (ℝ × ℝ)).comp (snd ℝ E (ℝ × ℝ))
    let e : Space E := (0, 0, 1)
    have h0 := h 0 (mem_ball_self hR)
    have hn : p (J 0 e) ≠ 0 := by
      intro hp
      have hk (v : Space E) (hv : p v = 0) : p (J 0 v) = 0 := by
        have hdiv : divisor (v - v.2.2 • e) := by
          apply Prod.ext
          · simpa [p, e] using hv
          · simp [e]
        have ht : p (J 0 (v - v.2.2 • e)) = 0 :=
          congrArg Prod.fst (h0.2.2 rfl _ hdiv)
        simpa [map_sub, map_smul, hp] using ht
      let ex : Space E := (0, 1, 0)
      have hx : p ex = 1 := rfl
      have ht := hk (J 0 ex - p (J 0 ex) • ex) (by simp [map_sub, map_smul, hx])
      rw [map_sub, map_smul, map_sub, map_smul, h0.2.1, map_neg, hx] at ht
      simp only [smul_eq_mul] at ht
      nlinarith [sq_nonneg (p (J 0 ex))]
    have hc : ContinuousAt (fun z => p (J z e)) (0 : Space E) :=
      p.continuous.continuousAt.comp (h0.1.continuousAt.clm_apply continuousAt_const)
    obtain ⟨s, hs, hsn⟩ := Metric.mem_nhds_iff.mp (hc.eventually_ne hn)
    refine ⟨min s R, lt_min hs hR, min_le_right _ _, fun z => (p z : ℂ) +
      I * (-(p (J z (N z))) : ℝ), fun z hz => ?_⟩
    have hzR := ball_subset_ball (min_le_right s R) hz
    have hzS := ball_subset_ball (min_le_left s R) hz
    have hJ := h z hzR
    have hv : ContDiffAt ℝ ∞ (fun y => -(p (J y (N y)))) z :=
      (p.contDiff.contDiffAt.comp z (hJ.1.clm_apply N.contDiff.contDiffAt)).neg
    refine ⟨(ofRealCLM.contDiff.contDiffAt.comp z p.contDiff.contDiffAt).add
      (contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp z hv)), ?_, ?_⟩
    · constructor
      · intro hh
        have hx : z.2.1 = 0 := by simpa [p, I_mul_re] using congrArg Complex.re hh
        have hy : p (J z (N z)) = 0 := by simpa [I_mul_im] using congrArg Complex.im hh
        have hN : N z = z.2.2 • e := by ext <;> simp [N, e, hx]
        rw [hN, map_smul, map_smul, smul_eq_mul] at hy
        exact Prod.ext hx ((mul_eq_zero.mp hy).resolve_right (hsn hzS))
      · intro hzD
        have hh : N z = 0 := by simp [N, divisor] at hzD ⊢; exact hzD
        have hp : p z = 0 := congrArg Prod.fst hzD
        simp [hh, hp]
    · intro hzD
      have hNz : N z = 0 := by simp [N, divisor] at hzD ⊢; exact hzD
      have hd := (p.hasFDerivAt.comp z
        (((hJ.1.differentiableAt (by simp)).hasFDerivAt).clm_apply N.hasFDerivAt)).neg
      obtain ⟨_, hr', hi⟩ := pair_data p.contDiff.contDiffAt hv p.hasFDerivAt hd
      refine ⟨cr_pair hJ.2.1 hr' (fun v => ?_), fun he => ?_⟩
      · have hsub : divisor (v - N v) := by simp [N, divisor]
        have hp : p (J z (v - N v)) = 0 := congrArg Prod.fst (hJ.2.2 hzD _ hsub)
        rw [map_sub, map_sub, sub_eq_zero] at hp
        simpa [hNz, ← hp] using hi v
      · have hh := (hr' (0, 1, 0)).symm
        rw [he] at hh
        simpa [p] using hh
