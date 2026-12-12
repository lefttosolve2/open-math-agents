import OMAStatements.S_mo_154302

namespace OMA.S_mo_154302.Aux
open OMA.S_mo_154302 Complex Metric
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma smul_mem_ball {r : ℝ} {z : Space E} (hz : z ∈ ball (0 : Space E) r) {t : ℝ}
    (ht : t ∈ Set.uIcc (0:ℝ) 1) : t • z ∈ ball (0 : Space E) r := by
  rw [Set.uIcc_of_le zero_le_one] at ht
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  calc t * ‖z‖ ≤ 1 * ‖z‖ := by gcongr; exact ht.2
    _ = ‖z‖ := one_mul _
    _ < r := hz

/-- A → B: take u = Re F; the radial integral recovers Im F. -/
lemma AtoB (J : Space E → Space E →L[ℝ] Space E) (r : ℝ) (F : Space E → ℂ)
    (hF : ∀ z ∈ ball (0 : Space E) r, ContDiffAt ℝ ∞ F z ∧ (F z = 0 ↔ divisor z) ∧ CR J F z) :
    ∀ z ∈ ball (0 : Space E) r,
      ContDiffAt ℝ ∞ (fun z => (F z).re) z ∧ ContDiffAt ℝ ∞ (radial J (fun z => (F z).re)) z ∧
      HasFDerivAt (radial J (fun z => (F z).re)) (form J (fun z => (F z).re) z) z ∧
      ((F z).re = 0 ∧ radial J (fun z => (F z).re) z = 0 ↔ divisor z) := by
  set u : Space E → ℝ := fun z => (F z).re with hu_def
  set v : Space E → ℝ := fun z => (F z).im with hv_def
  have hu : ∀ z ∈ ball (0 : Space E) r, ContDiffAt ℝ ∞ u z := fun z hz =>
    reCLM.contDiff.contDiffAt.comp z (hF z hz).1
  have hv : ∀ z ∈ ball (0 : Space E) r, ContDiffAt ℝ ∞ v z := fun z hz =>
    imCLM.contDiff.contDiffAt.comp z (hF z hz).1
  have hFd : ∀ z ∈ ball (0 : Space E) r, HasFDerivAt F (fderiv ℝ F z) z := fun z hz =>
    ((hF z hz).1.differentiableAt (by simp)).hasFDerivAt
  have hud : ∀ z ∈ ball (0 : Space E) r, fderiv ℝ u z = reCLM.comp (fderiv ℝ F z) := fun z hz =>
    (reCLM.hasFDerivAt.comp z (hFd z hz)).fderiv
  have hvd : ∀ z ∈ ball (0 : Space E) r, fderiv ℝ v z = imCLM.comp (fderiv ℝ F z) := fun z hz =>
    (imCLM.hasFDerivAt.comp z (hFd z hz)).fderiv
  have hform : ∀ z ∈ ball (0 : Space E) r, form J u z = fderiv ℝ v z := by
    intro z hz
    refine ContinuousLinearMap.ext fun w => ?_
    have hcr := (hF z hz).2.2 w
    have h2 : fderiv ℝ F z (J z w) = I * fderiv ℝ F z w := by
      linear_combination (-I) * hcr + (fderiv ℝ F z (J z w)) * I_sq
    simp only [form, ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, hud z hz,
      hvd z hz, reCLM_apply, imCLM_apply, h2, mul_re, I_re, I_im]
    ring
  intro z hz
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg z) (mem_ball_zero_iff.1 hz)
  have h0 : (0 : Space E) ∈ ball (0 : Space E) r := mem_ball_self hr
  have hv0 : v 0 = 0 := by
    have := ((hF 0 h0).2.1).2 (show divisor (0 : Space E) from rfl)
    simp [hv_def, this]
  have hrad : ∀ y ∈ ball (0 : Space E) r, radial J u y = v y := by
    intro y hy
    simp only [radial]
    have hderiv : ∀ t ∈ Set.uIcc (0:ℝ) 1,
        HasDerivAt (fun t : ℝ => v (t • y)) (fderiv ℝ v (t • y) y) t := by
      intro t ht
      have hd := ((hv _ (smul_mem_ball hy ht)).differentiableAt (by simp)).hasFDerivAt
      have := hd.comp_hasDerivAt t ((hasDerivAt_id t).smul_const y)
      simp only [one_smul, id] at this
      exact this
    have hcont : ContinuousOn (fun t : ℝ => fderiv ℝ v (t • y) y) (Set.uIcc 0 1) := by
      intro t ht
      apply ContinuousAt.continuousWithinAt
      have h1 : ContinuousAt (fderiv ℝ v) (t • y) :=
        ((hv _ (smul_mem_ball hy ht)).fderiv_right (m := 0) (by simp)).continuousAt
      have h2 : ContinuousAt (fun t : ℝ => t • y) t :=
        (continuous_id.smul continuous_const).continuousAt
      exact (ContinuousAt.comp (g := fderiv ℝ v) (f := fun s : ℝ => s • y) h1 h2).clm_apply
        continuousAt_const
    rw [intervalIntegral.integral_congr (g := fun t => fderiv ℝ v (t • y) y)
      (fun t ht => by simp only [hform _ (smul_mem_ball hy ht)])]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp [hv0]
  have hev : radial J u =ᶠ[nhds z] v := Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hrad
  refine ⟨hu z hz, (hv z hz).congr_of_eventuallyEq hev, ?_, ?_⟩
  · rw [hform z hz]
    exact (((hv z hz).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hev
  · rw [hrad z hz, ← (hF z hz).2.1]
    simp [Complex.ext_iff, hv_def]

/-- B → A: F = u + i · radial. -/
lemma BtoA (J : Space E → Space E →L[ℝ] Space E) (r : ℝ)
    (hJ : ∀ z ∈ ball (0 : Space E) r, ∀ v, J z (J z v) = -v) (u : Space E → ℝ)
    (hu : ∀ z ∈ ball (0 : Space E) r, ContDiffAt ℝ ∞ u z ∧ ContDiffAt ℝ ∞ (radial J u) z ∧
      HasFDerivAt (radial J u) (form J u z) z ∧ (u z = 0 ∧ radial J u z = 0 ↔ divisor z)) :
    ∀ z ∈ ball (0 : Space E) r,
      ContDiffAt ℝ ∞ (fun z => (u z : ℂ) + I * (radial J u z : ℂ)) z ∧
      ((u z : ℂ) + I * (radial J u z : ℂ) = 0 ↔ divisor z) ∧
      CR J (fun z => (u z : ℂ) + I * (radial J u z : ℂ)) z := by
  intro z hz
  obtain ⟨h1, h2, h3, h4⟩ := hu z hz
  have c1 : ContDiffAt ℝ ∞ (fun y => (u y : ℂ)) z :=
    (ofRealCLM.contDiff.contDiffAt.comp z h1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by simp)
  have c2 : ContDiffAt ℝ ∞ (fun y => (radial J u y : ℂ)) z :=
    (ofRealCLM.contDiff.contDiffAt.comp z h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by simp)
  refine ⟨c1.add (contDiffAt_const.mul c2), ?_, ?_⟩
  · rw [← h4]
    simp [Complex.ext_iff]
  · intro w
    have a := ofRealCLM.hasFDerivAt.comp z ((h1.differentiableAt (by simp)).hasFDerivAt)
    have b := (ofRealCLM.hasFDerivAt.comp z h3).const_smul I
    have hF : HasFDerivAt (fun z => (u z : ℂ) + I * (radial J u z : ℂ))
        (ofRealCLM.comp (fderiv ℝ u z) + I • ofRealCLM.comp (form J u z)) z := by
      refine (a.add b).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      simp
    rw [hF.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ofRealCLM_apply, form, smul_eq_mul, hJ z hz w, map_neg,
      ContinuousLinearMap.neg_apply]
    ring_nf
    rw [I_sq]
    ring

lemma Pnorm (z : Space E) : ‖((z.1, (0 : ℝ × ℝ)) : Space E)‖ ≤ ‖z‖ := by
  rw [Prod.norm_def]
  simp only [norm_zero]
  rw [max_eq_left (norm_nonneg _)]
  exact norm_fst_le z

section normal
variable (A : Space E →L[ℝ] Space E)

lemma jlin (t : ℝ) (w : ℝ × ℝ) : (A ((0 : E), t • w)).2 = t • (A ((0 : E), w)).2 := by
  have : ((0 : E), t • w) = t • (((0 : E), w) : Space E) := by ext <;> simp
  rw [this, map_smul, Prod.smul_snd]

lemma hsplit (hinv : ∀ v, divisor v → divisor (A v)) (v : Space E) :
    (A v).2 = (A ((0 : E), v.2)).2 := by
  have e : v = ((v.1, (0 : ℝ × ℝ)) : Space E) + ((0 : E), v.2) := by ext <;> simp
  conv_lhs => rw [e]
  have h0 : divisor (A ((v.1, (0 : ℝ × ℝ)) : Space E)) := hinv _ (show divisor _ from rfl)
  rw [map_add, Prod.snd_add, show (A ((v.1, (0 : ℝ × ℝ)) : Space E)).2 = 0 from h0, zero_add]

lemma jj (hA2 : ∀ v, A (A v) = -v) (hinv : ∀ v, divisor v → divisor (A v)) (w : ℝ × ℝ) :
    (A ((0 : E), (A ((0 : E), w)).2)).2 = -w := by
  rw [← hsplit A hinv, hA2]
  rfl

lemma jzero (hA2 : ∀ v, A (A v) = -v) (hinv : ∀ v, divisor v → divisor (A v)) (w : ℝ × ℝ)
    (h1 : w.1 = 0) (h2 : (A ((0 : E), w)).2.1 = 0) : w = 0 := by
  obtain ⟨w1, t⟩ := w
  simp only at h1
  subst h1
  have hw : ((0 : ℝ), t) = t • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hw, jlin] at h2
  by_cases ht : t = 0
  · simp [ht]
  exfalso
  simp only [Prod.smul_fst, smul_eq_mul, mul_eq_zero, ht, false_or] at h2
  have hc : (A ((0 : E), ((0 : ℝ), (1 : ℝ)))).2 =
      (A ((0 : E), ((0 : ℝ), (1 : ℝ)))).2.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext
    · simp [h2]
    · simp
  have := jj A hA2 hinv ((0 : ℝ), (1 : ℝ))
  rw [hc, jlin, hc] at this
  have h3 := congrArg Prod.snd this
  simp at h3
  nlinarith [sq_nonneg (A ((0 : E), ((0 : ℝ), (1 : ℝ)))).2.2]

end normal

end OMA.S_mo_154302.Aux

open scoped ContDiff in
open OMA.S_mo_154302 OMA.S_mo_154302.Aux Complex Metric in
/-- (A↔B): u = Re F and the radial primitive of −du∘J is Im F by the fundamental theorem of
calculus, conversely F = u + i·radial. (C): F(e,w) = w₁ − i (j_e w)₁ with j_e the complex
structure induced by J on the normal plane. -/
theorem OMA.solution : type_of% @OMA.S_mo_154302.main := by
  intro E _ _ _ J R hR hJ
  refine ⟨⟨fun ⟨r, hr, hrR, F, hF⟩ => ⟨r, hr, hrR, fun z => (F z).re, AtoB J r F hF⟩,
    fun ⟨r, hr, hrR, u, hu⟩ => ⟨r, hr, hrR, _, BtoA J r (fun z hz => (hJ z
      (ball_subset_ball hrR hz)).2.1) u hu⟩⟩, ?_⟩
  let P : Space E →L[ℝ] Space E :=
    (ContinuousLinearMap.inl ℝ E (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ E (ℝ × ℝ))
  let Q : Space E →L[ℝ] Space E :=
    (ContinuousLinearMap.inr ℝ E (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ E (ℝ × ℝ))
  let π : Space E →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ E (ℝ × ℝ))
  have hPb : ∀ z ∈ ball (0 : Space E) R, P z ∈ ball (0 : Space E) R := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    exact lt_of_le_of_lt (Pnorm z) hz
  have hPd : ∀ z, divisor (P z) := fun z => rfl
  refine ⟨R, hR, le_rfl, fun z => (π z : ℂ) - I * (π (J (P z) (Q z)) : ℂ), fun z hz => ?_⟩
  have hA2 := (hJ _ (hPb z hz)).2.1
  have hinv := (hJ _ (hPb z hz)).2.2 (hPd z)
  have hAc : ContDiffAt ℝ ∞ (fun y => J (P y)) z :=
    (hJ _ (hPb z hz)).1.comp z P.contDiff.contDiffAt
  have hjm : ContDiffAt ℝ ∞ (fun y => J (P y) (Q y)) z := hAc.clm_apply Q.contDiff.contDiffAt
  refine ⟨?_, ?_, fun hdiv => ?_⟩
  · have c1 : ContDiffAt ℝ ∞ (fun y => (π y : ℂ)) z :=
      (ofRealCLM.contDiff.contDiffAt.comp z π.contDiff.contDiffAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => by simp)
    have c2 : ContDiffAt ℝ ∞ (fun y => (π (J (P y) (Q y)) : ℂ)) z :=
      (ofRealCLM.contDiff.contDiffAt.comp z (π.contDiff.contDiffAt.comp z hjm)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => by simp)
    exact c1.sub (contDiffAt_const.mul c2)
  · have e : ((π z : ℂ) - I * (π (J (P z) (Q z)) : ℂ) = 0) ↔
        (π z = 0 ∧ π (J (P z) (Q z)) = 0) := by
      simp [Complex.ext_iff]
    rw [e]
    constructor
    · rintro ⟨h1, h2⟩
      exact jzero (J (P z)) hA2 hinv z.2 h1 h2
    · intro h
      have hq : Q z = 0 := by
        change ((0 : E), z.2) = 0
        rw [show z.2 = 0 from h]; rfl
      refine ⟨by simp [π, show z.2 = 0 from h], by simp [hq]⟩
  · have hq : Q z = 0 := by
      change ((0 : E), z.2) = 0
      rw [show z.2 = 0 from hdiv]; rfl
    have hPz : P z = z := by
      change ((z.1, (0 : ℝ × ℝ)) : Space E) = z
      rw [← show z.2 = 0 from hdiv]
    have hAd : HasFDerivAt (fun y => J (P y)) (fderiv ℝ (fun y => J (P y)) z) z :=
      (hAc.differentiableAt (by simp)).hasFDerivAt
    have hjd := hAd.clm_apply Q.hasFDerivAt
    rw [hq, map_zero, add_zero] at hjd
    have a := ofRealCLM.hasFDerivAt.comp z π.hasFDerivAt
    have b := (ofRealCLM.hasFDerivAt.comp z (π.hasFDerivAt.comp z hjd)).const_smul I
    have hF : HasFDerivAt (fun y => (π y : ℂ) - I * (π (J (P y) (Q y)) : ℂ))
        (ofRealCLM.comp π - I • ofRealCLM.comp (π.comp ((J (P z)).comp Q))) z := by
      refine (a.sub b).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      simp
    have hval : ∀ v : Space E, fderiv ℝ (fun y => (π y : ℂ) - I * (π (J (P y) (Q y)) : ℂ)) z v =
        (v.2.1 : ℂ) - I * ((J z ((0 : E), v.2)).2.1 : ℂ) := by
      intro v
      rw [hF.fderiv]
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply, ofRealCLM_apply, smul_eq_mul, hPz]
      rfl
    rw [hPz] at hA2 hinv
    constructor
    · intro v
      rw [hval, hval]
      have k1 : (J z v).2 = (J z ((0 : E), v.2)).2 := hsplit (J z) hinv v
      have k2 := jj (J z) hA2 hinv v.2
      rw [k1, k2]
      simp only [Prod.fst_neg, Complex.ofReal_neg]
      linear_combination ((v.2.1 : ℝ) : ℂ) * I_sq
    · rw [hval]
      intro h
      have := congrArg Complex.re h
      simp at this
