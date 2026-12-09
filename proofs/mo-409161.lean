import OMAStatements.S_mo_409161

open Complex Filter Function MeasureTheory Set
open scoped Topology Interval

namespace OMA.S_mo_409161

noncomputable section

private abbrev OneForm := Space → Space →L[ℝ] ℝ

private theorem punctured_open : IsOpen punctured := isClosed_singleton.isOpen_compl

private theorem mem_punctured_iff (x : Space) : x ∈ punctured ↔ x ≠ 0 := Iff.rfl

private def rotation (s : ℝ) : ℂ := Complex.exp ((s : ℂ) * I)

private theorem rotation_deriv (s : ℝ) :
    HasDerivAt rotation (I * rotation s) s := by
  have h : circleMap 0 1 = rotation := by
    funext t
    simp [circleMap, rotation]
  simpa only [h, mul_comm (rotation s) I] using hasDerivAt_circleMap 0 1 s

private theorem rotation_ne_zero (s : ℝ) : rotation s ≠ 0 := Complex.exp_ne_zero _

private theorem rotation_norm (s : ℝ) : ‖rotation s‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I s

private abbrev fullTurn : ℝ := 2 * Real.pi

private theorem rotation_full_turn (n : ℕ) : rotation ((n : ℝ) * fullTurn) = 1 := by
  unfold rotation
  push_cast
  rw [show (n : ℂ) * (2 * (Real.pi : ℂ)) * I = n * (2 * (Real.pi : ℂ) * I) by ring]
  exact Complex.exp_nat_mul_two_pi_mul_I n

private theorem rotation_at_zero : rotation 0 = 1 := by simp [rotation]

private theorem rotation_at_turn : rotation fullTurn = rotation 0 := by
  simpa [rotation_at_zero] using rotation_full_turn 1

set_option maxHeartbeats 1000000 in
private theorem period_eq {α : OneForm} (hα : ContDiffOn ℝ 1 α punctured)
    {γ W V M : ℝ → ℝ → Space}
    (hγ : Continuous (uncurry γ)) (hW : Continuous (uncurry W))
    (hV : Continuous (uncurry V)) (hM : Continuous (uncurry M))
    (hmem : ∀ t s, γ t s ∈ punctured)
    (ht : ∀ t s, HasDerivAt (fun y => γ y s) (W t s) t)
    (hs : ∀ t s, HasDerivAt (γ t) (V t s) s)
    (htV : ∀ t s, HasDerivAt (fun y => V y s) (M t s) t)
    (hsW : ∀ t s, HasDerivAt (W t) (M t s) s)
    (hsymm : ∀ t s, (fderiv ℝ α (γ t s) (W t s)) (V t s) =
      (fderiv ℝ α (γ t s) (V t s)) (W t s))
    (hclose : ∀ t, γ t fullTurn = γ t 0 ∧ W t fullTurn = W t 0)
    (a b : ℝ) :
    (∫ s in 0..fullTurn, α (γ a s) (V a s)) =
      ∫ s in 0..fullTurn, α (γ b s) (V b s) := by
  let P (t s : ℝ) : ℝ := α (γ t s) (V t s)
  let Q (t s : ℝ) : ℝ := α (γ t s) (W t s)
  let D (t s : ℝ) : ℝ := (fderiv ℝ α (γ t s) (W t s)) (V t s) + α (γ t s) (M t s)
  have hmaps : ∀ p : ℝ × ℝ, uncurry γ p ∈ punctured := fun p => hmem p.1 p.2
  have hcα := hα.continuousOn.comp_continuous hγ hmaps
  have hcdα := (hα.continuousOn_fderiv_of_isOpen punctured_open le_rfl).comp_continuous hγ hmaps
  have hcP : Continuous (uncurry P) := hcα.clm_apply hV
  have hcPs (t : ℝ) : Continuous (P t) :=
    hcP.comp (continuous_const.prodMk continuous_id)
  have hcD : Continuous (uncurry D) := ((hcdα.clm_apply hW).clm_apply hV).add (hcα.clm_apply hM)
  have hdα (t s : ℝ) : HasFDerivAt α (fderiv ℝ α (γ t s)) (γ t s) :=
    (hα.differentiableOn one_ne_zero _ (hmem t s)).differentiableAt
      (punctured_open.mem_nhds (hmem t s)) |>.hasFDerivAt
  have hdP (t s : ℝ) : HasDerivAt (fun t => P t s) (D t s) t :=
    ((hdα t s).comp_hasDerivAt t (ht t s)).clm_apply (htV t s)
  have hdQ (t s : ℝ) : HasDerivAt (Q t) (D t s) s := by
    unfold D
    rw [hsymm t s]
    exact ((hdα t s).comp_hasDerivAt s (hs t s)).clm_apply (hsW t s)
  have hinner (s : ℝ) : (∫ t in a..b, D t s) = P b s - P a s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdP t s)
      ((hcD.comp (continuous_id.prodMk (continuous_const (y := s)))).intervalIntegrable a b)
  have hzero (t : ℝ) : (∫ s in 0..fullTurn, D t s) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hdQ t s)
      ((hcD.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
    unfold Q
    rw [(hclose t).1, (hclose t).2, sub_self]
  have hint : IntegrableOn (uncurry D) (uIoc a b ×ˢ uIoc 0 fullTurn) :=
    (hcD.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hz : (∫ s in 0..fullTurn, (P b s - P a s)) = 0 := by
    simp_rw [← hinner]
    rw [← intervalIntegral_intervalIntegral_swap hint]
    simp_rw [hzero]
    simp
  rw [intervalIntegral.integral_sub
    ((hcPs b).intervalIntegrable 0 fullTurn) ((hcPs a).intervalIntegrable 0 fullTurn)] at hz
  exact (sub_eq_zero.mp hz).symm

private def rotatedLoop (w : ℂ) (t s : ℝ) : Space :=
  (rotation t * (rotation s + (t : ℂ) * w), rotation t * w)

private def rotatedTangent (t s : ℝ) : Space := (rotation t * (I * rotation s), 0)

private def rotatedMixed (t s : ℝ) : Space := (I * (rotation t * (I * rotation s)), 0)

private theorem rotatedLoop_deriv_time (w : ℂ) (t s : ℝ) :
    HasDerivAt (fun y => rotatedLoop w y s) (field (rotatedLoop w t s)) t := by
  have hw := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
  have h := ((rotation_deriv t).mul (hw.const_add (rotation s))).prodMk
    ((rotation_deriv t).mul_const w)
  convert h using 1 <;> simp [rotatedLoop, field, Complex.ofRealCLM_apply, mul_add, mul_assoc]

private theorem rotatedLoop_deriv_angle (w : ℂ) (t s : ℝ) :
    HasDerivAt (rotatedLoop w t) (rotatedTangent t s) s := by
  exact (((rotation_deriv s).add_const ((t : ℂ) * w)).const_mul (rotation t)).prodMk
    (hasDerivAt_const s (rotation t * w))

private theorem rotatedTangent_deriv_time (t s : ℝ) :
    HasDerivAt (fun y => rotatedTangent y s) (rotatedMixed t s) t := by
  convert ((rotation_deriv t).mul_const (I * rotation s)).prodMk (hasDerivAt_const t (0 : ℂ)) using 1 <;>
    simp [rotatedTangent, rotatedMixed, mul_assoc]

private theorem rotatedField_deriv_angle (w : ℂ) (t s : ℝ) :
    HasDerivAt (fun y => field (rotatedLoop w t y)) (rotatedMixed t s) s := by
  have h := (((((rotation_deriv s).add_const ((t : ℂ) * w)).const_mul
    (rotation t)).const_mul I).add_const (rotation t * w)).prodMk
      (hasDerivAt_const s (I * (rotation t * w)))
  exact h

private def loopPeriod (α : OneForm) (c w : ℂ) : ℝ :=
  ∫ s in 0..fullTurn, α (c + rotation s, w) (I * rotation s, 0)

private theorem loopPeriod_continuous {α : OneForm} (hα : ContDiffOn ℝ 1 α punctured)
    {c : ℂ} (hc : ∀ s, c + rotation s ≠ 0) : Continuous (loopPeriod α c) := by
  have hg : Continuous (fun p : ℂ × ℝ => (c + rotation p.2, p.1)) := by unfold rotation; fun_prop
  have hm : ∀ p : ℂ × ℝ, (c + rotation p.2, p.1) ∈ punctured := by
    intro p
    exact (mem_punctured_iff _).2 (fun h => hc p.2 (congrArg Prod.fst h))
  have hcont : Continuous (uncurry fun w s => α (c + rotation s, w) (I * rotation s, 0)) :=
    (hα.continuousOn.comp_continuous hg hm).clm_apply (by unfold rotation; fun_prop)
  have eqIntegral : loopPeriod α c = fun w => ∫ s in Icc 0 fullTurn, α (c + rotation s, w) (I * rotation s, 0) := by
    funext w
    unfold loopPeriod
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Icc_eq_integral_Ioc]
  rw [eqIntegral]
  exact continuous_parametric_integral_of_continuous hcont isCompact_Icc

private theorem center_two_ne_zero (r : ℝ) (hr : |r| ≤ 1) (s : ℝ) :
    (2 : ℂ) + (r : ℂ) * rotation s ≠ 0 := by
  intro he
  have hneg : (r : ℂ) * rotation s = -2 := eq_neg_of_add_eq_zero_right he
  have hn := congrArg norm hneg
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, rotation_norm, mul_one] at hn
  have hn2 : ‖(-2 : ℂ)‖ = 2 := by norm_num
  linarith

private theorem center_closed {α : OneForm}
    (hα : ∀ x ∈ punctured, ∀ v : Space,
      (fderiv ℝ α x (field x)) v = (fderiv ℝ α x v) (field x))
    {z : ℂ} (hz : z ≠ 0) (a b : ℂ) :
    (fderiv ℝ α (z, 0) (a, 0)) (b, 0) = (fderiv ℝ α (z, 0) (b, 0)) (a, 0) := by
  let x : Space := (z, 0)
  let e : Space := (I * z, 0)
  let f : Space := (I * (I * z), 0)
  let D := fderiv ℝ α x
  have he : I * z ≠ 0 := mul_ne_zero Complex.I_ne_zero hz
  have hmem : x ∈ punctured := (mem_punctured_iff _).2 (fun h => hz (congrArg Prod.fst h))
  have hs : D e f = D f e := by simpa [D, e, x, field] using hα x hmem f
  have decompose (c : ℂ) : (c, (0 : ℂ)) = (c / (I * z)).re • e + (c / (I * z)).im • f := by
    apply Prod.ext
    · change c = (c / (I * z)).re • (I * z) + (c / (I * z)).im • (I * (I * z))
      simp only [Complex.real_smul]
      calc
        c = (c / (I * z)) * (I * z) := (div_mul_cancel₀ c he).symm
        _ = _ := by
          conv_lhs => rw [← Complex.re_add_im (c / (I * z))]
          ring
    · simp [e, f]
  change D (a, 0) (b, 0) = D (b, 0) (a, 0)
  rw [decompose a, decompose b]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, hs]
  ring

private theorem translated_period_zero {α : OneForm} (hα : ContDiffOn ℝ 1 α punctured)
    (hclosed : ∀ x ∈ punctured, ∀ v : Space,
      (fderiv ℝ α x (field x)) v = (fderiv ℝ α x v) (field x)) :
    loopPeriod α 2 0 = 0 := by
  let γ (t s : ℝ) : Space := (2 + (Real.cos t : ℂ) * rotation s, 0)
  let W (t s : ℝ) : Space := (-(Real.sin t : ℂ) * rotation s, 0)
  let V (t s : ℝ) : Space := ((Real.cos t : ℂ) * (I * rotation s), 0)
  let M (t s : ℝ) : Space := (-(Real.sin t : ℂ) * (I * rotation s), 0)
  have hn (t s : ℝ) : 2 + (Real.cos t : ℂ) * rotation s ≠ 0 :=
    center_two_ne_zero _ (abs_le.mpr ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩) s
  have h := period_eq hα (γ := γ) (W := W) (V := V) (M := M)
    (by unfold γ rotation; fun_prop) (by unfold W rotation; fun_prop) (by unfold V rotation; fun_prop)
    (by unfold M rotation; fun_prop)
    (fun t s => (mem_punctured_iff _).2 (fun he => hn t s (congrArg Prod.fst he)))
    (fun t s => by
      simpa [γ, W] using (((Real.hasDerivAt_cos t).ofReal_comp.mul_const (rotation s)).const_add 2).prodMk
        (hasDerivAt_const t (0 : ℂ)))
    (fun t s => (((rotation_deriv s).const_mul (Real.cos t : ℂ)).const_add 2).prodMk
      (hasDerivAt_const s (0 : ℂ)))
    (fun t s => by
      simpa [V, M] using ((Real.hasDerivAt_cos t).ofReal_comp.mul_const (I * rotation s)).prodMk
        (hasDerivAt_const t (0 : ℂ)))
    (fun t s => ((rotation_deriv s).const_mul (-(Real.sin t : ℂ))).prodMk
      (hasDerivAt_const s (0 : ℂ)))
    (fun t s => center_closed hclosed (hn t s) _ _)
    (fun t => by simp [γ, W, rotation_at_turn]) 0 (Real.pi / 2)
  simpa [loopPeriod, γ, V, Real.cos_pi_div_two, show ((0 : ℂ), (0 : ℂ)) = 0 from rfl] using h

private theorem periods_agree_at_nonzero_slice {α : OneForm} (hα : ContDiffOn ℝ 1 α punctured)
    (hclosed : ∀ x ∈ punctured, ∀ v : Space,
      (fderiv ℝ α x (field x)) v = (fderiv ℝ α x v) (field x))
    {w : ℂ} (hw : w ≠ 0) (n : ℕ) (hshift : ((n : ℂ) * (fullTurn : ℂ)) * w = 2) :
    loopPeriod α 0 w = loopPeriod α 2 w := by
  have hm (t s : ℝ) : rotatedLoop w t s ∈ punctured := (mem_punctured_iff _).2
    (fun he => mul_ne_zero (rotation_ne_zero t) hw (congrArg Prod.snd he))
  have h := period_eq hα (γ := rotatedLoop w) (W := fun t s => field (rotatedLoop w t s))
    (V := rotatedTangent) (M := rotatedMixed)
    (by unfold uncurry rotatedLoop rotation; fun_prop) (by unfold uncurry field rotatedLoop rotation; fun_prop)
    (by unfold uncurry rotatedTangent rotation; fun_prop) (by unfold uncurry rotatedMixed rotation; fun_prop)
    hm (rotatedLoop_deriv_time w) (rotatedLoop_deriv_angle w) rotatedTangent_deriv_time
    (rotatedField_deriv_angle w) (fun t s => hclosed _ (hm t s) _)
    (fun t => by simp [rotatedLoop, rotation_at_turn]) 0 ((n : ℝ) * fullTurn)
  have hshift' : (n : ℂ) * (2 * (Real.pi : ℂ)) * w = 2 := by simpa using hshift
  simpa [loopPeriod, rotatedLoop, rotatedTangent, rotation_at_zero, rotation_full_turn,
    Complex.ofReal_mul, hshift', add_comm] using h

private theorem not_adapted : ¬ ∃ α : OneForm,
    ContDiffOn ℝ 1 α punctured ∧
    (∀ x ∈ punctured, 0 < α x (field x)) ∧
    (∀ x ∈ punctured, ∀ v : Space,
      (fderiv ℝ α x (field x)) v = (fderiv ℝ α x v) (field x)) := by
  rintro ⟨α, hα, hpos, hclosed⟩
  let w (n : ℕ) : ℂ := ((2 / fullTurn / (n + 1 : ℝ) : ℝ) : ℂ)
  have hpi : 0 < fullTurn := Real.two_pi_pos
  have hw (n : ℕ) : w n ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    positivity
  have hlim : Tendsto w atTop (𝓝 0) := by
    have hr : Tendsto (fun n : ℕ => (2 / fullTurn) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat (2 / fullTurn))
        |>.congr (fun n => by push_cast; rfl)
    simpa only [w, Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.comp hr
  have heq (n : ℕ) : loopPeriod α 0 (w n) = loopPeriod α 2 (w n) := by
    apply periods_agree_at_nonzero_slice hα hclosed (hw n) (n + 1)
    have hs : (((n + 1 : ℕ) : ℝ) * fullTurn) * (2 / fullTurn / ((n : ℝ) + 1)) = 2 := by
      push_cast
      field_simp [ne_of_gt hpi]
    change ((n + 1 : ℕ) : ℂ) * (fullTurn : ℂ) * ((2 / fullTurn / ((n : ℝ) + 1) : ℝ) : ℂ) = 2
    exact_mod_cast hs
  have hc0 : ∀ s, (0 : ℂ) + rotation s ≠ 0 := fun s => by simpa using rotation_ne_zero s
  have hc2 : ∀ s, (2 : ℂ) + rotation s ≠ 0 := fun s => by
    simpa using center_two_ne_zero 1 (by norm_num) s
  have hlim0 := (loopPeriod_continuous hα hc0).continuousAt.tendsto.comp hlim
  have hlim2 := (loopPeriod_continuous hα hc2).continuousAt.tendsto.comp hlim
  have he : loopPeriod α 0 0 = loopPeriod α 2 0 :=
    tendsto_nhds_unique hlim0 ((tendsto_congr heq).mpr hlim2)
  have hp (s : ℝ) : 0 < α (rotation s, 0) (I * rotation s, 0) := by
    have hm := (mem_punctured_iff (rotation s, 0)).2
      (fun he => rotation_ne_zero s (congrArg Prod.fst he))
    simpa [field] using hpos _ hm
  have hc : Continuous (fun s => α (rotation s, 0) (I * rotation s, 0)) :=
    (hα.continuousOn.comp_continuous (by unfold rotation; fun_prop)
      (fun s => (mem_punctured_iff _).2 (fun he => rotation_ne_zero s (congrArg Prod.fst he)))).clm_apply
      (by unfold rotation; fun_prop)
  have hpositive : 0 < loopPeriod α 0 0 := by
    simpa [loopPeriod] using intervalIntegral.integral_pos Real.two_pi_pos hc.continuousOn
      (fun s _ => (hp s).le) ⟨0, ⟨le_rfl, hpi.le⟩, hp 0⟩
  rw [he, translated_period_zero hα hclosed] at hpositive
  exact (lt_irrefl 0) hpositive

private theorem field_bijective : Function.Bijective field := by
  let inverse (x : Space) : Space := (-I * (x.1 - (-I * x.2)), -I * x.2)
  have hI (a : ℂ) : I * (I * a) = -a := by rw [← mul_assoc, I_mul_I, neg_mul, one_mul]
  have hl : LeftInverse inverse field := by
    rintro ⟨z,w⟩
    simp [inverse, field, hI]
  have hr : RightInverse inverse field := by
    rintro ⟨z,w⟩
    simp [inverse, field, mul_neg, hI]
  exact ⟨hl.injective, hr.surjective⟩

end

end OMA.S_mo_409161

open OMA.S_mo_409161

theorem OMA.solution : type_of% @OMA.S_mo_409161.main := ⟨field_bijective, not_adapted⟩
