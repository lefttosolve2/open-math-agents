import OMAStatements.S_mo_148938

noncomputable section
open MeasureTheory Set
open scoped Interval

namespace OMA.S_mo_148938

private lemma integral_add {L : ℝ} {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    integral L (f + g) = integral L f + integral L g := by
  unfold integral
  simp only [Pi.add_apply]
  have eq (t : ℝ) : (∫ x in (0 : ℝ)..L, f (t,x) + g (t,x)) =
      (∫ x in (0 : ℝ)..L, f (t,x)) + ∫ x in (0 : ℝ)..L, g (t,x) :=
    intervalIntegral.integral_add
      ((hf.comp (by fun_prop : Continuous fun x => (t,x))).intervalIntegrable 0 L)
      ((hg.comp (by fun_prop : Continuous fun x => (t,x))).intervalIntegrable 0 L)
  simp_rw [eq]
  exact intervalIntegral.integral_add
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun t x => f (t,x)) hf 0 L).intervalIntegrable 0 1)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun t x => g (t,x)) hg 0 L).intervalIntegrable 0 1)

private lemma integral_swap {L : ℝ} {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    integral L f = ∫ x in (0 : ℝ)..L, ∫ t in (0 : ℝ)..1, f (t,x) := by
  apply intervalIntegral_intervalIntegral_swap
  exact ((hf.continuousOn).integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

private lemma cross {L : ℝ} {a a' b b' : ℝ → ℝ} {w wt wx : ℝ × ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (a' t) t) (haa : ∀ t, HasDerivAt a' (a t) t)
    (hb : ∀ x, HasDerivAt b (b' x) x) (hbb : ∀ x, HasDerivAt b' (-b x) x)
    (hw : Continuous w) (hwt : Continuous wt) (hwx : Continuous wx)
    (hdt : ∀ t x, HasDerivAt (fun s => w (s,x)) (wt (t,x)) t)
    (hdx : ∀ t x, HasDerivAt (fun y => w (t,y)) (wx (t,x)) x)
    (h0 : ∀ x, w (0,x) = 0) (h1 : ∀ x, w (1,x) = 0)
    (hp : ∀ t, w (t,L) = w (t,0)) (hbp : b' L = b' 0) :
    integral L (fun z => a' z.1 * b z.2 * wt z + a z.1 * b' z.2 * wx z) = 0 := by
  have ca : Continuous a := continuous_iff_continuousAt.mpr fun t => (ha t).continuousAt
  have ca' : Continuous a' := continuous_iff_continuousAt.mpr fun t => (haa t).continuousAt
  have cb : Continuous b := continuous_iff_continuousAt.mpr fun x => (hb x).continuousAt
  have cb' : Continuous b' := continuous_iff_continuousAt.mpr fun x => (hbb x).continuousAt
  let f : ℝ × ℝ → ℝ := fun z => a' z.1 * b z.2 * wt z
  let g : ℝ × ℝ → ℝ := fun z => a z.1 * b' z.2 * wx z
  let h : ℝ × ℝ → ℝ := fun z => a z.1 * b z.2 * w z
  have cf : Continuous f := by fun_prop
  have cg : Continuous g := by fun_prop
  have ch : Continuous h := by fun_prop
  change integral L (f + g) = 0
  rw [integral_add cf cg, integral_swap cf]
  have it (x : ℝ) : (∫ t in (0 : ℝ)..1, f (t,x)) = -(∫ t in (0 : ℝ)..1, h (t,x)) := by
    simpa [f, h, h0, h1] using intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ => (haa t).mul_const (b x)) (fun t _ => hdt t x)
      ((ca.mul continuous_const).intervalIntegrable 0 1)
      ((hwt.comp (by fun_prop : Continuous fun t => (t,x))).intervalIntegrable 0 1)
  have ix (t : ℝ) : (∫ x in (0 : ℝ)..L, g (t,x)) = ∫ x in (0 : ℝ)..L, h (t,x) := by
    simpa [g, h, hp, hbp, mul_neg, neg_mul, intervalIntegral.integral_neg] using
      intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun x _ => (hbb x).const_mul (a t)) (fun x _ => hdx t x)
        ((continuous_const.mul cb.neg).intervalIntegrable 0 L)
        ((hwx.comp (by fun_prop : Continuous fun x => (t,x))).intervalIntegrable 0 L)
  simp_rw [it, intervalIntegral.integral_neg]
  rw [← integral_swap ch]
  unfold integral
  simp_rw [ix]
  exact neg_add_cancel _

private lemma energy {L : ℝ} (hL : 0 ≤ L) {f g p q : ℝ × ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hp : Continuous p) (hq : Continuous q)
    (hc : integral L (fun z => f z * p z + g z * q z) = 0) :
    integral L (fun z => f z ^ 2 + g z ^ 2) ≤
      integral L (fun z => (f z + p z) ^ 2 + (g z + q z) ^ 2) := by
  have he : (fun z => (f z + p z) ^ 2 + (g z + q z) ^ 2) =
      (fun z => f z ^ 2 + g z ^ 2) + (fun z => p z ^ 2 + q z ^ 2) +
        (fun z => (f z * p z + g z * q z) * 2) := by
    funext z
    simp only [Pi.add_apply]
    ring
  have cross2 : integral L (fun z => (f z * p z + g z * q z) * 2) = 0 := by
    unfold integral at hc ⊢
    simp_rw [intervalIntegral.integral_mul_const]
    rw [hc, zero_mul]
  rw [he, integral_add (by fun_prop) (by fun_prop), cross2, add_zero,
    integral_add (by fun_prop) (by fun_prop), le_add_iff_nonneg_right]
  exact intervalIntegral.integral_nonneg_of_forall zero_le_one fun t =>
    intervalIntegral.integral_nonneg_of_forall hL fun x => add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma radius_deriv (η t : ℝ) : HasDerivAt (radius η) (speed η t) t := by
  have h := (hasDerivAt_id t).sub_const (1 / 2)
  rw [show radius η = (fun x => radius η x) from rfl]
  unfold radius
  simpa [speed, id, Pi.add_def] using
    (h.cosh.const_mul ((1 + η / 2) / Real.cosh (1 / 2))).add
      (h.sinh.const_mul ((η / 2) / Real.sinh (1 / 2)))

private lemma speed_deriv (η t : ℝ) : HasDerivAt (speed η) (radius η t) t := by
  have h := (hasDerivAt_id t).sub_const (1 / 2)
  rw [show speed η = (fun x => speed η x) from rfl]
  unfold speed
  simpa [radius, id, Pi.add_def] using
    (h.sinh.const_mul ((1 + η / 2) / Real.cosh (1 / 2))).add
      (h.cosh.const_mul ((η / 2) / Real.sinh (1 / 2)))

private lemma component {b b' : ℝ → ℝ} (η : ℝ) (W : Perturbation)
    (hb : ∀ x, HasDerivAt b (b' x) x) (hbb : ∀ x, HasDerivAt b' (-b x) x)
    (hbp : b' period = b' 0) :
    integral period (fun z => (speed η z.1 * b z.2) ^ 2 + (radius η z.1 * b' z.2) ^ 2) ≤
      integral period (fun z => (speed η z.1 * b z.2 + W.time z) ^ 2 +
        (radius η z.1 * b' z.2 + W.angle z) ^ 2) := by
  have ca : Continuous (radius η) := continuous_iff_continuousAt.mpr fun t => (radius_deriv η t).continuousAt
  have ca' : Continuous (speed η) := continuous_iff_continuousAt.mpr fun t => (speed_deriv η t).continuousAt
  have cb : Continuous b := continuous_iff_continuousAt.mpr fun x => (hb x).continuousAt
  have cb' : Continuous b' := continuous_iff_continuousAt.mpr fun x => (hbb x).continuousAt
  exact energy (by unfold period; positivity) (by fun_prop) (by fun_prop)
    W.continuous_time W.continuous_angle
    (cross (radius_deriv η) (speed_deriv η) hb hbb W.continuous_val W.continuous_time
      W.continuous_angle W.time_deriv W.angle_deriv W.zero_initial W.zero_final W.periodic hbp)

end OMA.S_mo_148938

open OMA.S_mo_148938

theorem OMA.solution : type_of% @OMA.S_mo_148938.main := by
  let C := Real.cosh (1 / 2)
  have hC : 1 < C := Real.one_lt_cosh.mpr (by norm_num)
  have hCp : 0 < C := by linarith
  have hS : Real.sinh (1 / 2) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr (by norm_num))
  refine ⟨(1 - 1/C)/2, by have hh : 1 / C < (1 : ℝ) := (div_lt_iff₀ hCp).mpr (by simpa using hC); linarith, ?_⟩
  intro ε hε hδ
  have h0 : radius (ε/2) 0 = 1 := by
    unfold radius
    rw [show (0 : ℝ) - 1 / 2 = -(1 / 2) by ring, Real.cosh_neg, Real.sinh_neg]
    change ((1 + ε/2/2) / C) * C + _ = _
    rw [div_mul_cancel₀ _ (ne_of_gt hCp), mul_neg, div_mul_cancel₀ _ hS]
    ring
  have h1 : radius (ε/2) 1 = 1 + ε/2 := by
    unfold radius
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring]
    change ((1 + ε/2/2) / C) * C + _ = _
    rw [div_mul_cancel₀ _ (ne_of_gt hCp), div_mul_cancel₀ _ hS]
    ring
  refine ⟨ε/2, by positivity, h0, h1, ?_, ?_, ?_⟩
  · intro x
    have hh := Real.sin_sq_add_cos_sq x
    unfold distanceSq map
    simp only [h0, h1, one_mul]
    calc
      _ = (ε/2)^2 * (Real.sin x ^ 2 + Real.cos x ^ 2) := by ring
      _ < ε^2 := by rw [hh, mul_one]; nlinarith
  · intro U V
    have hc := component (ε/2) U Real.hasDerivAt_cos
      (fun x => (Real.hasDerivAt_sin x).neg) (by simp [period, Real.sin_two_pi])
    have hs := component (ε/2) V Real.hasDerivAt_sin
      Real.hasDerivAt_cos (by simp [period, Real.cos_two_pi])
    unfold dirichlet
    simp only [Pi.zero_apply, add_zero]
    simpa only [mul_neg, neg_mul] using add_le_add hc hs
  · intro x
    have hr : radius (ε/2) (1/2) = (1 + ε/2/2) / C := by
      simp [radius, C]
    have hl : ε < 1 - radius (ε/2) (1/2) := by
      have hm : 1 / C < 1 - 2 * ε := by linarith
      have hh := (div_lt_iff₀ hCp).mp hm
      have ht : ε / 2 / 2 < ε * C := by nlinarith [mul_pos hε (sub_pos.mpr hC)]
      rw [hr]
      have : (1 + ε/2/2)/C < 1 - ε := (div_lt_iff₀ hCp).mpr (by nlinarith)
      linarith
    have hrp : 0 ≤ radius (ε/2) (1/2) := by rw [hr]; positivity
    unfold distanceSq map
    simp only [h0, Real.cos_zero, Real.sin_zero, one_mul, mul_one, mul_zero]
    let r := radius (ε/2) (1/2)
    have hh := Real.sin_sq_add_cos_sq x
    have hdiff : 0 ≤ 2*r*(1-Real.cos x) := by
      exact mul_nonneg (mul_nonneg (by norm_num) hrp) (sub_nonneg.mpr (Real.cos_le_one x))
    change ε^2 < (r - Real.cos x)^2 + (0 - Real.sin x)^2
    have hrewrite : (r - Real.cos x)^2 + (0 - Real.sin x)^2 =
        (1-r)^2 + 2*r*(1-Real.cos x) := by nlinarith
    rw [hrewrite]
    have hp : 0 < (1-r-ε)*(1-r+ε) := mul_pos (by linarith) (by linarith)
    nlinarith
