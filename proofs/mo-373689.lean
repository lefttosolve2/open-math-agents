import OMAStatements.S_mo_373689

namespace OMA.X_mo_373689

open Set MeasureTheory

lemma derivative_square_bound {f : ℝ → ℝ} (hd : Differentiable ℝ f)
    (hc : Continuous (deriv f)) {a b : ℝ} (hab : a ≤ b) :
    (f b - f a)^2 ≤ (b-a) * (∫ t in a..b, (deriv f t)^2) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  let d := f b - f a
  let q := d / (b-a)
  let E := ∫ t in a..b, (deriv f t)^2
  have hderiv : (∫ t in a..b, deriv f t) = d :=
    intervalIntegral.integral_deriv_eq_sub (fun x hx => hd x) (hc.intervalIntegrable a b)
  have hi : (∫ t in a..b, (deriv f t-q)^2) = E - 2*q*d + (b-a)*q^2 := by
    calc
      _ = ∫ t in a..b, ((deriv f t)^2 - (2*q)*deriv f t + q^2) := by
        apply intervalIntegral.integral_congr
        intro t ht
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
          intervalIntegral.integral_const_mul, hderiv, intervalIntegral.integral_const]
        · rfl
        · exact (hc.pow 2).intervalIntegrable a b
        · exact (continuous_const.mul hc).intervalIntegrable a b
        · exact ((hc.pow 2).sub (continuous_const.mul hc)).intervalIntegrable a b
        · exact continuous_const.intervalIntegrable a b
  have hnonneg : 0 ≤ ∫ t in a..b, (deriv f t-q)^2 :=
    intervalIntegral.integral_nonneg_of_forall hab.le (fun t => sq_nonneg _)
  have hq : (b-a)*q = d := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
  have ht : (b-a)*(E - 2*q*d + (b-a)*q^2) = (b-a)*E-d^2 := by
    calc
      _ = (b-a)*E - 2*((b-a)*q)*d + ((b-a)*q)^2 := by ring
      _ = _ := by rw [hq]; ring
  have H := mul_nonneg (sub_nonneg.mpr hab.le) hnonneg
  rw [hi, ht] at H
  exact sub_nonneg.mp H

lemma circle_bound (ℓ : ℝ) (hℓ : 0 < ℓ) (f : ℝ → ℝ)
    (hsm : ContDiff ℝ (⊤ : ℕ∞) f) (hper : Function.Periodic f ℓ) (x : ℝ) :
    (f x)^2 ≤ (ℓ/2+2/ℓ) * ∫ t in (0 : ℝ)..ℓ, ((f t)^2 + (deriv f t)^2) := by
  have hd : Differentiable ℝ f := hsm.differentiable (by simp)
  have hdc : Continuous (deriv f) := hsm.continuous_deriv (by simp)
  have hdf : Function.Periodic (deriv f) ℓ := by
    intro t
    have hfun : (fun u => f (u+ℓ)) = f := funext hper
    have h := congrArg (fun g : ℝ → ℝ => deriv g t) hfun
    rwa [deriv_comp_add_const] at h
  let a := x-ℓ/2
  let b := a+ℓ
  have hab : a ≤ b := by dsimp only [b]; linarith
  let E := ∫ t in (0:ℝ)..ℓ, (f t)^2
  let D := ∫ t in (0:ℝ)..ℓ, (deriv f t)^2
  have hE : (∫ t in a..b, (f t)^2) = E := by
    have h : Function.Periodic (fun t => (f t)^2) ℓ := fun t => congrArg (fun z : ℝ => z^2) (hper t)
    simpa [b, E] using h.intervalIntegral_add_eq a 0
  have hD : (∫ t in a..b, (deriv f t)^2) = D := by
    have h : Function.Periodic (fun t => (deriv f t)^2) ℓ := fun t => congrArg (fun z : ℝ => z^2) (hdf t)
    simpa [b, D] using h.intervalIntegral_add_eq a 0
  have hEpos : 0 ≤ E :=
    intervalIntegral.integral_nonneg_of_forall hℓ.le (fun t => sq_nonneg _)
  have hDpos : 0 ≤ D :=
    intervalIntegral.integral_nonneg_of_forall hℓ.le (fun t => sq_nonneg _)
  have hs : Continuous (fun t => (f t)^2) := hsm.continuous.pow 2
  have hds : Continuous (fun t => (deriv f t)^2) := hdc.pow 2
  obtain ⟨y, hy, hymin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hab) hs.continuousOn
  have hmin : ℓ * (f y)^2 ≤ E := by
    have hm := intervalIntegral.integral_mono_on hab
      (continuous_const.intervalIntegrable (μ := volume) a b)
      (hs.intervalIntegrable a b) (fun t ht => hymin ht)
    rw [intervalIntegral.integral_const, hE, smul_eq_mul] at hm
    simpa [b] using hm
  have hvar : (f x - f y)^2 ≤ (ℓ/2)*D := by
    have hsub {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
        (∫ t in u..v, (deriv f t)^2) ≤ D := by
      rw [← hD]
      exact intervalIntegral.integral_mono_interval hu huv hv
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hds.intervalIntegrable a b)
    have hlx : a ≤ x := by dsimp only [a]; linarith
    have hxb : x ≤ b := by dsimp only [b, a]; linarith
    rcases le_total y x with hyx | hxy
    · have hm : x-y ≤ ℓ/2 := by
        have hya := hy.1
        dsimp only [a] at hya
        linarith
      calc
        _ ≤ (x-y) * ∫ t in y..x, (deriv f t)^2 := derivative_square_bound hd hdc hyx
        _ ≤ (x-y)*D := mul_le_mul_of_nonneg_left (hsub hy.1 hyx hxb) (sub_nonneg.mpr hyx)
        _ ≤ _ := mul_le_mul_of_nonneg_right hm hDpos
    · have hm : y-x ≤ ℓ/2 := by
        have hyb := hy.2
        dsimp only [b,a] at hyb
        linarith
      calc
        _ = (f y-f x)^2 := by ring
        _ ≤ (y-x) * ∫ t in x..y, (deriv f t)^2 := derivative_square_bound hd hdc hxy
        _ ≤ (y-x)*D := mul_le_mul_of_nonneg_left (hsub hlx hxy hy.2) (sub_nonneg.mpr hxy)
        _ ≤ _ := mul_le_mul_of_nonneg_right hm hDpos
  have hv : (2/ℓ)*(f x-f y)^2 ≤ D := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hℓ).mpr
    linarith
  have hsplit :
      (f x)^2 ≤ (ℓ/2+1/ℓ)*(ℓ*(f y)^2+(2/ℓ)*(f x-f y)^2) := by
    have hdiff : (ℓ/2+1/ℓ)*(ℓ*(f y)^2+(2/ℓ)*(f x-f y)^2) - (f x)^2 =
        (ℓ*f y-2/ℓ*(f x-f y))^2/2 := by
      field_simp
      ring
    have nonneg : 0 ≤ (ℓ*f y-2/ℓ*(f x-f y))^2/2 := by positivity
    rw [← hdiff] at nonneg
    exact sub_nonneg.mp nonneg
  rw [intervalIntegral.integral_add (hs.intervalIntegrable 0 ℓ) (hds.intervalIntegrable 0 ℓ)]
  change (f x)^2 ≤ (ℓ/2+2/ℓ)*(E+D)
  calc
    _ ≤ (ℓ/2+1/ℓ)*(ℓ*(f y)^2+(2/ℓ)*(f x-f y)^2) := hsplit
    _ ≤ (ℓ/2+1/ℓ)*(E+D) := by gcongr
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (add_nonneg hEpos hDpos)
      have hpos : 0 < 1/ℓ := by positivity
      linarith [show 2/ℓ = 2*(1/ℓ) by ring]

end OMA.X_mo_373689

theorem OMA.solution : type_of% @OMA.S_mo_373689.main := by
  intro ℓ hℓ f hsm hper x
  exact OMA.X_mo_373689.circle_bound ℓ hℓ f hsm hper x
