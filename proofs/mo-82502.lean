import OMAStatements.S_mo_82502
import Mathlib

-- Problem: mo-82502
-- Upstream: https://mathoverflow.net/questions/82502
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_82502

open OMA.S_mo_82502

private theorem rad_pos (t : ℝ) : 0 < rad t := by
  unfold rad
  exact Real.sqrt_pos.2 (by positivity)

private theorem rad_sq (t : ℝ) : rad t ^ 2 = 1 + t ^ 2 := by
  unfold rad
  exact Real.sq_sqrt (by positivity)

private theorem add_rad_pos (t : ℝ) : 0 < t + rad t := by
  by_contra! h
  have hle : rad t ≤ -t := by linarith
  have hs := mul_self_le_mul_self (rad_pos t).le hle
  nlinarith only [hs, rad_sq t]

private theorem deriv_rad (t : ℝ) : HasDerivAt rad (t / rad t) t := by
  have hp : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_id t).pow 2).const_add 1
  have h := hp.sqrt (ne_of_gt (show 0 < 1 + t ^ 2 by positivity))
  change HasDerivAt rad ((2 * t) / (2 * rad t)) t at h
  convert h using 1
  field_simp [(rad_pos t).ne']

private theorem deriv_ash (t : ℝ) : HasDerivAt ash (1 / rad t) t := by
  have h := ((hasDerivAt_id t).add (deriv_rad t)).log (add_rad_pos t).ne'
  change HasDerivAt ash ((1 + t / rad t) / (t + rad t)) t at h
  convert h using 1
  field_simp [(rad_pos t).ne', (add_rad_pos t).ne']
  ring

private theorem deriv_f (t : ℝ) : HasDerivAt f (ash t) t := by
  have h := ((hasDerivAt_id t).mul (deriv_ash t)).sub (deriv_rad t)
  change HasDerivAt f (1 * ash t + t * (1 / rad t) - t / rad t) t at h
  simpa only [one_mul, mul_one_div, add_sub_cancel_right] using h

private theorem deriv_g (t : ℝ) : HasDerivAt g (rad t) t := by
  have h := (((hasDerivAt_id t).mul (deriv_rad t)).add (deriv_ash t)).div_const 2
  change HasDerivAt g ((1 * rad t + t * (t / rad t) + 1 / rad t) / 2) t at h
  convert h using 1
  field_simp [(rad_pos t).ne']
  nlinarith only [rad_sq t]

private theorem deriv_affine (c b t : ℝ) :
    HasDerivAt (fun u => b + c * u) c t := by
  simpa using ((hasDerivAt_id t).const_mul c).const_add b

private theorem deriv_vel (r s c b t : ℝ) (hc : c ≠ 0) :
    HasDerivAt (vel r s c b) (acc r s c b t) t := by
  have ha := ((deriv_ash (b + c * t)).comp t (deriv_affine c b t)).const_mul r
  have hr := ((deriv_rad (b + c * t)).comp t (deriv_affine c b t)).const_mul s
  have h : HasDerivAt (vel r s c b)
      ((r * (1 / rad (b + c * t) * c) + s * ((b + c * t) / rad (b + c * t) * c)) / c) t :=
    (ha.add hr).div_const c
  convert h using 1
  unfold acc
  field_simp [hc, (rad_pos (b + c * t)).ne']

private theorem deriv_pos (r s c b t : ℝ) (hc : c ≠ 0) :
    HasDerivAt (pos r s c b) (vel r s c b t) t := by
  have hf := ((deriv_f (b + c * t)).comp t (deriv_affine c b t)).const_mul r
  have hg := ((deriv_g (b + c * t)).comp t (deriv_affine c b t)).const_mul s
  have h : HasDerivAt (pos r s c b)
      ((r * (ash (b + c * t) * c) + s * (rad (b + c * t) * c)) / c ^ 2) t :=
    (hf.add hg).div_const (c ^ 2)
  convert h using 1
  unfold vel
  field_simp [hc]

private theorem eq_on_interval {F G D : ℝ → ℝ} {a b : ℝ}
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (D t) t)
    (hG : ∀ t ∈ Set.Icc a b, HasDerivAt G (D t) t)
    (h₀ : F a = G a) : ∀ t ∈ Set.Icc a b, F t = G t :=
  eq_of_has_deriv_right_eq
    (fun t ht => (hF t (Set.mem_Icc_of_Ico ht)).hasDerivWithinAt)
    (fun t ht => (hG t (Set.mem_Icc_of_Ico ht)).hasDerivWithinAt)
    (fun t ht => (hF t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hG t ht).continuousAt.continuousWithinAt)
    h₀

end OMA.Aux_mo_82502

theorem OMA.solution : type_of% @OMA.S_mo_82502.main := by
  intro r s c b T x₀ v₀ x₁ v₁ hc hT
  let V (t : ℝ) := v₀ + OMA.S_mo_82502.vel r s c b t - OMA.S_mo_82502.vel r s c b 0
  let X (t : ℝ) :=
    x₀ + (v₀ - OMA.S_mo_82502.vel r s c b 0) * t + OMA.S_mo_82502.pos r s c b t - OMA.S_mo_82502.pos r s c b 0
  change OMA.S_mo_82502.Reach r s c b T x₀ v₀ x₁ v₁ ↔ v₁ = V T ∧ x₁ = X T
  have hV₀ : V 0 = v₀ := by simp [V]
  have hX₀ : X 0 = x₀ := by simp [X]
  have hV (t : ℝ) : HasDerivAt V (OMA.S_mo_82502.acc r s c b t) t :=
    ((OMA.Aux_mo_82502.deriv_vel r s c b t hc.ne').const_add v₀).sub_const _
  have hX (t : ℝ) : HasDerivAt X (V t) t := by
    have hl := ((hasDerivAt_id t).const_mul (v₀ - OMA.S_mo_82502.vel r s c b 0)).const_add x₀
    have h : HasDerivAt X ((v₀ - OMA.S_mo_82502.vel r s c b 0) * 1 + OMA.S_mo_82502.vel r s c b t) t :=
      (hl.add (OMA.Aux_mo_82502.deriv_pos r s c b t hc.ne')).sub_const (OMA.S_mo_82502.pos r s c b 0)
    convert h using 1
    unfold V
    ring
  constructor
  · rintro ⟨x, v, hx₀, hv₀, hx₁, hv₁, hd⟩
    have hv := OMA.Aux_mo_82502.eq_on_interval (fun t ht => (hd t ht).2) (fun t _ => hV t)
      (hv₀.trans hV₀.symm)
    have hx := OMA.Aux_mo_82502.eq_on_interval (fun t ht => (hd t ht).1)
      (fun t ht => (hv t ht).symm ▸ hX t) (hx₀.trans hX₀.symm)
    have hmem : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
    exact ⟨hv₁.symm.trans (hv T hmem), hx₁.symm.trans (hx T hmem)⟩
  · rintro ⟨hv₁, hx₁⟩
    exact ⟨X, V, hX₀, hV₀, hx₁.symm, hv₁.symm, fun t _ => ⟨hX t, hV t⟩⟩
