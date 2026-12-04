import OMAStatements.S_mo_368318

namespace OMA.X_mo_368318
open Filter MeasureTheory
open scoped ENNReal Topology

private theorem bilinear_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E →L[ℝ] ℝ) (T : E →L[ℝ] E)
    {u v : ℕ → E} {u₀ v₀ : E} (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n => P (v n) (T (u n))) atTop (𝓝 (P v₀ (T u₀))) := by
  have ht : Tendsto (fun n => T (u n)) atTop (𝓝 (T u₀)) :=
    (T.continuous.tendsto u₀).comp hu
  exact (P.continuous₂.tendsto (v₀,T u₀)).comp (hv.prodMk_nhds ht)

set_option maxHeartbeats 400000 in
private theorem weighted_limit {X : Type} [MeasurableSpace X] (μ : Measure X) (w : X → ℝ)
    (hw : AEStronglyMeasurable w μ) (hbound : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖w x‖ ≤ C)
    (u v : ℕ → Lp ℝ 2 μ) (u₀ v₀ : Lp ℝ 2 μ)
    (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n => ∫ x, v n x * w x * u n x ∂μ) atTop
      (𝓝 (∫ x, v₀ x * w x * u₀ x ∂μ)) := by
  obtain ⟨C,hC⟩ := hbound
  let hwLp := memLp_top_of_bound hw C hC
  let wLp := hwLp.toLp w
  let B := ContinuousLinearMap.mul ℝ ℝ
  let T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := B.holderL μ ∞ 2 2 wLp
  let P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ →L[ℝ] ℝ := B.lpPairing μ 2 2
  have hpair (f g : Lp ℝ 2 μ) :
      P f (T g) = ∫ x, f x * w x * g x ∂μ := by
    rw [show P f (T g) = ∫ x, B (f x) (T g x) ∂μ from
      ContinuousLinearMap.lpPairing_eq_integral B f (T g)]
    apply integral_congr_ae
    have hT : T g =ᵐ[μ] fun x => B (wLp x) (g x) := B.coeFn_holder wLp g
    filter_upwards [hwLp.coeFn_toLp, hT] with x h₁ h₂
    change wLp x = w x at h₁
    change (T g) x = wLp x * g x at h₂
    change f x * (T g) x = f x * w x * g x
    rw [h₂, h₁, mul_assoc]
  have h := bilinear_limit (E := Lp ℝ 2 μ) P T hu hv
  rw [← hpair v₀ u₀]
  exact h.congr' (Eventually.of_forall (fun n => hpair (v n) (u n)))

private noncomputable def G (x : ℝ) : ℝ := Real.exp (-(x^2))
private noncomputable def Gd (x : ℝ) : ℝ := -2*x*G x
private noncomputable def weightedG (x : ℝ) : ℝ := Real.exp x * G x^2
private noncomputable def amp (n : ℕ) : ℝ := Real.exp (-(n : ℝ)/2)
private noncomputable def pulse (n : ℕ) (x : ℝ) : ℝ := amp n * G (x-n)

private theorem G_sq (x : ℝ) : G x^2 = Real.exp (-2*x^2) := by
  rw [G, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem amp_sq (n : ℕ) : amp n^2 = Real.exp (-(n:ℝ)) := by
  rw [amp, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem pulse_sq (n : ℕ) (x : ℝ) :
    (pulse n x)^2 = Real.exp (-(n:ℝ)) * G (x-n)^2 := by
  rw [pulse, mul_pow, amp_sq]

private theorem pulse_deriv (n : ℕ) (x : ℝ) :
    deriv (pulse n) x = amp n * Gd (x-n) := by
  have h := (((hasDerivAt_id x).sub_const (n : ℝ)).pow 2).neg.exp.const_mul (amp n)
  change HasDerivAt (pulse n)
    (amp n * (Real.exp (-((x-(n:ℝ))^2)) * -(2*(x-(n:ℝ))^(1:ℕ)*1))) x at h
  refine h.deriv.trans ?_
  simp only [Gd, G, pow_one, mul_one]
  ring

private theorem pulse_deriv_sq (n : ℕ) (x : ℝ) :
    (deriv (pulse n) x)^2 = Real.exp (-(n:ℝ)) * Gd (x-n)^2 := by
  rw [pulse_deriv, mul_pow, amp_sq]

private theorem weighted_pulse (n : ℕ) (x : ℝ) :
    Real.exp x * (pulse n x)^2 = weightedG (x-n) := by
  rw [pulse_sq, ← mul_assoc, ← Real.exp_add, weightedG, sub_eq_add_neg]

private theorem Gsq_integrable : Integrable (fun x => (G x)^2) := by
  simpa only [G_sq] using integrable_exp_neg_mul_sq (b := 2) (by norm_num)

private theorem Gdsq_integrable : Integrable (fun x => (Gd x)^2) := by
  have hg : Integrable (fun x : ℝ => x^2 * Real.exp (-2*x^2)) := by
    simpa only [Real.rpow_two] using
      integrable_rpow_mul_exp_neg_mul_sq (b := 2) (by norm_num) (s := 2) (by norm_num)
  apply (hg.const_mul 4).congr
  filter_upwards with x
  change 4*(x^2*Real.exp (-2*x^2)) = (Gd x)^2
  rw [Gd, mul_pow, G_sq]
  ring

private theorem weightedG_square (x : ℝ) :
    weightedG x = Real.exp (1/8) * Real.exp (-2*(x - 1/4)^2) := by
  rw [weightedG, G_sq, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private theorem weightedG_integrable : Integrable weightedG := by
  have h := (integrable_exp_neg_mul_sq (b := 2) (by norm_num)).comp_sub_right (1/4)
  rw [show weightedG = _ from funext weightedG_square]
  exact h.const_mul (Real.exp (1/8))

private theorem weightedG_positive : 0 < ∫ x, weightedG x := by
  simp_rw [weightedG_square]
  rw [integral_const_mul, integral_sub_right_eq_self (fun z : ℝ => Real.exp (-2*z^2)) (1/4), integral_gaussian]
  positivity

private theorem pulse_smooth (n : ℕ) : ContDiff ℝ ⊤ (pulse n) := by
  unfold pulse G
  fun_prop

private theorem pulse_integrable (n : ℕ) :
      Integrable (fun x => (pulse n x)^2) ∧
        Integrable (fun x => (deriv (pulse n) x)^2) ∧
        Integrable (fun x => Real.exp x * (pulse n x)^2) := by
  refine ⟨?_,?_,?_⟩
  · simpa only [pulse_sq] using (Gsq_integrable.comp_sub_right (n:ℝ)).const_mul _
  · simpa only [pulse_deriv_sq] using (Gdsq_integrable.comp_sub_right (n:ℝ)).const_mul _
  · simpa only [weighted_pulse] using weightedG_integrable.comp_sub_right (n:ℝ)

private theorem decay_integral (f : ℝ → ℝ) :
    Tendsto (fun n : ℕ => ∫ x, Real.exp (-(n : ℝ)) * f (x-n)) atTop (𝓝 0) := by
  simp_rw [integral_const_mul, integral_sub_right_eq_self]
  have h : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  simpa only [zero_mul] using h.mul_const (∫ x, f x)

private theorem witness :
    ∃ u : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ⊤ (u n)) ∧
      (∀ n, Integrable (fun x => (u n x)^2) ∧
        Integrable (fun x => (deriv (u n) x)^2) ∧
        Integrable (fun x => Real.exp x * (u n x)^2)) ∧
      Tendsto (fun n => ∫ x, (u n x)^2) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x, (deriv (u n) x)^2) atTop (𝓝 0) ∧
      ∃ c > 0, ∀ n, (∫ _t : ℝ in Set.Icc 0 1, ∫ x, Real.exp x * (u n x)^2) = c := by
  refine ⟨pulse,pulse_smooth,pulse_integrable,?_,?_,∫ x, weightedG x,weightedG_positive,?_⟩
  · simpa only [pulse_sq] using decay_integral (fun x => (G x)^2)
  · simpa only [pulse_deriv_sq] using decay_integral (fun x => (Gd x)^2)
  · intro n
    simp_rw [weighted_pulse, integral_sub_right_eq_self]
    rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num

end OMA.X_mo_368318

open OMA.X_mo_368318 in
theorem OMA.solution : type_of% @OMA.S_mo_368318.main := by
  exact ⟨@weighted_limit,witness⟩
