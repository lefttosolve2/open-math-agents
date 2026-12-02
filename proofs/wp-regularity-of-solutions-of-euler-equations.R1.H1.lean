import OMAReductions.R_wp_regularity_of_solutions_of_euler_equations_R1

-- Step wp-regularity-of-solutions-of-euler-equations.R1.H1: hypothesis H1 of reduction wp-regularity-of-solutions-of-euler-equations.R1
-- Credit: @ryanchard
-- Scaling symmetry v(x,t) = M v'(x, M t), p(x,t) = M^2 p'(x, M t) reduces general data to data
-- with maximum speed 1 (the maximum exists by the decay hypothesis).

namespace OMA.EulerScaleRC

open OMA.S_wp_regularity_of_solutions_of_euler_equations
open MeasureTheory Set InnerProductSpace
open scoped ContDiff

lemma fd_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) (f : Vec → E)
    (x : Vec) : fderiv ℝ (fun y => c • f y) x = c • fderiv ℝ f x :=
  congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := f) c) x

lemma div_smul (c : ℝ) (u : Vec → Vec) (x : Vec) :
    divergence (fun y => c • u y) x = c * divergence u x := by
  unfold divergence
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (fun y => (c • u y) i) = fun y => c • (u y i) := by
    funext y
    simp
  rw [this, fd_smul]
  rfl

lemma grad_smul (c : ℝ) (f : Vec → ℝ) (x : Vec) :
    gradient (fun y => c * f y) x = c • gradient f x := by
  unfold gradient
  have := fd_smul c f x
  simp only [smul_eq_mul] at this
  rw [this]
  simp

lemma scale (c : ℝ) (hc : 0 < c) (u : Vec → Vec) (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ)
    (h : EulerGlobalSmoothSolution u v p) :
    EulerGlobalSmoothSolution (fun x => c • u x) (fun x t => c • v x (c * t))
      (fun x t => c ^ 2 * p x (c * t)) := by
  have hmaps : MapsTo (fun q : Vec × ℝ => (q.1, c * q.2)) (univ ×ˢ Ici 0) (univ ×ˢ Ici 0) := by
    intro q hq
    simp only [mem_prod, mem_univ, mem_Ici, true_and] at hq ⊢
    positivity
  have hg : ContDiff ℝ ∞ (fun q : Vec × ℝ => (q.1, c * q.2)) :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t ht
    have hct : 0 ≤ c * t := by positivity
    have hdiff : DifferentiableWithinAt ℝ (v x ·) (Ici 0) (c * t) := by
      have h1 : DifferentiableOn ℝ (Function.uncurry v) (univ ×ˢ Ici 0) :=
        h.velocity_smooth.differentiableOn (by simp)
      have h2 : DifferentiableWithinAt ℝ (fun s : ℝ => ((x, s) : Vec × ℝ)) (Ici 0) (c * t) :=
        (differentiableAt_const _).prodMk differentiableAt_id |>.differentiableWithinAt
      have h3 := (h1 _ (by simp [hct])).comp (c * t) h2 (by
        intro s hs
        simp only [mem_prod, mem_univ, true_and]
        exact hs)
      exact h3
    have hD : HasDerivWithinAt (fun s => c • v x (c * s))
        (c • (c • derivWithin (v x ·) (Ici 0) (c * t))) (Ici 0) t := by
      have hin : HasDerivWithinAt (fun s : ℝ => c * s) c (Ici 0) t := by
        simpa using (hasDerivWithinAt_id t (Ici 0)).const_mul c
      have := (hdiff.hasDerivWithinAt).scomp t hin (by
        intro s hs
        simp only [mem_Ici] at hs ⊢
        positivity)
      exact this.const_smul c
    rw [hD.derivWithin (uniqueDiffOn_Ici 0 t ht), fd_smul, grad_smul]
    have he := h.euler x (c * t) hct
    rw [ContinuousLinearMap.smul_apply, map_smul, smul_smul, smul_smul, ← smul_add, he]
    simp [pow_two]
  · intro x t ht
    rw [div_smul, h.div_free x (c * t) (by positivity), mul_zero]
  · intro x
    simp [h.initial_condition]
  · have : Function.uncurry (fun x t => c • v x (c * t))
        = (fun q => c • Function.uncurry v q) ∘ (fun q : Vec × ℝ => (q.1, c * q.2)) := by
      funext q
      rfl
    rw [this]
    exact (h.velocity_smooth.comp hg.contDiffOn hmaps).const_smul c
  · have : Function.uncurry (fun x t => c ^ 2 * p x (c * t))
        = (fun q => c ^ 2 * Function.uncurry p q) ∘ (fun q : Vec × ℝ => (q.1, c * q.2)) := by
      funext q
      rfl
    rw [this]
    exact contDiffOn_const.mul (h.pressure_smooth.comp hg.contDiffOn hmaps)
  · intro t ht
    have := (h.integrable (c * t) (by positivity)).const_mul c
    convert this using 2 with x
    rw [norm_smul, Real.norm_of_nonneg hc.le]
  · obtain ⟨E, hE⟩ := h.globally_bounded_energy
    refine ⟨c ^ 2 * E, fun t ht => ?_⟩
    have h1 : (∫ x : Vec, ‖c • v x (c * t)‖ ^ 2) = c ^ 2 * ∫ x : Vec, ‖v x (c * t)‖ ^ 2 := by
      rw [← integral_const_mul]
      congr 1
      funext x
      rw [norm_smul, Real.norm_of_nonneg hc.le, mul_pow]
    rw [h1]
    exact mul_lt_mul_of_pos_left (hE (c * t) (by positivity)) (by positivity)

lemma init_smul (c : ℝ) (u : Vec → Vec) (h : InitialVelocityConditionDecay u) :
    InitialVelocityConditionDecay (fun x => c • u x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [div_smul, h.div_free x, mul_zero]
  · exact h.smooth.const_smul c
  · intro m K
    obtain ⟨C, hC⟩ := h.decay m K
    refine ⟨‖c‖ * C, fun x => ?_⟩
    rw [iteratedFDeriv_const_smul_apply' (h.smooth.contDiffAt.of_le (by exact_mod_cast le_top)),
      norm_smul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

theorem bridge :
    (∀ u₀ : Vec → Vec, InitialVelocityConditionDecay u₀ →
      (∀ x : Vec, ‖u₀ x‖ ≤ 1) → (∃ x : Vec, ‖u₀ x‖ = 1) →
      ∃ (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ), EulerGlobalSmoothSolution u₀ v p) →
    (∀ u₀ : Vec → Vec, InitialVelocityConditionDecay u₀ →
      ∃ (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ), EulerGlobalSmoothSolution u₀ v p) := by
  intro h1 u₀ hu
  by_cases hz : ∀ x, u₀ x = 0
  · refine ⟨fun _ _ => 0, fun _ _ => 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x t ht
      simp [gradient]
    · intro x t ht
      simp [divergence]
    · intro x
      simp [hz x]
    · exact contDiffOn_const
    · exact contDiffOn_const
    · intro t ht
      simpa using (MemLp.zero : MemLp (0 : Vec → ℝ) 2 (volume : Measure Vec))
    · exact ⟨1, fun t ht => by simp⟩
  push Not at hz
  obtain ⟨x0, hx0⟩ := hz
  have ha : 0 < ‖u₀ x0‖ := norm_pos_iff.mpr hx0
  obtain ⟨C, hC⟩ := hu.decay 0 1
  simp only [norm_iteratedFDeriv_zero, Real.rpow_one] at hC
  have hCpos : 0 < C := by
    have := hC x0
    have h2 : 0 < 1 + ‖x0‖ := by positivity
    by_contra hneg
    push Not at hneg
    have : C / (1 + ‖x0‖) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg h2.le
    linarith
  set R := C / ‖u₀ x0‖ with hR
  have hcont : Continuous fun x => ‖u₀ x‖ := hu.smooth.continuous.norm
  obtain ⟨xm, _, hxm⟩ := (isCompact_closedBall (0 : Vec) R).exists_isMaxOn
    ⟨x0, by
      rw [Metric.mem_closedBall, dist_zero_right, hR, le_div_iff₀ ha]
      have h2 : 0 < 1 + ‖x0‖ := by positivity
      have := hC x0
      rw [le_div_iff₀ h2] at this
      nlinarith [norm_nonneg x0]⟩ hcont.continuousOn
  have hx0m : ‖u₀ x0‖ ≤ ‖u₀ xm‖ := hxm (by
      rw [Metric.mem_closedBall, dist_zero_right, hR, le_div_iff₀ ha]
      have h2 : 0 < 1 + ‖x0‖ := by positivity
      have := hC x0
      rw [le_div_iff₀ h2] at this
      nlinarith [norm_nonneg x0])
  have hmax : ∀ x, ‖u₀ x‖ ≤ ‖u₀ xm‖ := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (0 : Vec) R
    · exact hxm hx
    · rw [Metric.mem_closedBall, dist_zero_right, not_le, hR, div_lt_iff₀ ha] at hx
      have h2 : 0 < 1 + ‖x‖ := by positivity
      have := hC x
      rw [le_div_iff₀ h2] at this
      nlinarith [norm_nonneg (u₀ x)]
  set M := ‖u₀ xm‖ with hM
  have hMpos : 0 < M := lt_of_lt_of_le ha hx0m
  obtain ⟨v, p, hvp⟩ := h1 (fun x => M⁻¹ • u₀ x) (init_smul _ _ hu)
    (fun x => by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hMpos.le]
      rw [inv_mul_le_iff₀ hMpos, mul_one]
      exact hmax x)
    ⟨xm, by rw [norm_smul, norm_inv, Real.norm_of_nonneg hMpos.le, ← hM, inv_mul_cancel₀ hMpos.ne']⟩
  have hs := scale M hMpos _ v p hvp
  have heq : (fun x => M • (M⁻¹ • u₀ x)) = u₀ := by
    funext x
    rw [smul_smul, mul_inv_cancel₀ hMpos.ne', one_smul]
  rw [heq] at hs
  exact ⟨_, _, hs⟩

end OMA.EulerScaleRC

theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_euler_equations_R1.H1 :=
  OMA.EulerScaleRC.bridge
