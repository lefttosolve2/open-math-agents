import OMAReductions.R_wp_regularity_of_solutions_of_euler_equations_R1

-- Step wp-regularity-of-solutions-of-euler-equations.R1.H1: hypothesis H1 of reduction wp-regularity-of-solutions-of-euler-equations.R1
-- Credit: @a5sl

open OMA.S_wp_regularity_of_solutions_of_euler_equations MeasureTheory Set InnerProductSpace
open scoped ContDiff

private lemma zero_solution (u₀ : Vec → Vec) (hu₀ : ∀ x : Vec, u₀ x = 0) :
    EulerGlobalSmoothSolution u₀ (fun _ _ => 0) (fun _ _ => 0) := by
  refine
    { euler := fun x t _ => ?_
      div_free := fun x t _ => ?_
      initial_condition := fun x => (hu₀ x).symm
      velocity_smooth := contDiffOn_const
      pressure_smooth := contDiffOn_const
      integrable := fun t _ => by simp
      globally_bounded_energy := ⟨1, fun t _ => by simp⟩ }
  · simp [derivWithin_fun_const, gradient_fun_const]
  · simp [divergence]

private lemma exists_max_norm {u₀ : Vec → Vec} (hu₀ : InitialVelocityConditionDecay u₀)
    {x₀ : Vec} (hx₀ : u₀ x₀ ≠ 0) :
    ∃ x_max : Vec, 0 < ‖u₀ x_max‖ ∧ ∀ x : Vec, ‖u₀ x‖ ≤ ‖u₀ x_max‖ := by
  have hm : 0 < ‖u₀ x₀‖ := norm_pos_iff.mpr hx₀
  obtain ⟨C, hC⟩ := hu₀.decay 0 1
  have hC_bound : ∀ x : Vec, ‖u₀ x‖ ≤ |C| / (1 + ‖x‖) := by
    intro x
    have hx := hC x
    rw [norm_iteratedFDeriv_zero, Real.rpow_one] at hx
    exact hx.trans (div_le_div_of_nonneg_right (le_abs_self C) (by positivity))
  let R : ℝ := max ‖x₀‖ (|C| / ‖u₀ x₀‖ + 1)
  have hx₀_mem : x₀ ∈ Metric.closedBall (0 : Vec) R := by
    simp only [Metric.mem_closedBall, dist_zero_right, R]
    exact le_max_left _ _
  have hne : (Metric.closedBall (0 : Vec) R).Nonempty := ⟨x₀, hx₀_mem⟩
  have hcomp : IsCompact (Metric.closedBall (0 : Vec) R) := isCompact_closedBall 0 R
  have hcont : ContinuousOn (fun x : Vec => ‖u₀ x‖) (Metric.closedBall (0 : Vec) R) :=
    hu₀.smooth.continuous.norm.continuousOn
  obtain ⟨x_max, _, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  have hm_le : ‖u₀ x₀‖ ≤ ‖u₀ x_max‖ := hmax hx₀_mem
  refine ⟨x_max, lt_of_lt_of_le hm hm_le, fun x => ?_⟩
  by_cases hxR : x ∈ Metric.closedBall (0 : Vec) R
  · exact hmax hxR
  · simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hxR
    have hR2 : |C| / ‖u₀ x₀‖ + 1 ≤ R := le_max_right _ _
    have hden : |C| / ‖u₀ x₀‖ < 1 + ‖x‖ := by linarith
    have hlt : |C| / (1 + ‖x‖) ≤ ‖u₀ x₀‖ := by
      rw [div_le_iff₀ (by positivity : 0 < 1 + ‖x‖)]
      have hdiv := (div_lt_iff₀ hm).mp hden
      linarith
    exact (hC_bound x).trans (hlt.trans hm_le)

private lemma initial_decay_const_smul {u₀ : Vec → Vec} (hu₀ : InitialVelocityConditionDecay u₀)
    (a : ℝ) : InitialVelocityConditionDecay (fun x => a • u₀ x) := by
  refine
    { div_free := fun x => ?_
      smooth := hu₀.smooth.const_smul a
      decay := fun m K => ?_ }
  · have hd : DifferentiableAt ℝ u₀ x := (hu₀.smooth.differentiable (by simp)).differentiableAt
    have hcoord : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => u₀ y i) x := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hd
    have hdiv := hu₀.div_free x
    simp only [divergence] at hdiv ⊢
    have hsum :
        (∑ i : Fin 3, fderiv ℝ (fun y => (a • u₀ y) i) x (EuclideanSpace.single i 1)) =
        a * ∑ i : Fin 3, fderiv ℝ (fun y => u₀ y i) x (EuclideanSpace.single i 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfun : (fun y => (a • u₀ y) i) = fun y => a * u₀ y i := by
        ext y
        simp
      rw [hfun, fderiv_const_mul (hcoord i) a, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul]
    rw [hsum, hdiv, mul_zero]
  · obtain ⟨C, hC⟩ := hu₀.decay m K
    refine ⟨|a| * max C 0, fun x => ?_⟩
    have hle_top : (m : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have hcd : ContDiffAt ℝ m u₀ x := (hu₀.smooth.of_le hle_top).contDiffAt
    have hsm := iteratedFDeriv_const_smul_apply' (a := a) hcd
    change ‖iteratedFDeriv ℝ m (fun y => a • u₀ y) x‖ ≤ _
    rw [hsm, norm_smul, Real.norm_eq_abs]
    have hx := (hC x).trans (div_le_div_of_nonneg_right (le_max_left C 0) (by positivity))
    calc
      |a| * ‖iteratedFDeriv ℝ m u₀ x‖ ≤ |a| * (max C 0 / (1 + ‖x‖) ^ K) :=
        mul_le_mul_of_nonneg_left hx (abs_nonneg a)
      _ = (|a| * max C 0) / (1 + ‖x‖) ^ K := by ring

private lemma rescaled_solution {u₀ w₀ : Vec → Vec} {w : Vec → ℝ → Vec} {q : Vec → ℝ → ℝ}
    {c : ℝ} (hc : 0 < c) (hw₀ : ∀ x, w₀ x = c⁻¹ • u₀ x)
    (hw : EulerGlobalSmoothSolution w₀ w q) :
    EulerGlobalSmoothSolution u₀ (fun x t => c • w x (c * t)) (fun x t => c ^ 2 * q x (c * t)) := by
  have hmaps : MapsTo (fun p : Vec × ℝ => (p.1, c * p.2)) (univ ×ˢ Ici 0) (univ ×ˢ Ici 0) :=
    fun p hp => ⟨trivial, mul_nonneg hc.le hp.2⟩
  have hmap_smooth : ContDiff ℝ ∞ (fun p : Vec × ℝ => (p.1, c * p.2)) :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  have hvel : ContDiffOn ℝ ∞ (fun p : Vec × ℝ => c • Function.uncurry w (p.1, c * p.2))
      (univ ×ˢ Ici 0) :=
    (hw.velocity_smooth.comp hmap_smooth.contDiffOn hmaps).const_smul c
  have hpress : ContDiffOn ℝ ∞ (fun p : Vec × ℝ => c ^ 2 * Function.uncurry q (p.1, c * p.2))
      (univ ×ˢ Ici 0) := by
    have hq := (hw.pressure_smooth.comp hmap_smooth.contDiffOn hmaps).const_smul (c ^ 2)
    simpa [smul_eq_mul] using hq
  have htime_diff : ∀ x : Vec, ∀ s ∈ Ici (0 : ℝ),
      DifferentiableWithinAt ℝ (fun τ : ℝ => w x τ) (Ici 0) s := fun x s hs =>
    ((hw.velocity_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun τ hτ => ⟨trivial, hτ⟩)).differentiableOn (by simp)) s hs
  have hspace_w : ∀ x : Vec, ∀ s ≥ (0 : ℝ), DifferentiableAt ℝ (fun y : Vec => w y s) x := by
    intro x s hs
    have hc_space : ContDiff ℝ ∞ (fun y : Vec => w y s) :=
      hw.velocity_smooth.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun y => ⟨trivial, hs⟩)
    exact (hc_space.differentiable (by simp)).differentiableAt
  have hspace_q : ∀ x : Vec, ∀ s ≥ (0 : ℝ), DifferentiableAt ℝ (fun y : Vec => q y s) x := by
    intro x s hs
    have hc_space : ContDiff ℝ ∞ (fun y : Vec => q y s) :=
      hw.pressure_smooth.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun y => ⟨trivial, hs⟩)
    exact (hc_space.differentiable (by simp)).differentiableAt
  refine
    { euler := fun x t ht => ?_
      div_free := fun x t ht => ?_
      initial_condition := fun x => ?_
      velocity_smooth := hvel
      pressure_smooth := hpress
      integrable := fun t ht => ?_
      globally_bounded_energy := ?_ }
  · have hs0 : 0 ≤ c * t := mul_nonneg hc.le ht
    have hdt : HasDerivWithinAt (fun τ : ℝ => c • w x (c * τ))
        (c ^ 2 • derivWithin (w x ·) (Ici 0) (c * t)) (Ici 0) t := by
      have h1 : HasDerivWithinAt (fun τ : ℝ => w x (c * τ))
          (c • derivWithin (w x ·) (Ici 0) (c * t)) (Ici 0) t :=
        (htime_diff x (c * t) hs0).hasDerivWithinAt.scomp t
          (((hasDerivAt_id t).const_mul c).hasDerivWithinAt.congr_deriv (by simp))
          (fun τ hτ => mul_nonneg hc.le hτ)
      have h2 : HasDerivWithinAt (fun τ : ℝ => c • w x (c * τ))
          (c • (c • derivWithin (w x ·) (Ici 0) (c * t))) (Ici 0) t :=
        h1.const_smul c
      simpa [smul_smul, pow_two] using h2
    have hdt_eq : derivWithin (fun τ : ℝ => c • w x (c * τ)) (Ici 0) t =
        c ^ 2 • derivWithin (w x ·) (Ici 0) (c * t) :=
      hdt.derivWithin (uniqueDiffOn_Ici 0 t ht)
    have hfd_eq : fderiv ℝ (fun y => c • w y (c * t)) x (c • w x (c * t)) =
        c ^ 2 • fderiv ℝ (fun y => w y (c * t)) x (w x (c * t)) := by
      rw [fderiv_fun_const_smul (hspace_w x (c * t) hs0) c, FunLike.coe_smul,
        Pi.smul_apply, map_smul, smul_smul, pow_two]
    have hgrad_eq : gradient (fun y => c ^ 2 * q y (c * t)) x =
        c ^ 2 • gradient (fun y => q y (c * t)) x := by
      apply (InnerProductSpace.toDual ℝ Vec).injective
      rw [map_smul, toDual_gradient, toDual_gradient,
        fderiv_const_mul (hspace_q x (c * t) hs0) (c ^ 2)]
    rw [hdt_eq, hfd_eq, hgrad_eq, ← smul_add, ← smul_neg]
    exact congrArg (c ^ 2 • ·) (hw.euler x (c * t) hs0)
  · have hs0 : 0 ≤ c * t := mul_nonneg hc.le ht
    have hcoord : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => w y (c * t) i) x := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x (hspace_w x (c * t) hs0)
    have hdiv := hw.div_free x (c * t) hs0
    simp only [divergence] at hdiv ⊢
    have hsum :
        (∑ i : Fin 3, fderiv ℝ (fun y => (c • w y (c * t)) i) x (EuclideanSpace.single i 1)) =
        c * ∑ i : Fin 3, fderiv ℝ (fun y => w y (c * t) i) x (EuclideanSpace.single i 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfun : (fun y => (c • w y (c * t)) i) = fun y => c * w y (c * t) i := by
        ext y
        simp
      rw [hfun, fderiv_const_mul (hcoord i) c, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul]
    rw [hsum, hdiv, mul_zero]
  · rw [mul_zero, hw.initial_condition x, hw₀ x, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  · have hs0 : 0 ≤ c * t := mul_nonneg hc.le ht
    have hint := (hw.integrable (c * t) hs0).const_mul c
    have heq : (fun x => c * ‖w x (c * t)‖) = fun x => ‖c • w x (c * t)‖ := by
      ext x
      rw [norm_smul, Real.norm_of_nonneg hc.le]
    rwa [heq] at hint
  · obtain ⟨E, hE⟩ := hw.globally_bounded_energy
    refine ⟨c ^ 2 * E, fun t ht => ?_⟩
    have hs0 : 0 ≤ c * t := mul_nonneg hc.le ht
    have heq : (fun x => ‖c • w x (c * t)‖ ^ 2) = fun x => c ^ 2 * ‖w x (c * t)‖ ^ 2 := by
      ext x
      rw [norm_smul, Real.norm_of_nonneg hc.le, mul_pow]
    rw [heq, MeasureTheory.integral_const_mul]
    exact mul_lt_mul_of_pos_left (hE (c * t) hs0) (pow_pos hc 2)

theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_euler_equations_R1.H1 := by
  intro hunit u₀ hu₀
  by_cases hz : ∀ x : Vec, u₀ x = 0
  · exact ⟨_, _, zero_solution u₀ hz⟩
  · push Not at hz
    obtain ⟨x₀, hx₀⟩ := hz
    obtain ⟨x_max, hc, hmax⟩ := exists_max_norm hu₀ hx₀
    let c : ℝ := ‖u₀ x_max‖
    let w₀ : Vec → Vec := fun x => c⁻¹ • u₀ x
    have hw₀_decay : InitialVelocityConditionDecay w₀ := initial_decay_const_smul hu₀ c⁻¹
    have hw₀_le : ∀ x : Vec, ‖w₀ x‖ ≤ 1 := by
      intro x
      dsimp [w₀]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
      calc
        c⁻¹ * ‖u₀ x‖ ≤ c⁻¹ * c := mul_le_mul_of_nonneg_left (hmax x) (inv_nonneg.mpr hc.le)
        _ = 1 := inv_mul_cancel₀ hc.ne'
    have hw₀_eq : ∃ x : Vec, ‖w₀ x‖ = 1 := by
      refine ⟨x_max, ?_⟩
      dsimp [w₀]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hc.ne']
    obtain ⟨w, q, hw⟩ := hunit w₀ hw₀_decay hw₀_le hw₀_eq
    exact ⟨_, _, rescaled_solution hc (fun _ => rfl) hw⟩
