import OMAReductions.R_wp_regularity_of_solutions_of_euler_equations_R1

open OMA.S_wp_regularity_of_solutions_of_euler_equations MeasureTheory Set InnerProductSpace
open scoped ContDiff

private lemma decay_const_smul {u₀ : Vec → Vec} (h_init : InitialVelocityConditionDecay u₀)
    (a : ℝ) : InitialVelocityConditionDecay (fun x => a • u₀ x) := by
  refine ⟨fun x => ?_, h_init.smooth.const_smul a, fun m K => ?_⟩
  · have hdiff : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => u₀ y i) x := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).differentiableAt.comp x
        (h_init.smooth.differentiable (by simp) x)
    have hdiv : divergence (fun y => a • u₀ y) x = a * divergence u₀ x := by
      simp only [divergence, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hf : fderiv ℝ (fun y => a * u₀ y i) x = a • fderiv ℝ (fun y => u₀ y i) x :=
        fderiv_const_smul (hdiff i) a
      simp [hf]
    rw [hdiv, h_init.div_free x, mul_zero]
  · obtain ⟨C, hC⟩ := h_init.decay m K
    refine ⟨‖a‖ * max C 0, fun x => ?_⟩
    have hs : ContDiffAt ℝ m u₀ x := (h_init.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    have hiter : iteratedFDeriv ℝ m (a • u₀) x = a • iteratedFDeriv ℝ m u₀ x :=
      iteratedFDeriv_const_smul_apply hs
    change ‖iteratedFDeriv ℝ m (a • u₀) x‖ ≤ _
    rw [hiter, norm_smul]
    have h1 : ‖iteratedFDeriv ℝ m u₀ x‖ ≤ max C 0 / (1 + ‖x‖) ^ K := by
      refine le_trans (hC x) ?_
      exact div_le_div_of_nonneg_right (le_max_left C 0) (by positivity)
    calc
      ‖a‖ * ‖iteratedFDeriv ℝ m u₀ x‖ ≤ ‖a‖ * (max C 0 / (1 + ‖x‖) ^ K) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg a)
      _ = (‖a‖ * max C 0) / (1 + ‖x‖) ^ K := mul_div_assoc' _ _ _

private lemma exists_max_norm_of_ne_zero {u₀ : Vec → Vec}
    (h_init : InitialVelocityConditionDecay u₀) (x₀ : Vec) (hx₀ : u₀ x₀ ≠ 0) :
    ∃ x_max : Vec, 0 < ‖u₀ x_max‖ ∧ ∀ x : Vec, ‖u₀ x‖ ≤ ‖u₀ x_max‖ := by
  have ha : 0 < ‖u₀ x₀‖ := norm_pos_iff.mpr hx₀
  obtain ⟨C, hC⟩ := h_init.decay 0 1
  set R : ℝ := max ‖x₀‖ (|C| / ‖u₀ x₀‖ + 1)
  have hx₀_mem : x₀ ∈ Metric.closedBall (0 : Vec) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_max_left _ _
  have hcont : ContinuousOn (fun x => ‖u₀ x‖) (Metric.closedBall (0 : Vec) R) :=
    h_init.smooth.continuous.norm.continuousOn
  obtain ⟨x_max, _, hx_max⟩ :=
    (isCompact_closedBall (0 : Vec) R).exists_isMaxOn ⟨x₀, hx₀_mem⟩ hcont
  have hx₀_le : ‖u₀ x₀‖ ≤ ‖u₀ x_max‖ := hx_max hx₀_mem
  refine ⟨x_max, lt_of_lt_of_le ha hx₀_le, fun x => ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : Vec) R
  · exact hx_max hx
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hR_gt : |C| / ‖u₀ x₀‖ < ‖x‖ :=
      lt_of_le_of_lt (le_trans (lt_add_one _).le (le_max_right _ _)) hx
    have h1x : 0 < 1 + ‖x‖ := by positivity
    have hdec : ‖u₀ x‖ ≤ C / (1 + ‖x‖) := by
      simpa [norm_iteratedFDeriv_zero, Real.rpow_one] using hC x
    have hC_lt : C / (1 + ‖x‖) < ‖u₀ x₀‖ := by
      calc
        C / (1 + ‖x‖) ≤ |C| / (1 + ‖x‖) := div_le_div_of_nonneg_right (le_abs_self C) h1x.le
        _ < ‖u₀ x₀‖ := by
          rw [div_lt_iff₀ h1x]
          have h1 : |C| < ‖x‖ * ‖u₀ x₀‖ := (div_lt_iff₀ ha).mp hR_gt
          nlinarith
    exact (hdec.trans hC_lt.le).trans hx₀_le

private lemma euler_zero_solution {u₀ : Vec → Vec} (hzero : ∀ x : Vec, u₀ x = 0) :
    ∃ (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ), EulerGlobalSmoothSolution u₀ v p := by
  refine ⟨fun _ _ => 0, fun _ _ => 0, ?_⟩
  refine ⟨?_, ?_, ?_, contDiffOn_const, contDiffOn_const, ?_, ?_⟩
  · intro x t _
    simp [gradient]
  · intro x t _
    simp [divergence]
  · intro x
    exact (hzero x).symm
  · intro t _
    simp only [norm_zero]
    exact MemLp.zero
  · refine ⟨1, fun t _ => ?_⟩
    simp

private lemma euler_rescale_solution {u₀ : Vec → Vec} {c : ℝ} (hc : 0 < c)
    {w : Vec → ℝ → Vec} {q : Vec → ℝ → ℝ}
    (hwq : EulerGlobalSmoothSolution (fun x => c⁻¹ • u₀ x) w q) :
    EulerGlobalSmoothSolution u₀ (fun x t => c • w x (c * t)) (fun x t => c ^ 2 * q x (c * t)) := by
  have hmap : ContDiff ℝ ∞ (fun p : Vec × ℝ => (p.1, c * p.2)) :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  have hmems : ∀ p : Vec × ℝ, p ∈ Set.univ ×ˢ Set.Ici (0 : ℝ) →
      (p.1, c * p.2) ∈ Set.univ ×ˢ Set.Ici (0 : ℝ) := by
    intro p hp
    exact ⟨trivial, mul_nonneg hc.le hp.2⟩
  have hv_smooth : ContDiffOn ℝ ∞ (Function.uncurry fun x t => c • w x (c * t)) (Set.univ ×ˢ Set.Ici 0) :=
    (hwq.velocity_smooth.comp hmap.contDiffOn hmems).const_smul c
  have hp_smooth : ContDiffOn ℝ ∞ (Function.uncurry fun x t => c ^ 2 * q x (c * t)) (Set.univ ×ˢ Set.Ici 0) :=
    (hwq.pressure_smooth.comp hmap.contDiffOn hmems).const_smul (c ^ 2)
  have hwx_smooth : ∀ x : Vec, ContDiffOn ℝ ∞ (fun s => w x s) (Set.Ici 0) := by
    intro x
    exact hwq.velocity_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun s hs => ⟨trivial, hs⟩)
  have hwt_smooth : ∀ t : ℝ, 0 ≤ t → ContDiff ℝ ∞ (fun y => w y t) := by
    intro t ht
    rw [← contDiffOn_univ]
    exact hwq.velocity_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun y _ => ⟨trivial, ht⟩)
  have hqt_smooth : ∀ t : ℝ, 0 ≤ t → ContDiff ℝ ∞ (fun y => q y t) := by
    intro t ht
    rw [← contDiffOn_univ]
    exact hwq.pressure_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun y _ => ⟨trivial, ht⟩)
  refine ⟨?_, ?_, ?_, hv_smooth, hp_smooth, ?_, ?_⟩
  · intro x t ht
    have hct : 0 ≤ c * t := mul_nonneg hc.le ht
    have hdw : HasDerivWithinAt (fun s => w x s) (derivWithin (fun s => w x s) (Set.Ici 0) (c * t))
        (Set.Ici 0) (c * t) :=
      ((hwx_smooth x).differentiableOn (by simp) (c * t) hct).hasDerivWithinAt
    have hcomp : HasDerivWithinAt (fun s => w x (c * s))
        (c • derivWithin (fun s => w x s) (Set.Ici 0) (c * t)) (Set.Ici 0) t := by
      have hlin : HasDerivWithinAt (fun s : ℝ => c * s) c (Set.Ici (0 : ℝ)) t := by
        simpa using ((hasDerivAt_id t).const_mul c).hasDerivWithinAt
      have hmaps : Set.MapsTo (fun s : ℝ => c * s) (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) :=
        fun s hs => mul_nonneg hc.le hs
      have hcomp' := HasDerivWithinAt.scomp t hdw hlin hmaps
      simpa [Function.comp_def, smul_eq_mul, mul_one] using hcomp'
    have hsmul_t : HasDerivWithinAt (fun s => c • w x (c * s))
        (c • (c • derivWithin (fun s => w x s) (Set.Ici 0) (c * t))) (Set.Ici 0) t :=
      hcomp.const_smul c
    have hdt : derivWithin (fun s => c • w x (c * s)) (Set.Ici 0) t =
        c ^ 2 • derivWithin (fun s => w x s) (Set.Ici 0) (c * t) := by
      rw [hsmul_t.derivWithin (uniqueDiffOn_Ici 0 t ht), smul_smul, sq]
    have hdiff_w : DifferentiableAt ℝ (fun y => w y (c * t)) x :=
      (hwt_smooth (c * t) hct).differentiable (by simp) x
    have hfd_w : fderiv ℝ (fun y => c • w y (c * t)) x (c • w x (c * t)) =
        c ^ 2 • fderiv ℝ (fun y => w y (c * t)) x (w x (c * t)) := by
      have hf : fderiv ℝ (fun y => c • w y (c * t)) x = c • fderiv ℝ (fun y => w y (c * t)) x :=
        fderiv_const_smul hdiff_w c
      rw [hf, smul_apply, map_smul, smul_smul, sq]
    have hdiff_q : DifferentiableAt ℝ (fun y => q y (c * t)) x :=
      (hqt_smooth (c * t) hct).differentiable (by simp) x
    have hgrad_q : gradient (fun y => c ^ 2 * q y (c * t)) x =
        c ^ 2 • gradient (fun y => q y (c * t)) x := by
      simp only [gradient]
      have hf : fderiv ℝ (fun y => c ^ 2 * q y (c * t)) x =
          c ^ 2 • fderiv ℝ (fun y => q y (c * t)) x :=
        fderiv_const_smul hdiff_q (c ^ 2)
      rw [hf, map_smul]
    rw [hdt, hfd_w, hgrad_q, ← smul_add, ← smul_neg, hwq.euler x (c * t) hct]
  · intro x t ht
    have hct : 0 ≤ c * t := mul_nonneg hc.le ht
    have hdiff_w : DifferentiableAt ℝ (fun y => w y (c * t)) x :=
      (hwt_smooth (c * t) hct).differentiable (by simp) x
    have hdiff_i : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => w y (c * t) i) x := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).differentiableAt.comp x hdiff_w
    have hdiv : divergence (fun y => c • w y (c * t)) x = c * divergence (fun y => w y (c * t)) x := by
      simp only [divergence, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hf : fderiv ℝ (fun y => c * w y (c * t) i) x = c • fderiv ℝ (fun y => w y (c * t) i) x :=
        fderiv_const_smul (hdiff_i i) c
      simp [hf]
    rw [hdiv, hwq.div_free x (c * t) hct, mul_zero]
  · intro x
    rw [mul_zero, hwq.initial_condition x, smul_inv_smul₀ hc.ne']
  · intro t ht
    have hct : 0 ≤ c * t := mul_nonneg hc.le ht
    have hmem : MemLp (fun x => ‖w x (c * t)‖) 2 (volume : Measure Vec) :=
      hwq.integrable (c * t) hct
    have heq : (fun x => ‖c • w x (c * t)‖) = fun x => c * ‖w x (c * t)‖ := by
      ext x
      rw [norm_smul, Real.norm_of_nonneg hc.le]
    rw [heq]
    exact hmem.const_mul c
  · obtain ⟨E, hE⟩ := hwq.globally_bounded_energy
    refine ⟨c ^ 2 * E, fun t ht => ?_⟩
    have hct : 0 ≤ c * t := mul_nonneg hc.le ht
    have heq : (fun x => ‖c • w x (c * t)‖ ^ 2) = fun x => c ^ 2 * ‖w x (c * t)‖ ^ 2 := by
      ext x
      rw [norm_smul, Real.norm_of_nonneg hc.le, mul_pow]
    rw [heq, integral_const_mul]
    exact mul_lt_mul_of_pos_left (hE (c * t) hct) (sq_pos_of_pos hc)

theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_euler_equations_R1.H1 := by
  intro h_unit u₀ h_init
  by_cases hzero : ∀ x : Vec, u₀ x = 0
  · exact euler_zero_solution hzero
  · push Not at hzero
    obtain ⟨x₀, hx₀⟩ := hzero
    obtain ⟨x_max, hc_pos, hc_le⟩ := exists_max_norm_of_ne_zero h_init x₀ hx₀
    set c : ℝ := ‖u₀ x_max‖
    have h_decay' : InitialVelocityConditionDecay (fun x => c⁻¹ • u₀ x) :=
      decay_const_smul h_init c⁻¹
    have h_le1 : ∀ x : Vec, ‖c⁻¹ • u₀ x‖ ≤ 1 := by
      intro x
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
      calc
        c⁻¹ * ‖u₀ x‖ ≤ c⁻¹ * c := mul_le_mul_of_nonneg_left (hc_le x) (inv_nonneg.mpr hc_pos.le)
        _ = 1 := inv_mul_cancel₀ hc_pos.ne'
    have h_eq1 : ∃ x : Vec, ‖c⁻¹ • u₀ x‖ = 1 := by
      refine ⟨x_max, ?_⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne']
    obtain ⟨w, q, hwq⟩ := h_unit (fun x => c⁻¹ • u₀ x) h_decay' h_le1 h_eq1
    exact ⟨_, _, euler_rescale_solution hc_pos hwq⟩
