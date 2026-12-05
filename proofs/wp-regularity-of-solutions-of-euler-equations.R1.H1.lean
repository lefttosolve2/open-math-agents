import OMAReductions.R_wp_regularity_of_solutions_of_euler_equations_R1

open OMA.S_wp_regularity_of_solutions_of_euler_equations MeasureTheory Set InnerProductSpace

theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_euler_equations_R1.H1 := by
  intro hcore u₀ hu₀
  by_cases hzero : ∀ x : Vec, u₀ x = 0
  · refine ⟨fun _ _ => 0, fun _ _ => 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x t _
      simp [fderiv_const, gradient]
    · intro x t _
      simp [divergence, fderiv_const]
    · intro x
      exact (hzero x).symm
    · exact contDiffOn_const
    · exact contDiffOn_const
    · intro t _
      simpa using (MemLp.zero : MemLp (fun _ : Vec => (0 : ℝ)) 2 (volume : Measure Vec))
    · refine ⟨1, fun t _ => ?_⟩
      simp
  · push_neg at hzero
    obtain ⟨x_nz, hx_nz⟩ := hzero
    have hx_pos : 0 < ‖u₀ x_nz‖ := norm_pos_iff.mpr hx_nz
    obtain ⟨C, hC⟩ := hu₀.decay 0 1
    have hnorm_decay : ∀ x : Vec, ‖u₀ x‖ ≤ C / (1 + ‖x‖) := by
      intro x
      have hx := hC x
      simpa only [norm_iteratedFDeriv_zero, Real.rpow_one] using hx
    set R : ℝ := max (‖x_nz‖ + 1) (max 1 (|C| / ‖u₀ x_nz‖ + 1))
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) (le_max_right _ _))
    have hx_in_ball : x_nz ∈ Metric.closedBall (0 : Vec) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have : ‖x_nz‖ < ‖x_nz‖ + 1 := by linarith
      exact le_trans this.le (le_max_left _ _)
    have hcomp : IsCompact (Metric.closedBall (0 : Vec) R) := isCompact_closedBall 0 R
    have hne : (Metric.closedBall (0 : Vec) R).Nonempty := ⟨x_nz, hx_in_ball⟩
    have hcont_norm : ContinuousOn (fun x : Vec => ‖u₀ x‖) (Metric.closedBall (0 : Vec) R) :=
      (continuous_norm.comp hu₀.smooth.continuous).continuousOn
    obtain ⟨x₀, hx₀_ball, hx₀_max⟩ := hcomp.exists_isMaxOn hne hcont_norm
    set M : ℝ := ‖u₀ x₀‖
    have hM_ge_nz : ‖u₀ x_nz‖ ≤ M := hx₀_max hx_in_ball
    have hM_pos : 0 < M := lt_of_lt_of_le hx_pos hM_ge_nz
    have hM_ne : M ≠ 0 := hM_pos.ne'
    have hM_max : ∀ x : Vec, ‖u₀ x‖ ≤ M := by
      intro x
      by_cases hx : x ∈ Metric.closedBall (0 : Vec) R
      · exact hx₀_max hx
      · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        have h1x_pos : 0 < 1 + ‖x‖ := by positivity
        have hC_le : C ≤ |C| := le_abs_self C
        have hR_ge : |C| / ‖u₀ x_nz‖ + 1 ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
        have hdiv_le : |C| / (1 + ‖x‖) ≤ ‖u₀ x_nz‖ := by
          rw [div_le_iff₀ h1x_pos]
          have h1 : |C| ≤ ‖u₀ x_nz‖ * (|C| / ‖u₀ x_nz‖) := by
            rw [mul_div_cancel₀ _ hx_pos.ne']
          have h2 : |C| / ‖u₀ x_nz‖ < 1 + ‖x‖ := by linarith
          nlinarith
        calc ‖u₀ x‖ ≤ C / (1 + ‖x‖) := hnorm_decay x
          _ ≤ |C| / (1 + ‖x‖) := div_le_div_of_nonneg_right hC_le h1x_pos.le
          _ ≤ ‖u₀ x_nz‖ := hdiv_le
          _ ≤ M := hM_ge_nz
    let u₁ : Vec → Vec := fun x => M⁻¹ • u₀ x
    have hu₁_dec : InitialVelocityConditionDecay u₁ := by
      refine ⟨?_, ?_, ?_⟩
      · intro x
        unfold divergence u₁
        have hterm : ∀ i : Fin 3,
            fderiv ℝ (fun y => (M⁻¹ • u₀ y) i) x (EuclideanSpace.single i 1) =
            M⁻¹ * fderiv ℝ (fun y => u₀ y i) x (EuclideanSpace.single i 1) := by
          intro i
          have hdiff : DifferentiableAt ℝ (fun y => u₀ y i) x := by
            have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec => EuclideanSpace.proj i (u₀ y)) :=
              ((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).contDiff).comp hu₀.smooth
            exact h1.differentiable (by simp) x
          have hfun : (fun y : Vec => (M⁻¹ • u₀ y) i) = M⁻¹ • (fun y : Vec => u₀ y i) := by
            ext y; simp
          rw [hfun, fderiv_const_smul hdiff, ContinuousLinearMap.smul_apply, smul_eq_mul]
        simp_rw [hterm, ← Finset.mul_sum]
        have h0 := hu₀.div_free x
        unfold divergence at h0
        rw [h0, mul_zero]
      · exact (contDiff_const (c := M⁻¹)).smul hu₀.smooth
      · intro m K
        obtain ⟨C', hC'⟩ := hu₀.decay m K
        refine ⟨M⁻¹ * C', fun x => ?_⟩
        have hsmul : iteratedFDeriv ℝ m u₁ x = M⁻¹ • iteratedFDeriv ℝ m u₀ x := by
          have hfun : u₁ = M⁻¹ • u₀ := rfl
          rw [hfun, iteratedFDeriv_const_smul_apply (hu₀.smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
        rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos), mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hC' x) (inv_pos.mpr hM_pos).le
    have hu₁_le1 : ∀ x : Vec, ‖u₁ x‖ ≤ 1 := by
      intro x
      simp only [u₁, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos)]
      rw [inv_mul_le_iff₀ hM_pos, mul_one]
      exact hM_max x
    have hu₁_eq1 : ∃ x : Vec, ‖u₁ x‖ = 1 := by
      refine ⟨x₀, ?_⟩
      simp only [u₁, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos)]
      exact inv_mul_cancel₀ hM_ne
    obtain ⟨w, q, hsol⟩ := hcore u₁ hu₁_dec hu₁_le1 hu₁_eq1
    let v : Vec → ℝ → Vec := fun x t => M • w x (M * t)
    let p : Vec → ℝ → ℝ := fun x t => M ^ 2 * q x (M * t)
    have hmap_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec × ℝ => (z.1, M * z.2))
        (Set.univ ×ˢ Set.Ici (0 : ℝ)) :=
      (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contDiffOn
    have hmap_maps : Set.MapsTo (fun z : Vec × ℝ => (z.1, M * z.2))
        (Set.univ ×ˢ Set.Ici (0 : ℝ)) (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
      rintro ⟨x, t⟩ ⟨_, ht⟩
      exact ⟨trivial, mul_nonneg hM_pos.le ht⟩
    have hv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry v) (Set.univ ×ˢ Set.Ici 0) := by
      have hcomp_w := hsol.velocity_smooth.comp hmap_smooth hmap_maps
      exact (contDiffOn_const (c := M)).smul hcomp_w
    have hp_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry p) (Set.univ ×ˢ Set.Ici 0) := by
      have hcomp_q := hsol.pressure_smooth.comp hmap_smooth hmap_maps
      exact (contDiffOn_const (c := M ^ 2)).mul hcomp_q
    refine ⟨v, p, ?_, ?_, ?_, hv_smooth, hp_smooth, ?_, ?_⟩
    · intro x t ht
      have hMt : 0 ≤ M * t := mul_nonneg hM_pos.le ht
      have heul := hsol.euler x (M * t) hMt
      have hw_t_diff : DifferentiableWithinAt ℝ (fun s => w x s) (Set.Ici 0) (M * t) := by
        have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun s => Function.uncurry w (x, s)) (Set.Ici 0) :=
          hsol.velocity_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
            (fun s hs => ⟨trivial, hs⟩)
        exact h1.differentiableOn (by simp) (M * t) hMt
      have hdt : derivWithin (v x ·) (Set.Ici 0) t =
          M ^ 2 • derivWithin (w x ·) (Set.Ici 0) (M * t) := by
        have hlin : HasDerivWithinAt (fun s : ℝ => M * s) M (Set.Ici 0) t := by
          simpa using ((hasDerivAt_id t).const_mul M).hasDerivWithinAt
        have hwx : HasDerivWithinAt (fun s => w x s) (derivWithin (w x ·) (Set.Ici 0) (M * t))
            (Set.Ici 0) (M * t) := hw_t_diff.hasDerivWithinAt
        have hcomp_t : HasDerivWithinAt (fun s => w x (M * s))
            (M • derivWithin (w x ·) (Set.Ici 0) (M * t)) (Set.Ici 0) t :=
          hwx.scomp t hlin (fun s hs => mul_nonneg hM_pos.le hs)
        have hsmul_t : HasDerivWithinAt (fun s => M • w x (M * s))
            (M • (M • derivWithin (w x ·) (Set.Ici 0) (M * t))) (Set.Ici 0) t :=
          hcomp_t.const_smul M
        have huniq : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) t := uniqueDiffOn_Ici 0 t ht
        rw [hsmul_t.derivWithin huniq, smul_smul, ← sq]
      have hw_x_diff : DifferentiableAt ℝ (fun y => w y (M * t)) x := by
        have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec => Function.uncurry w (y, M * t)) := by
          have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec => Function.uncurry w (y, M * t)) Set.univ :=
            hsol.velocity_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
              (fun _ _ => ⟨trivial, hMt⟩)
          exact contDiffOn_univ.mp hcd
        exact h1.differentiable (by simp) x
      have hdx : fderiv ℝ (v · t) x (v x t) = M ^ 2 • fderiv ℝ (w · (M * t)) x (w x (M * t)) := by
        have hfun : (fun y => v y t) = M • (fun y => w y (M * t)) := rfl
        rw [hfun, fderiv_const_smul hw_x_diff, ContinuousLinearMap.smul_apply]
        dsimp only [v]
        rw [map_smul, smul_smul, ← sq]
      have hq_x_diff : DifferentiableAt ℝ (fun y => q y (M * t)) x := by
        have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec => Function.uncurry q (y, M * t)) := by
          have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec => Function.uncurry q (y, M * t)) Set.univ :=
            hsol.pressure_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
              (fun _ _ => ⟨trivial, hMt⟩)
          exact contDiffOn_univ.mp hcd
        exact h1.differentiable (by simp) x
      have hgrad : gradient (p · t) x = M ^ 2 • gradient (q · (M * t)) x := by
        unfold gradient
        have hfun : (fun y => p y t) = (M ^ 2) • (fun y => q y (M * t)) := by
          ext y; simp [p, smul_eq_mul]
        rw [hfun, fderiv_const_smul hq_x_diff, map_smul]
      rw [hdt, hdx, hgrad, ← smul_add, heul, smul_neg]
    · intro x t ht
      have hMt : 0 ≤ M * t := mul_nonneg hM_pos.le ht
      unfold divergence v
      have hterm : ∀ i : Fin 3,
          fderiv ℝ (fun y => (M • w y (M * t)) i) x (EuclideanSpace.single i 1) =
          M * fderiv ℝ (fun y => w y (M * t) i) x (EuclideanSpace.single i 1) := by
        intro i
        have hdiff : DifferentiableAt ℝ (fun y => w y (M * t) i) x := by
          have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec => Function.uncurry w (y, M * t)) Set.univ :=
            hsol.velocity_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
              (fun _ _ => ⟨trivial, hMt⟩)
          have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec => EuclideanSpace.proj i (w y (M * t))) :=
            ((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).contDiff).comp (contDiffOn_univ.mp h1)
          exact h2.differentiable (by simp) x
        have hfun : (fun y : Vec => (M • w y (M * t)) i) = M • (fun y : Vec => w y (M * t) i) := by
          ext y; simp
        rw [hfun, fderiv_const_smul hdiff, ContinuousLinearMap.smul_apply, smul_eq_mul]
      simp_rw [hterm, ← Finset.mul_sum]
      have h0 := hsol.div_free x (M * t) hMt
      unfold divergence at h0
      rw [h0, mul_zero]
    · intro x
      simp only [v, mul_zero, hsol.initial_condition x, u₁, smul_smul, mul_inv_cancel₀ hM_ne, one_smul]
    · intro t ht
      have hMt : 0 ≤ M * t := mul_nonneg hM_pos.le ht
      have hfun : (fun x : Vec => ‖v x t‖) = fun x : Vec => M • ‖w x (M * t)‖ := by
        ext x
        simp only [v, norm_smul, Real.norm_eq_abs, abs_of_pos hM_pos, smul_eq_mul]
      rw [hfun]
      exact (hsol.integrable (M * t) hMt).const_smul M
    · obtain ⟨E, hE⟩ := hsol.globally_bounded_energy
      refine ⟨M ^ 2 * E, fun t ht => ?_⟩
      have hMt : 0 ≤ M * t := mul_nonneg hM_pos.le ht
      have hfun : (fun x : Vec => ‖v x t‖ ^ 2) = fun x : Vec => M ^ 2 * ‖w x (M * t)‖ ^ 2 := by
        ext x
        simp only [v, norm_smul, Real.norm_eq_abs, abs_of_pos hM_pos, mul_pow]
      rw [hfun, integral_const_mul]
      exact mul_lt_mul_of_pos_left (hE (M * t) hMt) (sq_pos_of_pos hM_pos)
