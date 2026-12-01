import OMAStatements.S_mo_337288
import Mathlib

open scoped ContDiff BigOperators
open OMA.S_mo_337288

theorem OMA.solution : type_of% @OMA.S_mo_337288.main := by
  intro n hn f hf δ ε hδ hε
  let j0 : Fin n := ⟨0, hn⟩
  let e0 : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single j0 (1 : ℂ)
  have hf_cd : ContDiffOn ℝ ∞ f (Metric.ball 0 1) :=
    (hf.contDiffOn (n := ∞) Metric.isOpen_ball.uniqueDiffOn).restrict_scalars ℝ
  have hf_diff : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, DifferentiableAt ℝ f z := by
    intro z hz
    exact (hf_cd.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  have hf_deriv_cont : ContinuousOn (fun z => fderiv ℝ f z) (Metric.ball 0 1) :=
    hf_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)
  have hK_sub : Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) (1 / 2) ⊆ Metric.ball 0 1 := by
    intro z hz
    simp only [Metric.mem_closedBall, Metric.mem_ball] at hz ⊢
    linarith
  have hnorm_cont : ContinuousOn (fun z => ‖fderiv ℝ f z e0‖)
      (Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) (1 / 2)) := by
    have h1 : ContinuousOn (fun z => fderiv ℝ f z e0)
        (Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) (1 / 2)) :=
      (ContinuousLinearMap.apply ℝ ℂ e0).continuous.comp_continuousOn (hf_deriv_cont.mono hK_sub)
    exact continuous_norm.comp_continuousOn h1
  obtain ⟨zmax, _, hzmax⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) (1 / 2)).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ hnorm_cont
  let C : ℝ := ‖fderiv ℝ f zmax e0‖
  have hC_nn : 0 ≤ C := norm_nonneg _
  have hC_bound : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) (1 / 2),
      ‖fderiv ℝ f z e0‖ ≤ C := fun z hz => hzmax hz
  let M : ℝ := (C + ε + 1) / δ
  have hM_pos : 0 < M := by positivity
  have hMδ : M * δ = C + ε + 1 := div_mul_cancel₀ _ (ne_of_gt hδ)
  let L : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((EuclideanSpace.proj j0).restrictScalars ℝ)
  have hLe0 : L e0 = 1 := by
    simp [L, e0, EuclideanSpace.proj]
  let φ : ℝ → ℂ := fun t => (δ : ℂ) * Complex.exp (((M * t : ℝ) : ℂ) * Complex.I)
  let g : EuclideanSpace ℂ (Fin n) → ℂ := fun z => φ (L z)
  have hφ_cd : ContDiff ℝ ∞ φ := by
    have h1 : ContDiff ℝ ∞ (fun t : ℝ => ((M * t : ℝ) : ℂ) * Complex.I) :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const
    exact contDiff_const.mul (Complex.contDiff_exp.comp h1)
  have hg_cd : ContDiff ℝ ∞ g := hφ_cd.comp L.contDiff
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
      ((δ : ℂ) * (Complex.exp (((M * t : ℝ) : ℂ) * Complex.I) * ((M : ℂ) * Complex.I))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => M * s) M t := by
      simpa using (hasDerivAt_id t).const_mul M
    have h2 : HasDerivAt (fun s : ℝ => ((M * s : ℝ) : ℂ)) (M : ℂ) t :=
      h1.ofReal_comp
    have h3 : HasDerivAt (fun s : ℝ => ((M * s : ℝ) : ℂ) * Complex.I) ((M : ℂ) * Complex.I) t :=
      h2.mul_const Complex.I
    have h4 : HasDerivAt (fun s : ℝ => Complex.exp (((M * s : ℝ) : ℂ) * Complex.I))
        (Complex.exp (((M * t : ℝ) : ℂ) * Complex.I) * ((M : ℂ) * Complex.I)) t :=
      h3.cexp
    exact h4.const_mul (δ : ℂ)
  refine ⟨g, hg_cd.contDiffOn, ?_, ?_⟩
  · intro z _
    simp only [g, φ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hδ),
      Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
  · intro z hz _
    have hzK : z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) (1 / 2) :=
      Metric.ball_subset_closedBall hz
    have hz1 : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := hK_sub hzK
    have hg_fderiv : HasFDerivAt g
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          ((δ : ℂ) * (Complex.exp (((M * L z : ℝ) : ℂ) * Complex.I) * ((M : ℂ) * Complex.I)))).comp L) z :=
      (hφ_deriv (L z)).hasFDerivAt.comp z L.hasFDerivAt
    have hfg_fderiv : fderiv ℝ (fun w => f w + g w) z = fderiv ℝ f z + fderiv ℝ g z :=
      fderiv_add (hf_diff z hz1) hg_fderiv.differentiableAt
    have hg_e0 : fderiv ℝ g z e0 =
        (δ : ℂ) * (Complex.exp (((M * L z : ℝ) : ℂ) * Complex.I) * ((M : ℂ) * Complex.I)) := by
      rw [hg_fderiv.fderiv]
      simp [hLe0]
    have hg_norm : ‖fderiv ℝ g z e0‖ = C + ε + 1 := by
      rw [hg_e0]
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hδ),
        Real.norm_of_nonneg (le_of_lt hM_pos), Complex.norm_exp_ofReal_mul_I,
        Complex.norm_I, one_mul, mul_one]
      linarith [hMδ]
    have hsum_norm : ε < ‖fderiv ℝ (fun w => f w + g w) z e0‖ := by
      rw [hfg_fderiv, ContinuousLinearMap.add_apply]
      have htri : ‖fderiv ℝ g z e0‖ ≤ ‖fderiv ℝ f z e0 + fderiv ℝ g z e0‖ + ‖fderiv ℝ f z e0‖ := by
        calc ‖fderiv ℝ g z e0‖
            = ‖(fderiv ℝ f z e0 + fderiv ℝ g z e0) + (-fderiv ℝ f z e0)‖ := by abel_nf
          _ ≤ ‖fderiv ℝ f z e0 + fderiv ℝ g z e0‖ + ‖-fderiv ℝ f z e0‖ := norm_add_le _ _
          _ = ‖fderiv ℝ f z e0 + fderiv ℝ g z e0‖ + ‖fderiv ℝ f z e0‖ := by rw [norm_neg]
      have hf_le : ‖fderiv ℝ f z e0‖ ≤ C := hC_bound z hzK
      linarith
    unfold gradNorm
    have hterm_le : ‖fderiv ℝ (fun w => f w + g w) z e0‖ ^ 2 ≤
        ∑ j : Fin n,
          (‖fderiv ℝ (fun w => f w + g w) z (EuclideanSpace.single j (1 : ℂ))‖ ^ 2 +
           ‖fderiv ℝ (fun w => f w + g w) z (Complex.I • EuclideanSpace.single j (1 : ℂ))‖ ^ 2) := by
      have h1 : ‖fderiv ℝ (fun w => f w + g w) z e0‖ ^ 2 ≤
          ‖fderiv ℝ (fun w => f w + g w) z (EuclideanSpace.single j0 (1 : ℂ))‖ ^ 2 +
          ‖fderiv ℝ (fun w => f w + g w) z (Complex.I • EuclideanSpace.single j0 (1 : ℂ))‖ ^ 2 := by
        dsimp only [e0]
        nlinarith [sq_nonneg ‖fderiv ℝ (fun w => f w + g w) z (Complex.I • EuclideanSpace.single j0 (1 : ℂ))‖]
      exact le_trans h1 (Finset.single_le_sum
        (f := fun j : Fin n =>
          ‖fderiv ℝ (fun w => f w + g w) z (EuclideanSpace.single j (1 : ℂ))‖ ^ 2 +
          ‖fderiv ℝ (fun w => f w + g w) z (Complex.I • EuclideanSpace.single j (1 : ℂ))‖ ^ 2)
        (fun j _ => by positivity) (Finset.mem_univ j0))
    calc ε < ‖fderiv ℝ (fun w => f w + g w) z e0‖ := hsum_norm
      _ = Real.sqrt (‖fderiv ℝ (fun w => f w + g w) z e0‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (∑ j : Fin n,
          (‖fderiv ℝ (fun w => f w + g w) z (EuclideanSpace.single j (1 : ℂ))‖ ^ 2 +
           ‖fderiv ℝ (fun w => f w + g w) z (Complex.I • EuclideanSpace.single j (1 : ℂ))‖ ^ 2)) :=
          Real.sqrt_le_sqrt hterm_le
