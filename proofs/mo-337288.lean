import OMAStatements.S_mo_337288
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_337288.main := by
  intro n hn f hf δ ε hδ hε
  let i0 : Fin n := ⟨0, hn⟩
  -- bound on the derivative of f on the closed half ball
  have hfd : ContDiffOn ℝ 1 f (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) := by
    have h1 : ContDiffOn ℂ 1 f (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :=
      hf.contDiffOn Metric.isOpen_ball.uniqueDiffOn
    exact h1.restrict_scalars ℝ
  have hcont : ContinuousOn (fun z => fderiv ℝ f z) (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    hfd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
  have hsub : Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) (1 / 2) ⊆ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) (1 / 2)).exists_bound_of_continuousOn
    (hcont.mono hsub)
  set K : ℝ := (ε + |M| + 1) / δ with hK
  let L : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ :=
    (Complex.ofRealCLM.comp (Complex.reCLM.comp
      ((EuclideanSpace.proj i0 : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).restrictScalars ℝ))).smulRight
      ((K : ℂ) * Complex.I)
  have hL : ∀ z : EuclideanSpace ℂ (Fin n), L z = ((z i0).re : ℂ) * ((K : ℂ) * Complex.I) := by
    intro z; simp [L]
  refine ⟨fun z => (δ : ℂ) * Complex.exp (L z), ?_, ?_, ?_⟩
  · apply ContDiff.contDiffOn
    exact contDiff_const.mul (Complex.contDiff_exp.comp L.contDiff)
  · intro z _
    rw [norm_mul, hL]
    have : ((z i0).re : ℂ) * ((K : ℂ) * Complex.I) = (((z i0).re * K : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
    simp [abs_of_pos hδ]
  · intro z hz _
    have hzb : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := hsub (Metric.ball_subset_closedBall hz)
    have hfdiff : DifferentiableAt ℝ f z :=
      (hfd.differentiableOn one_ne_zero z hzb).differentiableAt (Metric.isOpen_ball.mem_nhds hzb)
    have hg : HasFDerivAt (fun z => (δ : ℂ) * Complex.exp (L z))
        ((δ : ℂ) • (Complex.exp (L z) • L)) z :=
      ((L.hasFDerivAt).cexp).const_mul (δ : ℂ)
    have hsum : fderiv ℝ (fun w => f w + (δ : ℂ) * Complex.exp (L w)) z =
        fderiv ℝ f z + (δ : ℂ) • (Complex.exp (L z) • L) :=
      (hfdiff.hasFDerivAt.add hg).fderiv
    unfold OMA.S_mo_337288.gradNorm
    simp only
    rw [hsum]
    set e : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single i0 (1 : ℂ)
    have he : ‖e‖ = 1 := by simp [e]
    have hLe : L e = (K : ℂ) * Complex.I := by
      rw [hL]; simp [e]
    have hfe : ‖fderiv ℝ f z e‖ ≤ |M| := by
      calc ‖fderiv ℝ f z e‖ ≤ ‖fderiv ℝ f z‖ * ‖e‖ := (fderiv ℝ f z).le_opNorm e
        _ ≤ |M| := by rw [he, mul_one]; exact (hM z (Metric.ball_subset_closedBall hz)).trans (le_abs_self M)
    have hge : ‖((δ : ℂ) • (Complex.exp (L z) • L)) e‖ = δ * K := by
      simp only [smul_apply, smul_eq_mul, hLe]
      rw [hL]
      have : ((z i0).re : ℂ) * ((K : ℂ) * Complex.I) = (((z i0).re * K : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_mul]
      have hKpos : 0 < K := by rw [hK]; positivity
      simp [abs_of_pos hδ, abs_of_pos hKpos]
    have hδK : δ * K = ε + |M| + 1 := by rw [hK]; field_simp
    have hmain : ε < ‖(fderiv ℝ f z + (δ : ℂ) • (Complex.exp (L z) • L)) e‖ := by
      rw [add_apply]
      have := norm_sub_norm_le (((δ : ℂ) • (Complex.exp (L z) • L)) e) (-(fderiv ℝ f z e))
      rw [sub_neg_eq_add, norm_neg, hge] at this
      rw [add_comm]
      linarith
    apply lt_of_lt_of_le hmain
    apply Real.le_sqrt_of_sq_le
    have := Finset.single_le_sum (f := fun j : Fin n =>
        ‖(fderiv ℝ f z + (δ : ℂ) • (Complex.exp (L z) • L)) (EuclideanSpace.single j (1 : ℂ))‖ ^ 2 +
        ‖(fderiv ℝ f z + (δ : ℂ) • (Complex.exp (L z) • L))
          (Complex.I • EuclideanSpace.single j (1 : ℂ))‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i0)
    have h2 := sq_nonneg ‖(fderiv ℝ f z + (δ : ℂ) • (Complex.exp (L z) • L))
          (Complex.I • EuclideanSpace.single i0 (1 : ℂ))‖
    linarith
