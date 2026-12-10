import OMAStatements.S_mo_85401

open OMA.S_mo_85401 MeasureTheory

namespace PoinHelp

theorem fderiv_scale {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) (hu : Differentiable ℝ u)
    (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y => u (R⁻¹ • y)) x = R⁻¹ • fderiv ℝ u (R⁻¹ • x) := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).const_smul R⁻¹
  have h2 := (hu (R⁻¹ • x)).hasFDerivAt.comp x h1
  have h3 : (fun y : EuclideanSpace ℝ (Fin d) => u (R⁻¹ • y)) = u ∘ HSMul.hSMul R⁻¹ := rfl
  rw [h3, h2.fderiv]
  ext y
  simp

end PoinHelp

theorem OMA.solution : type_of% @OMA.S_mo_85401.main := by
  intro d hd
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  refine ⟨{x | 0 < x i0}, EuclideanSpace.single i1 1, ?_, ?_, ?_, ?_⟩
  · exact isOpen_lt continuous_const (by fun_prop)
  · intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x i1) h
    simp at this
  · have : {l : ℝ | l • (EuclideanSpace.single i1 (1 : ℝ) : EuclideanSpace ℝ (Fin d)) ∈ {x : EuclideanSpace ℝ (Fin d) | 0 < x i0}} = ∅ := by
      ext l
      simp [h01]
    rw [this]
    simp
  · rintro ⟨C, hC⟩
    let c : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 1
    let f : ContDiffBump c := ⟨1/4, 1/2, by norm_num, by norm_num⟩
    have hfd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => f x) := f.contDiff
    have hcs : HasCompactSupport (fun x => f x) := f.hasCompactSupport
    have hfdiff : Differentiable ℝ (fun x => f x) := hfd.differentiable (by simp)
    set A : ℝ := ∫ x, f x ^ 2 with hA
    set B : ℝ := ∫ x, ‖fderiv ℝ (fun x => f x) x‖ ^ 2 with hB
    have hB0 : 0 ≤ B := integral_nonneg (fun x => by positivity)
    have hA0 : 0 < A := by
      have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) => f x ^ 2) :=
        (hfd.continuous : Continuous (fun x : EuclideanSpace ℝ (Fin d) => f x)).pow 2
      have hcs2 : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin d) => f x ^ 2) :=
        hcs.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
      have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) => f x ^ 2) volume :=
        hcont.integrable_of_hasCompactSupport hcs2
      rw [hA, integral_pos_iff_support_of_nonneg (fun x => by positivity) hint]
      refine lt_of_lt_of_le ?_ (measure_mono (s := Metric.ball c (1/4)) ?_)
      · exact Metric.isOpen_ball.measure_pos _ ⟨c, Metric.mem_ball_self (by norm_num)⟩
      · intro x hx
        have : f x = 1 := f.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
        simp [Function.mem_support, this]
    have key : ∀ R : ℝ, 0 < R → R ^ 2 * A ≤ C * B := by
      intro R hR
      let uR : EuclideanSpace ℝ (Fin d) → ℝ := fun x => f (R⁻¹ • x)
      have hR' : R⁻¹ ≠ 0 := inv_ne_zero hR.ne'
      have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) uR :=
        hfd.comp (contDiff_const_smul R⁻¹)
      have h2 : HasCompactSupport uR :=
        f.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero R⁻¹ hR')
      have h3 : tsupport uR ⊆ {x : EuclideanSpace ℝ (Fin d) | 0 < x i0} := by
        have hs : Function.support uR ⊆ Metric.closedBall (R • c) (R * (1/2)) := by
          intro x hx
          have hx' : R⁻¹ • x ∈ tsupport (fun x => f x) := subset_tsupport _ hx
          have : R⁻¹ • x ∈ Metric.closedBall c (1/2) := by
            have := f.tsupport_eq
            rw [this] at hx'
            exact hx'
          rw [mem_closedBall_iff_norm] at this ⊢
          have e : x - R • c = R • (R⁻¹ • x - c) := by
            rw [smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
          rw [e, norm_smul, Real.norm_of_nonneg hR.le]
          exact mul_le_mul_of_nonneg_left this hR.le
        intro x hx
        have hx2 := closure_minimal hs Metric.isClosed_closedBall hx
        rw [mem_closedBall_iff_norm] at hx2
        have h4 := (PiLp.norm_apply_le (x - R • c) i0)
        have h5 : (x - R • c) i0 = x i0 - R := by simp [c]
        rw [h5, Real.norm_eq_abs] at h4
        have := (abs_le.mp (h4.trans hx2)).1
        show 0 < x i0
        linarith
      have := hC uR h1 h2 h3
      have e1 : ∫ x, uR x ^ 2 = R ^ d * A := by
        have := Measure.integral_comp_inv_smul_of_nonneg volume (fun y : EuclideanSpace ℝ (Fin d) => f y ^ 2) hR.le
        simpa [uR, finrank_euclideanSpace_fin] using this
      have e2 : ∫ x, ‖fderiv ℝ uR x‖ ^ 2 = R⁻¹ ^ 2 * (R ^ d * B) := by
        have hh : ∀ x, ‖fderiv ℝ uR x‖ ^ 2 =
            R⁻¹ ^ 2 * ‖fderiv ℝ (fun x => f x) (R⁻¹ • x)‖ ^ 2 := by
          intro x
          have := PoinHelp.fderiv_scale (fun x => f x) hfdiff R x
          rw [show fderiv ℝ uR x = _ from this, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), mul_pow]
        simp_rw [hh]
        rw [integral_const_mul]
        congr 1
        have := Measure.integral_comp_inv_smul_of_nonneg volume (fun y : EuclideanSpace ℝ (Fin d) => ‖fderiv ℝ (fun x => f x) y‖ ^ 2) hR.le
        simpa [finrank_euclideanSpace_fin] using this
      rw [e1, e2] at this
      have hRd : 0 < R ^ d := pow_pos hR d
      have h6 : R ^ d * A ≤ C * (R⁻¹ ^ 2 * (R ^ d * B)) := this
      have h7 : R ^ d * (R ^ 2 * A) ≤ R ^ d * (C * B) := by
        have : R ^ 2 * (R ^ d * A) ≤ R ^ 2 * (C * (R⁻¹ ^ 2 * (R ^ d * B))) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
        have e3 : R ^ 2 * (C * (R⁻¹ ^ 2 * (R ^ d * B))) = R ^ d * (C * B) := by
          field_simp
        nlinarith [this, e3]
      exact le_of_mul_le_mul_left h7 hRd
    set R : ℝ := max 1 ((|C| * B + 1) / A) with hRdef
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR2 : (|C| * B + 1) / A ≤ R := le_max_right _ _
    have := key R (by linarith)
    have h8 : |C| * B + 1 ≤ R * A := by
      have := (div_le_iff₀ hA0).mp hR2
      linarith
    have h9 : R * A ≤ R ^ 2 * A := by
      have : R ≤ R ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hA0.le
    have h10 : C * B ≤ |C| * B := mul_le_mul_of_nonneg_right (le_abs_self C) hB0
    linarith
