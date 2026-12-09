import OMAStatements.S_mo_184205

open MeasureTheory InnerProductSpace Laplacian
open scoped ContDiff

namespace OMA.P_mo_184205

theorem fderiv_sq_eq (m : ℕ) : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin m) => ‖y‖ ^ 2) =
    fun y => ((2 : ℕ) • innerSL ℝ (E := EuclideanSpace ℝ (Fin m))) y := by
  funext y
  simp

theorem fderiv2_sq (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin m) => ‖y‖ ^ 2)) x =
      (2 : ℕ) • innerSL ℝ (E := EuclideanSpace ℝ (Fin m)) := by
  rw [fderiv_sq_eq]
  exact ((2 : ℕ) • innerSL ℝ (E := EuclideanSpace ℝ (Fin m))).hasFDerivAt.fderiv

theorem lap_sq (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    Δ (fun y : EuclideanSpace ℝ (Fin m) => ‖y‖ ^ 2) x = 2 * m := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin m) ℝ)]
  have h1 : ∀ i : Fin m, (innerSL ℝ (E := EuclideanSpace ℝ (Fin m))) (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) = 1 := by
    intro i
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]
    simp
  simp only [iteratedFDeriv_two_apply, fderiv2_sq]
  simp [h1, mul_comm]

theorem lap_four (m : ℕ) :
    Δ (fun y : EuclideanSpace ℝ (Fin m) => ‖y‖ ^ 4) 0 = 0 := by
  have hf : (fun y : EuclideanSpace ℝ (Fin m) => ‖y‖ ^ 4) = fun y => (‖y‖ ^ 2) ^ 2 := by
    funext y
    ring
  have hd : ∀ y : EuclideanSpace ℝ (Fin m), HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin m) => (‖y‖ ^ 2) ^ 2)
      ((2 * ‖y‖ ^ 2) • (2 • innerSL ℝ y)) y := by
    intro y
    exact ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.pow 2).congr_fderiv (by norm_num [nsmul_eq_mul])
  have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin m) => (‖y‖ ^ 2) ^ 2) =
      fun y => (2 * ‖y‖ ^ 2) • (2 • innerSL ℝ y) := by
    funext y
    exact (hd y).fderiv
  have hc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) => 2 * ‖y‖ ^ 2)
      ((2 : ℝ) • (2 • innerSL ℝ (0 : EuclideanSpace ℝ (Fin m)))) 0 :=
    (hasStrictFDerivAt_norm_sq 0).hasFDerivAt.const_mul 2
  have hl : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) => 2 • innerSL ℝ y)
      (2 • innerSL ℝ) 0 := (2 • innerSL ℝ).hasFDerivAt
  have h2 := hc.fun_smul hl
  have h2' : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin m) => (2 * ‖y‖ ^ 2) • (2 • innerSL ℝ y)) 0 = 0 := by
    rw [h2.fderiv]
    simp
  rw [hf, laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin m) ℝ)]
  simp only [iteratedFDeriv_two_apply, hfd, h2']
  simp

end OMA.P_mo_184205

open OMA.P_mo_184205

theorem OMA.solution : type_of% @OMA.S_mo_184205.main := by
  intro m hm r hr ⟨C, hC⟩
  have hsm4 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin m) => ‖y‖ ^ 4) := by
    have e : (fun y : EuclideanSpace ℝ (Fin m) => ‖y‖ ^ 4) = fun y => (‖y‖ ^ 2) ^ 2 := by
      funext y
      ring
    rw [e]
    exact (contDiff_norm_sq ℝ).pow 2
  have hsm2 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin m) => ‖y‖ ^ 2) := contDiff_norm_sq ℝ
  have h4 := hC _ hsm4
  have h2 := hC _ hsm2
  rw [lap_four] at h4
  rw [lap_sq] at h2
  have hint : ∀ k : ℕ, ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      (‖r • (u : EuclideanSpace ℝ (Fin m))‖ ^ k - ‖(0 : EuclideanSpace ℝ (Fin m))‖ ^ k)
        ∂((volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere) =
      ((volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere).real Set.univ * (r ^ k - 0 ^ k) := by
    intro k
    have : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        ‖r • (u : EuclideanSpace ℝ (Fin m))‖ ^ k - ‖(0 : EuclideanSpace ℝ (Fin m))‖ ^ k =
          r ^ k - 0 ^ k := by
      intro u
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_zero]
      have hu : ‖(u : EuclideanSpace ℝ (Fin m))‖ = 1 := by simp
      rw [hu, mul_one]
    simp_rw [this]
    rw [integral_const, smul_eq_mul]
  rw [hint] at h4 h2
  have hpos : 0 < ((volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere).real Set.univ := by
    rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
    apply mul_pos (by exact_mod_cast hm)
    exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hr4 : (0 : ℝ) < r ^ 4 - 0 ^ 4 := by
    have := pow_pos hr 4
    simpa using this
  have hC0 : C = 0 := by
    have := h4.symm
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exfalso
      exact (mul_pos hpos hr4).ne' h
  rw [hC0, zero_mul] at h2
  have : (0 : ℝ) < 2 * m := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    linarith
  linarith
