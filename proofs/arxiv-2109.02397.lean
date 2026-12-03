import OMAStatements.S_arxiv_2109_02397
import Mathlib

open Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_02397.main := by
  intro φ ψ x hφ hψ hn
  have hn1 : ‖φ x‖ = 1 := hn.self_of_nhds
  have hu : HasFDerivAt (fun y => Real.exp (ψ y) • φ y)
      (Real.exp (ψ x) • fderiv ℝ φ x + (Real.exp (ψ x) • fderiv ℝ ψ x).smulRight (φ x)) x :=
    (hψ.hasFDerivAt.exp).smul hφ.hasFDerivAt
  rw [hu.fderiv]
  have h1 := hφ.hasFDerivAt.inner ℝ hφ.hasFDerivAt
  have h0 : HasFDerivAt (fun y => inner ℝ (φ y) (φ y)) (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x := by
    refine (hasFDerivAt_const (1:ℝ) x).congr_of_eventuallyEq ?_
    filter_upwards [hn] with y hy
    rw [real_inner_self_eq_norm_sq, hy]; norm_num
  have hz : ∀ v, inner ℝ (φ x) (fderiv ℝ φ x v) = 0 := by
    intro v
    have := congrArg (fun L => L v) (h1.unique h0)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.zero_apply] at this
    rw [real_inner_comm (φ x) (fderiv ℝ φ x v)] at this
    linarith
  have hz0 := hz (EuclideanSpace.single 0 1)
  have hz1 := hz (EuclideanSpace.single 1 1)
  have hnn : inner ℝ (φ x) (φ x) = 1 := by rw [real_inner_self_eq_norm_sq, hn1]; norm_num
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at hz0 hz1 hnn
  rw [norm_smul, hn1]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Fin.sum_univ_two, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  linear_combination (Real.exp (ψ x)) ^ 2 * ((fderiv ℝ ψ x (EuclideanSpace.single 0 1)) ^ 2 +
      (fderiv ℝ ψ x (EuclideanSpace.single 1 1)) ^ 2) * hnn +
    2 * (Real.exp (ψ x)) ^ 2 * (fderiv ℝ ψ x (EuclideanSpace.single 0 1)) * hz0 +
    2 * (Real.exp (ψ x)) ^ 2 * (fderiv ℝ ψ x (EuclideanSpace.single 1 1)) * hz1
