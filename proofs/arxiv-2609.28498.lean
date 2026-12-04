import OMAStatements.S_arxiv_2609_28498
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_28498.main := by
  intro x y r s ρ a t u hr hρ hx hy _ _ _ _
  set p0 : Fin 4 → ℝ := ![r, s, ρ, a] with hp0
  let P : Fin 4 → ((Fin 4 → ℝ) →L[ℝ] ℝ) := fun k => ContinuousLinearMap.proj k
  have hX : HasFDerivAt (fun p : Fin 4 → ℝ => x (p 1))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) t).comp (P 1)) p0 :=
    hx.hasFDerivAt.comp p0 (P 1).hasFDerivAt
  have hY : HasFDerivAt (fun p : Fin 4 → ℝ => y (p 3))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) u).comp (P 3)) p0 :=
    hy.hasFDerivAt.comp p0 (P 3).hasFDerivAt
  have hF := ((P 0).hasFDerivAt.smul hX).sub ((P 2).hasFDerivAt.smul hY)
  have hF' : HasFDerivAt (fun p : Fin 4 → ℝ => p 0 • x (p 1) - p 2 • y (p 3))
      ((P 0 p0 • (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) t).comp (P 1) +
          (P 0).smulRight (x (p0 1))) -
        (P 2 p0 • (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) u).comp (P 3) +
          (P 2).smulRight (y (p0 3)))) p0 := hF
  unfold OMA.S_arxiv_2609_28498.jacobian
  rw [hF'.fderiv]
  set N : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![x s, t, y a, u] with hN
  have hM : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4))
      ((P 0 p0 • (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) t).comp (P 1) +
          (P 0).smulRight (x (p0 1))) -
        (P 2 p0 • (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) u).comp (P 3) +
          (P 2).smulRight (y (p0 3)))).toLinearMap =
      N.transpose * Matrix.diagonal ![1, r, -1, -ρ] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases j <;> simp [P, hp0, hN, Matrix.mul_apply, Matrix.diagonal, Pi.single_apply,
      Fin.sum_univ_four] <;> ring
  have hX : (∏ i, (![1, r, -1, -ρ] : Fin 4 → ℝ) i) = r * ρ := by
    first
      | (simp [Fin.prod_univ_four]; done)
      | (simp [Fin.prod_univ_four]; ring)
  rw [hM, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, hX, mul_comm, abs_mul,
    abs_of_pos (mul_pos hr hρ)]
