import OMAStatements.S_arxiv_2609_28498
import Mathlib

open OMA.S_arxiv_2609_28498

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_28498.main := by
  intro x y r s ρ a t u hr hρ hx hy _ _ _ _
  let P : Coord := ![r,s,ρ,a]
  let L (i : Fin 4) : Coord →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h (i : Fin 4) : HasFDerivAt (fun z : Coord => z i) (L i) P := hasFDerivAt_apply i P
  have hx' : HasFDerivAt x (ContinuousLinearMap.toSpanSingleton ℝ t) (P 1) := hx.hasFDerivAt
  have hy' : HasFDerivAt y (ContinuousLinearMap.toSpanSingleton ℝ u) (P 3) := hy.hasFDerivAt
  have hxc : HasFDerivAt (fun z : Coord => x (z 1))
      ((ContinuousLinearMap.toSpanSingleton ℝ t).comp (L 1)) P := by
    convert hx'.comp P (h 1) using 1 <;> rfl
  have hyc : HasFDerivAt (fun z : Coord => y (z 3))
      ((ContinuousLinearMap.toSpanSingleton ℝ u).comp (L 3)) P := by
    convert hy'.comp P (h 3) using 1 <;> rfl
  have H := ((h 0).smul hxc).sub ((h 2).smul hyc)
  have H2 : HasFDerivAt (fun z : Coord => z 0 • x (z 1) - z 2 • y (z 3))
      (P 0 • ContinuousLinearMap.toSpanSingleton ℝ t ∘SL L 1 + (L 0).smulRight (x (P 1)) -
      (P 2 • ContinuousLinearMap.toSpanSingleton ℝ u ∘SL L 3 + (L 2).smulRight (y (P 3)))) P := by
    simpa [Function.comp_def] using H
  unfold jacobian
  rw [H2.fderiv]
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![x s,t,y a,u]
  let c : Fin 4 → ℝ := ![1,r,-1,-ρ]
  have hm : (P 0 • ContinuousLinearMap.toSpanSingleton ℝ t ∘SL L 1 + (L 0).smulRight (x (P 1)) -
      (P 2 • ContinuousLinearMap.toSpanSingleton ℝ u ∘SL L 3 + (L 2).smulRight (y (P 3)))).toLinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4)) = (Matrix.diagonal c * A).transpose := by
    ext i j
    fin_cases j <;>
      simp [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, Pi.single_apply, L, P, A, c,
        Matrix.transpose_apply, Matrix.diagonal_mul,
        ContinuousLinearMap.toSpanSingleton_apply]
  rw [hm, Matrix.det_transpose, Matrix.det_mul, Matrix.det_diagonal, abs_mul]
  simp [c, Fin.prod_univ_four, abs_mul, abs_of_pos hr, abs_of_pos hρ, A]
