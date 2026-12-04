import OMAStatements.S_arxiv_2609_28498

open OMA.S_arxiv_2609_28498 Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_28498.main := by
  intro x y r s ρ a t u hr hρ hx hy _ _ _ _
  let p : Coord := ![r,s,ρ,a]
  let F (q : Coord) := q 0 • x (q 1) - q 2 • y (q 3)
  let A : Matrix (Fin 4) (Fin 4) ℝ := of ![x s,t,y a,u]
  let v : Fin 4 → ℝ := ![1,r,-1,-ρ]
  have dx := hx.hasFDerivAt.comp p (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) p)
  have dy := hy.hasFDerivAt.comp p (hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) p)
  have df := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) p).smul dx).sub
    ((hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) p).smul dy)
  have H : (fderiv ℝ F p).toLinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4)) =
      of (fun i j => v j * A.transpose i j) := by
    have he : fderiv ℝ F p = _ := df.fderiv
    rw [he]
    ext i j
    fin_cases j <;> simp [p,v,A,LinearMap.toMatrix_apply,Pi.single_apply,Function.comp_def,
      ContinuousLinearMap.toSpanSingleton_apply]
  change |((fderiv ℝ F p).toLinearMap.toMatrix _ _).det| = r * ρ * |A.det|
  rw [H,det_mul_row,det_transpose]
  simp [v,Fin.prod_univ_succ,abs_mul,abs_of_pos hr,abs_of_pos hρ,mul_assoc]
