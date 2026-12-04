import OMAStatements.S_arxiv_2610_40235

open OMA.S_arxiv_2610_40235

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_40235.main := by
  intro p hp ho
  let x := monomial p 1 0
  let u := monomial p (-1) 0
  let y := monomial p 0 1
  let v := monomial p 0 (-1)
  have hx : x * u = 1 := by
    simp [x, u, monomial, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
    rfl
  have hy : y * v = 1 := by
    simp [y, v, monomial, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
    rfl
  have hc : (y-v)*(u-x) - (u*y+u+y-1)*(-(x*v)-x-v+1) = (4 : Laurent p) := by
    linear_combination (y*v+y+v+1)*hx + (u+x+2)*hy
  have hadj : chiralAdjugate p = (chiral p).adjugate := by
    unfold chiralAdjugate chiral
    rw [Matrix.adjugate_fin_two_of]
    congr 1
    ring
  have hdet : (chiral p).det = (4 : Laurent p) := by
    unfold chiral
    rw [Matrix.det_fin_two_of]
    exact hc
  rw [hadj, Matrix.mul_adjugate, Matrix.adjugate_mul, hdet]
  have h4 := Nat.cast_smul_eq_nsmul (Laurent p) 4
    (1 : Matrix (Fin 2) (Fin 2) (Laurent p))
  exact ⟨h4, h4⟩
