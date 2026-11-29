import OMAStatements.S_mo_360289

open OMA.S_mo_360289

namespace OMA.S_mo_360289.Aux

theorem det_prod (lam : ℂ) (l : List (ℝ × ℝ)) :
    ((l.map fun p => Amat lam p.1 p.2).prod).det = (l.map fun p => (p.2 : ℂ)).prod := by
  induction l with
  | nil => simp
  | cons p t ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.det_mul, ih]
    congr 1
    simp [Amat, Matrix.det_fin_two_of]

end OMA.S_mo_360289.Aux

theorem OMA.solution : type_of% @OMA.S_mo_360289.main := by
  intro lam _ _ l _
  exact OMA.S_mo_360289.Aux.det_prod lam l
