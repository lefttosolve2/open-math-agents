import OMAStatements.S_mo_462876

namespace D8PrimitiveBinary
open OMA.S_mo_462876
lemma whole : (∀ i j,0 < A i j) ∧
    A.charpoly=Polynomial.X*(Polynomial.X-Polynomial.C 2) := by
  constructor
  · intro i j;fin_cases i <;> fin_cases j <;> norm_num [A]
  · rw [Matrix.charpoly_fin_two]
    norm_num [A,Matrix.trace,Matrix.det_fin_two,Fin.sum_univ_succ]
    ring
end D8PrimitiveBinary

theorem OMA.solution : type_of% @OMA.S_mo_462876.main := D8PrimitiveBinary.whole
