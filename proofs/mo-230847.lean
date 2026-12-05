import OMAStatements.S_mo_230847

namespace OMA.P_mo_230847

open OMA.S_mo_230847

theorem solution : type_of% @OMA.S_mo_230847.main := by
  intro z w
  have hdet : Matrix.det (Q z w) = ((Complex.normSq z + Complex.normSq w : ℝ) : ℂ) := by
    simp only [Q, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const, mul_neg, sub_neg_eq_add,
      Complex.ofReal_add]
    rw [Complex.mul_conj, Complex.mul_conj]
  refine ⟨hdet, fun hne => ?_⟩
  rw [hdet]
  have hpos : 0 < Complex.normSq z + Complex.normSq w := by
    rcases hne with hz | hw
    · linarith [Complex.normSq_pos.mpr hz, Complex.normSq_nonneg w]
    · linarith [Complex.normSq_nonneg z, Complex.normSq_pos.mpr hw]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

end OMA.P_mo_230847

theorem OMA.solution : type_of% @OMA.S_mo_230847.main :=
  OMA.P_mo_230847.solution
