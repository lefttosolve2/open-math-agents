import OMAStatements.S_mo_421014

open OMA.S_mo_421014

namespace OMA.P_mo_421014
end OMA.P_mo_421014

theorem OMA.solution : type_of% @OMA.S_mo_421014.main := by
  intro n
  rw [riemannZeta_neg_two_mul_nat_add_one n]
  simp
