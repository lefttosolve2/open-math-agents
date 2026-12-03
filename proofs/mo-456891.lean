import OMAStatements.S_mo_456891

namespace OMA.P_mo_456891

theorem solution : type_of% @OMA.S_mo_456891.main := by
  intro G _ _ f
  have hinner : ∀ x : G, ∑ y : G, f (x + y) = ∑ z : G, f z := fun x =>
    Equiv.sum_comp (Equiv.addLeft x) f
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end OMA.P_mo_456891

theorem OMA.solution : type_of% @OMA.S_mo_456891.main :=
  OMA.P_mo_456891.solution
