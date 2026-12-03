import OMAStatements.S_mo_298082

namespace OMA.P_mo_298082

theorem solution : type_of% @OMA.S_mo_298082.main := by
  intro X _ _ _ μ x c exponent
  have hzero : ∀ y : X, (c + c - 2 * c) / (dist x y) ^ exponent = 0 := fun y => by
    rw [show c + c - 2 * c = 0 by ring, zero_div]
  simp_rw [hzero]
  simp

end OMA.P_mo_298082

theorem OMA.solution : type_of% @OMA.S_mo_298082.main :=
  OMA.P_mo_298082.solution
