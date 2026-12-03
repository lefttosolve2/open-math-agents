import OMAStatements.S_mo_97949

namespace OMA.P_mo_97949

open OMA.S_mo_97949

theorem solution : ∀ (A : Type) (u v : Fin 2 → A),
    ∃! w : Fin 2 → A, adj u w ∧ adj w v := by
  intro A u v
  let w0 : Fin 2 → A := ![u 1, v 0]
  refine ⟨w0, ⟨⟨![u 0, u 1, v 0], rfl, rfl, rfl, rfl⟩,
    ⟨![u 1, v 0, v 1], rfl, rfl, rfl, rfl⟩⟩, ?_⟩
  rintro w ⟨⟨t1, _, ht11, ht12, _⟩, ⟨t2, _, ht21, ht22, _⟩⟩
  ext i
  fin_cases i
  · exact (ht12.symm.trans ht11)
  · exact (ht21.symm.trans ht22)

end OMA.P_mo_97949

theorem OMA.solution : type_of% @OMA.S_mo_97949.main := OMA.P_mo_97949.solution
