import OMAStatements.S_mo_91850

namespace OMA.P_mo_91850

open OMA.S_mo_91850

theorem solution :
    let generator := fun a : ℕ => ∀ b : Fin 7, 0 < b.val → ∃ k : Fin 6, a ^ k.val % 7 = b.val
    (Finset.Icc 1 6).filter generator = {3, 5} ∧
    ((Finset.Icc 1 3).filter generator).card = 1 ∧
    ((Finset.Icc 4 6).filter generator).card = 1 := by
  decide

end OMA.P_mo_91850

theorem OMA.solution : type_of% @OMA.S_mo_91850.main := OMA.P_mo_91850.solution
