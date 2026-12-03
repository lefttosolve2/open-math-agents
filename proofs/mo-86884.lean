import OMAStatements.S_mo_86884

namespace OMA.P_mo_86884
open OMA.S_mo_86884

theorem solution :
    (∃ k, loses k 2 {1, 2, 4} {1, 3} = true) ∧ (∃ k, wins k 3 {1, 2, 4} {1, 2} = true) :=
  ⟨⟨6, by decide⟩, ⟨5, by decide⟩⟩

end OMA.P_mo_86884

theorem OMA.solution : type_of% @OMA.S_mo_86884.main := OMA.P_mo_86884.solution
