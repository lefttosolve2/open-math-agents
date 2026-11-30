import OMAStatements.S_mo_86884

-- Problem: Algorithm on winning strategy of Winner (Simplified card game) (MathOverflow 86884)
-- Credit: @yhay81
-- Finite game search: after playing 2 the opponent loses within 6 moves, after playing 3 the
-- opponent wins within 5 moves; both checked by kernel evaluation.

namespace OMA.P86884

open OMA.S_mo_86884

theorem sol :
    (∃ k, loses k 2 {1, 2, 4} {1, 3} = true) ∧ (∃ k, wins k 3 {1, 2, 4} {1, 2} = true) :=
  ⟨⟨6, by decide +kernel⟩, ⟨5, by decide +kernel⟩⟩

end OMA.P86884

theorem OMA.solution : type_of% @OMA.S_mo_86884.main := OMA.P86884.sol
