import OMAStatements.S_mo_404249

-- Reduction mo-404249.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_404249_R1

open OMA.S_mo_404249

def H1 : Prop := Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2)) = 16

def H2 : Prop := commutingPairs (Matrix (Fin 2) (Fin 2) (ZMod 2)) = 88

def H3 : Prop := ¬ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∣
        commutingPairs (Matrix (Fin 2) (Fin 2) (ZMod 2))

def H4 : Prop := Fintype.card (Function.End (Fin 2)) = 4 ∧ commutingPairs (Function.End (Fin 2)) = 10 ∧ ¬ Fintype.card (Function.End (Fin 2)) ∣ commutingPairs (Function.End (Fin 2)) ∧ Fintype.card (Function.End (Fin 3)) = 27 ∧ commutingPairs (Function.End (Fin 3)) = 141 ∧ ¬ Fintype.card (Function.End (Fin 3)) ∣ commutingPairs (Function.End (Fin 3))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_404249.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_404249_R1
