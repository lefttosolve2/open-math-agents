import OMAStatements.S_mo_437443

-- Reduction mo-437443.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_437443_R1

open OMA.S_mo_437443

def H1 : Prop := (¬ (knightGraph 2).Reachable (0, 0, 0) (1, 1, 1))

def H2 : Prop := (¬ (knightGraph 3).Reachable (0, 0, 0) (1, 1, 1))

def H3 : Prop := (∀ q : Fin 4 × Fin 4 × Fin 4, ∃ w : (knightGraph 4).Walk (0, 0, 0) q, w.length ≤ 4)

def H4 : Prop := (∃ q : Fin 4 × Fin 4 × Fin 4, ∀ w : (knightGraph 4).Walk (0, 0, 0) q, 4 ≤ w.length)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_437443.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_437443_R1
