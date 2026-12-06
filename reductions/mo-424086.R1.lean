import OMAStatements.S_mo_424086

-- Reduction mo-424086.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_424086_R1

open OMA.S_mo_424086

def H1 : Prop := (∀ q ∈ pairs, q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.1 ≠ q.2)

def H2 : Prop := (∀ i j : Fin 12, partial_ i = partial_ j → i = j)

def H3 : Prop := (∀ g : Equiv.Perm (Fin 4), Equiv.Perm.sign g = 1 → ∃ k : Fin 12, partial_ k = g)

def H4 : Prop := (∀ k : Fin 12, Equiv.Perm.sign (partial_ k) = 1) ∧ partial_ 12 = 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_424086.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_424086_R1
