import OMAStatements.S_oeis_a268790
import Mathlib

/-!
Reduction of oeis-a268790: split prime-magic-sum existence for p > 859 by parity of p.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a268790_R1

open OMA.S_oeis_a268790

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 859 < p → Even p → ∃ M : Fin 3 → Fin 3 → ℕ, IsPrimeMagic M (3 * p)

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 859 < p → Odd p → ∃ M : Fin 3 → Fin 3 → ℕ, IsPrimeMagic M (3 * p)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268790.main := by
  intro he ho p hp hgt
  rcases Nat.even_or_odd p with h | h
  · exact he p hp hgt h
  · exact ho p hp hgt h

end OMA.R_oeis_a268790_R1
