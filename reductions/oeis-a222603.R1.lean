import OMAStatements.S_oeis_a222603
import Mathlib

/-!
Reduction of oeis-a222603: split practical-number reachability by parity of p.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a222603_R1

open OMA.S_oeis_a222603

def H1 : Prop :=
  ∀ p q : ℕ, Even p → IsPractical p → IsPractical q → H.Reachable p q

def H2 : Prop :=
  ∀ p q : ℕ, Odd p → IsPractical p → IsPractical q → H.Reachable p q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a222603.main := by
  intro he ho p q hp hq
  rcases Nat.even_or_odd p with h | h
  · exact he p q h hp hq
  · exact ho p q h hp hq

end OMA.R_oeis_a222603_R1
