import OMAStatements.S_oeis_a224480
import Mathlib

/-!
Reduction of oeis-a224480: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a224480_R1

open OMA.S_oeis_a224480

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ q : ℕ, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧
    Irreducible ((P n).map (Int.castRingHom (ZMod q)))

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ q : ℕ, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧
    Irreducible ((P n).map (Int.castRingHom (ZMod q)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a224480.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a224480_R1
