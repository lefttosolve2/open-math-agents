import OMAStatements.S_oeis_a371511
import Mathlib

/-!
Reduction of oeis-a371511: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a371511_R1

open OMA.S_oeis_a371511

def H1 : Prop := ∀ n : ℕ, 3 < n → Even n → (Nat.digits n (a n)).sum =
      if n % 4 = 3 then 2 + (n - 2) * (n - 1) / 2 else 1 + (n - 2) * (n - 1) / 2

def H2 : Prop := ∀ n : ℕ, 3 < n → Odd n → (Nat.digits n (a n)).sum =
      if n % 4 = 3 then 2 + (n - 2) * (n - 1) / 2 else 1 + (n - 2) * (n - 1) / 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a371511.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a371511_R1
