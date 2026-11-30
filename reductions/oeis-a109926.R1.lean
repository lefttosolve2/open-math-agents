import OMAStatements.S_oeis_a109926
import Mathlib

/-!
Reduction of oeis-a109926: split least-k-with-cnt=n divisible by 3 by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a109926_R1

open OMA.S_oeis_a109926

def H1 : Prop :=
  ∀ n : ℕ, 2 < n → Even n → ∀ k : ℕ, IsLeast {m : ℕ | cnt m = n} k → 3 ∣ k

def H2 : Prop :=
  ∀ n : ℕ, 2 < n → Odd n → ∀ k : ℕ, IsLeast {m : ℕ | cnt m = n} k → 3 ∣ k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a109926.main := by
  intro he ho n hn k hk
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h k hk
  · exact ho n hn h k hk

end OMA.R_oeis_a109926_R1
