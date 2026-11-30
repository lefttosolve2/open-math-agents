import OMAStatements.S_oeis_a077362
import Mathlib

/-!
Reduction of oeis-a077362: split existence of an n-digit good prime ending in 7
into the two conjuncts.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a077362_R1

open OMA.S_oeis_a077362

def H1 : Prop := ∀ n : ℕ, 2 < n → a n ≠ 0

def H2 : Prop := ∀ n : ℕ, 2 < n → a n % 10 = 7

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a077362.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a077362_R1
