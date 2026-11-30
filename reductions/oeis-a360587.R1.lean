import OMAStatements.S_oeis_a360587
import Mathlib

/-!
Reduction of oeis-a360587: split the digit-2 claim at n = 31 vs n ≥ 33.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a360587_R1

open OMA.S_oeis_a360587

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → 2 ∈ Nat.digits 10 (∏ i ∈ Finset.range 31, (k + i))

def H2 : Prop :=
  ∀ n : ℕ, 33 ≤ n → ∀ k : ℕ, 1 ≤ k →
    2 ∈ Nat.digits 10 (∏ i ∈ Finset.range n, (k + i))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a360587.main := by
  intro h31 hge n hn k hk
  rcases hn with rfl | hn
  · exact h31 k hk
  · exact hge n hn k hk

end OMA.R_oeis_a360587_R1
