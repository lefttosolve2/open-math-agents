import OMAStatements.S_oeis_a341654
import Mathlib

/-!
Reduction of oeis-a341654: split the negative T(n,k) claim by residue of n mod 4.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a341654_R1

open OMA.S_oeis_a341654

def H1 : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → Even n → Even k → n % 4 = 0 → (n, k) ≠ (2, 2) → T n k < 0

def H2 : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → Even n → Even k → n % 4 = 2 → (n, k) ≠ (2, 2) → T n k < 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a341654.main := by
  intro h0 h2 n k hn hk hen hek hne
  have he : n % 2 = 0 := Nat.even_iff.mp hen
  have : n % 4 = 0 ∨ n % 4 = 2 := by omega
  rcases this with h | h
  · exact h0 n k hn hk hen hek h hne
  · exact h2 n k hn hk hen hek h hne

end OMA.R_oeis_a341654_R1
