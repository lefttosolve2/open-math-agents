import OMAStatements.S_oeis_a251239
import Mathlib

/-!
Reduction of oeis-a251239: split the Yellowstone-prime index claims into the
two conjuncts.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a251239_R1

open OMA.S_oeis_a251239

def H1 : Prop :=
  ∀ n : ℕ, 4 < n →
    Y (first (Nat.nth Nat.Prime (n - 1)) + 2) = Nat.nth Nat.Prime (n - 1)

def H2 : Prop :=
  ∀ n : ℕ, 4 < n →
    ∀ i : ℕ, 1 ≤ i → Y i = Nat.nth Nat.Prime (n - 1) →
      i = first (Nat.nth Nat.Prime (n - 1)) + 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a251239.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a251239_R1
