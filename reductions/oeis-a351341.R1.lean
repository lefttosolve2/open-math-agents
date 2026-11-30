import OMAStatements.S_oeis_a351341
import Mathlib

/-!
Reduction of oeis-a351341: split Zhi-Wei Sun's three Diophantine conjectures.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a351341_R1

open OMA.S_oeis_a351341

def H1 : Prop :=
  ∀ k ∈ ({4, 5} : Finset ℕ), ∀ n : ℤ, ∃ x y z w : ℕ,
    n = (x : ℤ) ^ k + (y : ℤ) ^ k - ((z : ℤ) ^ 3 + (w : ℤ) ^ 3)

def H2 : Prop :=
  ∀ k ∈ ({4, 5, 6, 7} : Finset ℕ), ∀ n : ℤ, ∃ x y z w : ℕ,
    n = (x : ℤ) ^ k + (y : ℤ) ^ k - ((z : ℤ) ^ 2 + (w : ℤ) ^ 2)

def H3 : Prop :=
  ∀ k : ℕ, 3 < k → ∀ x y z w : ℕ, x ^ k + y ^ k ≠ z ^ k + w ^ k + 3

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a351341.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a351341_R1
