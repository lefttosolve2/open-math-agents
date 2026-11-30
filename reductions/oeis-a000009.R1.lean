import OMAStatements.S_oeis_a000009
import Mathlib

/-!
Reduction of oeis-a000009: split Zhi-Wei Sun's two partition conjectures.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a000009_R1

open OMA.S_oeis_a000009
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ k : ℕ, ∃ terms : Fin k → ℕ,
    (∀ i, ∃ m : ℕ, 0 < m ∧ terms i = strictPartitionCount m) ∧
    (∑ i, terms i) = n ∧
    (∀ i j, i ≠ j → ¬ terms i ∣ terms j)

def H2 : Prop :=
  ∀ n : ℕ, 7 < n →
    (¬ strictPartitionCount n ∣ partitionCount n) ∧
    (¬ strictPartitionCount n ∣ partitionCount n - 1) ∧
    (¬ strictPartitionCount n ∣ partitionCount n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000009.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a000009_R1
