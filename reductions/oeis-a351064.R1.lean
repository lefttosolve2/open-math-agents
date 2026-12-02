import OMAStatements.S_oeis_a351064
import Mathlib

open OMA.S_oeis_a351064

namespace OMA.R_oeis_a351064_R1

/-- Finitary part: for every n with 0 < n and n <= 71 the characterization holds. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 71 →
    ((HasRepresentation n 5 ∧ ∀ m : ℕ, m < 5 → ¬ HasRepresentation n m) ↔
      n ∈ ({15, 23, 55, 62, 71} : Finset ℕ))

/-- Asymptotic part: no n > 71 needs five distinct-exponent summands. -/
def H2 : Prop :=
  ∀ n : ℕ, 71 < n →
    ¬ (HasRepresentation n 5 ∧ ∀ m : ℕ, m < 5 → ¬ HasRepresentation n m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351064.main := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 71
  · exact h1 n hn hle
  · have hgt : 71 < n := by omega
    have hnot : n ∉ ({15, 23, 55, 62, 71} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      omega
    exact iff_of_false (h2 n hgt) (by simpa using hnot)

end OMA.R_oeis_a351064_R1
