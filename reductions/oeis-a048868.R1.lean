import OMAStatements.S_oeis_a048868
import Mathlib

/-! # Reduction oeis-a048868.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a048868_R1

open OMA.S_oeis_a048868

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 100 → (((reducedResidues n).filter (fun k => ¬ k.Prime)).card < ((reducedResidues n).filter Nat.Prime).card → Even n)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 0 < n → (((reducedResidues n).filter (fun k => ¬ k.Prime)).card < ((reducedResidues n).filter Nat.Prime).card → Even n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a048868.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a048868_R1
