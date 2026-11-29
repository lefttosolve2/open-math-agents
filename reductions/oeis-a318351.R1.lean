import OMAStatements.S_oeis_a318351
import Mathlib

namespace OMA.R_oeis_a318351_R1

open OMA.S_oeis_a318351

/-- Uniform witness bound: some B bounds an odd prime start with prime window sum, for every n. -/
def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, ∃ p : ℕ, p ≤ B ∧ p.Prime ∧ p ≠ 2 ∧
    (∑ j ∈ Finset.range (2 * n + 1), Nat.nth Nat.Prime (Nat.primeCounting' p + j)).Prime

/-- a n is at most any odd prime start whose window sum is prime. -/
def H2 : Prop := ∀ n p : ℕ, p.Prime → p ≠ 2 →
    (∑ j ∈ Finset.range (2 * n + 1), Nat.nth Nat.Prime (Nat.primeCounting' p + j)).Prime →
    a n ≤ p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a318351.main := by
  intro h1 h2
  obtain ⟨B, hB⟩ := h1
  refine ⟨B, fun n => ?_⟩
  obtain ⟨p, hpB, hp, hp2, hs⟩ := hB n
  exact (h2 n p hp hp2 hs).trans hpB

end OMA.R_oeis_a318351_R1
