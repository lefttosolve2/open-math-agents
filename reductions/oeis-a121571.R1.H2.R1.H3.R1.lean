import OMAReductions.R_oeis_a121571_R1_H2_R1

/-! Divide the remaining finite coverage problem for sums of distinct prime fourth powers by cardinality. Each certificate gives representations of an entire quotient interval. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a121571_R1_H2_R1_H3_R1
open Finset

def H1 : Prop := ∀ q : ℕ, 1417710522 ≤ q → q ≤ 1528486176 → ∃ s : Finset ℕ, (∀ p ∈ s,p.Prime ∧ 7 ≤ p) ∧ (s.card=5 ∨ s.card=70) ∧ (∑ p ∈ s,p^4)=240*q+s.card

def H2 : Prop := ∀ q : ℕ, 1417710522 ≤ q → q ≤ 1659379393 → ∃ s : Finset ℕ, (∀ p ∈ s,p.Prime ∧ 7 ≤ p) ∧ (s.card=6 ∨ s.card=71) ∧ (∑ p ∈ s,p^4)=240*q+s.card

def H3 : Prop := ∀ q : ℕ, 1417710521 ≤ q → q ≤ 1803159181 → ∃ s : Finset ℕ, (∀ p ∈ s,p.Prime ∧ 7 ≤ p) ∧ (s.card=7 ∨ s.card=72) ∧ (∑ p ∈ s,p^4)=240*q+s.card

def H4 : Prop := ∀ q : ℕ, 1417710521 ≤ q → q ≤ 1949626369 → ∃ s : Finset ℕ, (∀ p ∈ s,p.Prime ∧ 7 ≤ p) ∧ (s.card=8 ∨ s.card=73) ∧ (∑ p ∈ s,p^4)=240*q+s.card

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H2_R1.H3 := by
  intro h5 h6 h7 h8 k q lo hi l r
  interval_cases k <;> first | exact h5 q l r | exact h6 q l r | exact h7 q l r | exact h8 q l r
end OMA.R_oeis_a121571_R1_H2_R1_H3_R1
