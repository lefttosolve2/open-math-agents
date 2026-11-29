import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R3
import Mathlib

/-!
# 4-Hypothesis Structural Decomposition (`R1`) for `Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R3.H2`
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R3_H2_R1


open Finset
open scoped BigOperators

/-- First unconditional invariant (`H1`). -/
def H1 : Prop :=
  ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)

/-- Second unconditional invariant (`H2`). -/
def H2 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1

/-- Third unconditional invariant (`H3`). -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

/-- Target step equipped with `H1`, `H2`, and `H3` (`H4`). -/
def H4 : Prop :=
  (∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)) →
  (∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1) →
  (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
  c.primeFactors.card = 1 → c ≠ 9 →
  ∃ M : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
  let b := 2 ^ a * c
  let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
  5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
  (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
  u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
  ∀ r ∈ c.primeFactors,
  (S.filter (fun p => ¬ r ∣ 1 + p ∧ ordCompl[2] (1 + p) ≠ 1 ∧
  (ordCompl[2] (1 + p)).minFac ∈ S ∧
  2 * (ordCompl[2] (1 + p)).minFac ≤ 1 + p ∧
  ∀ s ∈ S.erase p, ¬ (ordCompl[2] (1 + p)).minFac ∣ 1 + s)).card ≤ M

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R3.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R3_H2_R1
