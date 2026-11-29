import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2
import Mathlib.Data.Nat.Factorization.Basic

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H2_R2

open scoped Classical
open scoped BigOperators

def H1 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1

def H2 : Prop :=
  ∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H4 : Prop :=
  (∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1) →
  (∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)) →
  (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
  ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
  let b := 2^a * c
  let u := ∏ p ∈ b.primeFactors, (1 + p^b.factorization p)
  let children := fun q => S.filter (fun r => r ∣ 1+q)
  let smaller := fun q => (children q).filter (fun r => ∃ s ∈ children q, r < s)
  let marked := S.biUnion (fun q => (smaller q).image (Prod.mk q))
  let high := marked.filter (fun e => c < e.2)
  let edge := fun x y => x ∈ S ∧ y ∈ S ∧ y ∣ 1+x
  5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
  (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
  u * (∏ p ∈ S, (1 + p)) = (2*b) * (∏ p ∈ S, p) →
  ∀ l : List (ℕ × ℕ), (∀ e ∈ l, e ∈ high) →
  l.IsChain (fun e f => Relation.ReflTransGen edge e.2 f.1 ∧ f.2^2 ≤ e.2) → l.length ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H2_R2
