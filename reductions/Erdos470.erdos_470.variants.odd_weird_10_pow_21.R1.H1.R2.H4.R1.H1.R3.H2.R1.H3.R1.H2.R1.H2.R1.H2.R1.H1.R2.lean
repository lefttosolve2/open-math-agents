import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Separate the minimal valuation at five and the two small exceptional excesses. -/
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R2

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → 9 ∣ n → ¬ 4782969 ∣ n →
    5 ∣ n → ¬ 7 ∣ n → ¬ 2187 ∣ n → ¬ 729 ∣ n → n.factorization 3 = 2 → ¬ 25 ∣ n → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → 9 ∣ n → ¬ 4782969 ∣ n →
    5 ∣ n → ¬ 7 ∣ n → ¬ 2187 ∣ n → ¬ 729 ∣ n → n.factorization 3 = 2 → 25 ∣ n →
    ArithmeticFunction.sigma 1 n ≠ 2*n+2 ∧ ArithmeticFunction.sigma 1 n ≠ 2*n+22

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → 9 ∣ n → ¬ 4782969 ∣ n →
    5 ∣ n → ¬ 7 ∣ n → ¬ 2187 ∣ n → ¬ 729 ∣ n → n.factorization 3 = 2 → 25 ∣ n →
    ArithmeticFunction.sigma 1 n ≠ 2*n+2 → ArithmeticFunction.sigma 1 n ≠ 2*n+22 → n.Pseudoperfect

theorem main : H1 → H2 → H3 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 n hn ho ha hd ht hc h9 hcap h5 h7 hv hu he
  by_cases h : 25 ∣ n
  · obtain ⟨hs,hs'⟩ := h2 n hn ho ha hd ht hc h9 hcap h5 h7 hv hu he h
    exact h3 n hn ho ha hd ht hc h9 hcap h5 h7 hv hu he h hs hs'
  · exact h1 n hn ho ha hd ht hc h9 hcap h5 h7 hv hu he h

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R2
