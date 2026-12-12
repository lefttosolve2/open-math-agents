import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-! Separate the cases according to divisibility by 13, 1323 and 567. -/
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R2

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → 9 ∣ n → ¬ 4782969 ∣ n → ¬ 5 ∣ n →
    7 ∣ n → ¬ 11 ∣ n → 13 ∣ n → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → 9 ∣ n → ¬ 4782969 ∣ n → ¬ 5 ∣ n →
    7 ∣ n → ¬ 11 ∣ n → ¬ 13 ∣ n → 1323 ∣ n → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → 9 ∣ n → ¬ 4782969 ∣ n → ¬ 5 ∣ n →
    7 ∣ n → ¬ 11 ∣ n → ¬ 13 ∣ n → ¬ 1323 ∣ n → 567 ∣ n → n.Pseudoperfect

def H4 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → 9 ∣ n → ¬ 4782969 ∣ n → ¬ 5 ∣ n →
    7 ∣ n → ¬ 11 ∣ n → ¬ 13 ∣ n → ¬ 1323 ∣ n → ¬ 567 ∣ n → n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h k l m n hn ho ha hd h3 hc h9 hm h5 h7 h11
  by_cases ht : 13 ∣ n
  · exact h n hn ho ha hd h3 hc h9 hm h5 h7 h11 ht
  by_cases hu : 1323 ∣ n
  · exact k n hn ho ha hd h3 hc h9 hm h5 h7 h11 ht hu
  by_cases hv : 567 ∣ n
  · exact l n hn ho ha hd h3 hc h9 hm h5 h7 h11 ht hu hv
  · exact m n hn ho ha hd h3 hc h9 hm h5 h7 h11 ht hu hv

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R2
