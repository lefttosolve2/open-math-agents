import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1

-- Reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R1.H2.R1 of step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R1.H2
-- Credit: @marsrat

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ (n r : ℕ) (ps : List ℕ), n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → n.primeFactors.card = 8 →
    n.primeFactors.sort = 3 :: 7 :: r :: ps →
    n.factorization 3 ≤ 26 → n.factorization 7 ≤ 15 →
    r ≤ (match min (n.factorization 3) 5, min (n.factorization 7) 2 with
      | 1, 1 => 13 | 1, _ => 17 | 2, 1 => 19 | 2, _ => 23
      | 3, 1 => 23 | _, 1 => 29 | _, _ => 31) →
    (11 ∣ n → 13 ∣ n → n.factorization 3 ≤ 3 ∧
      (2 ≤ n.factorization 3 → ∀ p ∈ n.primeFactors, 13 < p → 32 < p) ∧
      (3 ≤ n.factorization 3 → ∀ p ∈ n.primeFactors, 13 < p → 182 < p)) →
    r = 11 → (match ps with | s :: _ => s ≤ 17 | [] => False) →
    n.Pseudoperfect

def H2 : Prop :=
  ∀ (n r : ℕ) (ps : List ℕ), n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → n.primeFactors.card = 8 →
    n.primeFactors.sort = 3 :: 7 :: r :: ps →
    n.factorization 3 ≤ 26 → n.factorization 7 ≤ 15 →
    r ≤ (match min (n.factorization 3) 5, min (n.factorization 7) 2 with
      | 1, 1 => 13 | 1, _ => 17 | 2, 1 => 19 | 2, _ => 23
      | 3, 1 => 23 | _, 1 => 29 | _, _ => 31) →
    (11 ∣ n → 13 ∣ n → n.factorization 3 ≤ 3 ∧
      (2 ≤ n.factorization 3 → ∀ p ∈ n.primeFactors, 13 < p → 32 < p) ∧
      (3 ≤ n.factorization 3 → ∀ p ∈ n.primeFactors, 13 < p → 182 < p)) →
    r = 11 → (match ps with | s :: _ => 19 ≤ s | [] => False) →
    n.Pseudoperfect

def H3 : Prop :=
  ∀ (n r : ℕ) (ps : List ℕ), n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → n.primeFactors.card = 8 →
    n.primeFactors.sort = 3 :: 7 :: r :: ps →
    n.factorization 3 ≤ 26 → n.factorization 7 ≤ 15 →
    r ≤ (match min (n.factorization 3) 5, min (n.factorization 7) 2 with
      | 1, 1 => 13 | 1, _ => 17 | 2, 1 => 19 | 2, _ => 23
      | 3, 1 => 23 | _, 1 => 29 | _, _ => 31) →
    (11 ∣ n → 13 ∣ n → n.factorization 3 ≤ 3 ∧
      (2 ≤ n.factorization 3 → ∀ p ∈ n.primeFactors, 13 < p → 32 < p) ∧
      (3 ≤ n.factorization 3 → ∀ p ∈ n.primeFactors, 13 < p → 182 < p)) →
    r = 13 →
    n.Pseudoperfect

def H4 : Prop :=
  ∀ (n r : ℕ) (ps : List ℕ), n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → n.primeFactors.card = 8 →
    n.primeFactors.sort = 3 :: 7 :: r :: ps →
    n.factorization 3 ≤ 26 → n.factorization 7 ≤ 15 →
    r ≤ (match min (n.factorization 3) 5, min (n.factorization 7) 2 with
      | 1, 1 => 13 | 1, _ => 17 | 2, 1 => 19 | 2, _ => 23
      | 3, 1 => 23 | _, 1 => 29 | _, _ => 31) →
    (11 ∣ n → 13 ∣ n → n.factorization 3 ≤ 3 ∧
      (2 ≤ n.factorization 3 → ∀ p ∈ n.primeFactors, 13 < p → 32 < p) ∧
      (3 ≤ n.factorization 3 → ∀ p ∈ n.primeFactors, 13 < p → 182 < p)) →
    17 ≤ r →
    n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 n r ps hn ho ha hprim hcard hsort ha3 he7 hrcap h1113
  have hsorted : (3 :: 7 :: r :: ps).Pairwise (· < ·) :=
    hsort ▸ List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  have h7r : 7 < r := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 r (by simp)
  have hrmem : r ∈ n.primeFactors := by
    rw [← Finset.mem_sort (r := (· ≤ ·)), hsort]
    simp
  have hrprime : r.Prime := Nat.prime_of_mem_primeFactors hrmem
  have hrodd : Odd r := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hrmem)
  by_cases h11 : r = 11
  · rcases ps with _ | ⟨s, qs⟩
    · have hlen : n.primeFactors.sort.length = 8 := by simpa using hcard
      rw [hsort] at hlen
      simp at hlen
    · have hsmem : s ∈ n.primeFactors := by
        rw [← Finset.mem_sort (r := (· ≤ ·)), hsort]
        simp
      have hsodd : Odd s := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hsmem)
      by_cases hs17 : s ≤ 17
      · exact h1 n r (s :: qs) hn ho ha hprim hcard hsort ha3 he7 hrcap h1113 h11 hs17
      · have hs19 : 19 ≤ s := by
          obtain ⟨k, hk⟩ := hsodd
          omega
        exact h2 n r (s :: qs) hn ho ha hprim hcard hsort ha3 he7 hrcap h1113 h11 hs19
  · by_cases h13 : r = 13
    · exact h3 n r ps hn ho ha hprim hcard hsort ha3 he7 hrcap h1113 h13
    · have h17 : 17 ≤ r := by
        have h9 : r ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ hrprime)
        have h15 : r ≠ 15 := fun h => (by decide : ¬ Nat.Prime 15) (h ▸ hrprime)
        obtain ⟨k, hk⟩ := hrodd
        omega
      exact h4 n r ps hn ho ha hprim hcard hsort ha3 he7 hrcap h1113 h17

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H2_R1
