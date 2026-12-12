import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R1

-- Reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R1.H2.R1 of step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R1.H2
-- Credit: @marsrat

/-! Split the nine-prime branch with second prime 7 by r and e = factorization 3. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 9 →
    ∀ (r s : ℕ) (tail : List ℕ), n.primeFactors.sort = 3 :: 7 :: r :: s :: tail →
    let e := n.factorization 3
    1 ≤ e → e ≤ 23 →
    r ≤ (if e = 1 then 17 else if e = 2 then 29 else if e = 3 then 37 else 41) →
    (e = 1 → (r = 11 ∧ s ≤ 29) ∨ (r = 13 ∧ s ≤ 23) ∨ (r = 17 ∧ s = 19)) →
    (11 ∣ n → 13 ∣ n → e ≤ 3 ∧ (e = 3 → n.factorization 7 = 1)) →
    r = 11 → e = 1 →
    n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 9 →
    ∀ (r s : ℕ) (tail : List ℕ), n.primeFactors.sort = 3 :: 7 :: r :: s :: tail →
    let e := n.factorization 3
    1 ≤ e → e ≤ 23 →
    r ≤ (if e = 1 then 17 else if e = 2 then 29 else if e = 3 then 37 else 41) →
    (e = 1 → (r = 11 ∧ s ≤ 29) ∨ (r = 13 ∧ s ≤ 23) ∨ (r = 17 ∧ s = 19)) →
    (11 ∣ n → 13 ∣ n → e ≤ 3 ∧ (e = 3 → n.factorization 7 = 1)) →
    r = 11 → 2 ≤ e →
    n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 9 →
    ∀ (r s : ℕ) (tail : List ℕ), n.primeFactors.sort = 3 :: 7 :: r :: s :: tail →
    let e := n.factorization 3
    1 ≤ e → e ≤ 23 →
    r ≤ (if e = 1 then 17 else if e = 2 then 29 else if e = 3 then 37 else 41) →
    (e = 1 → (r = 11 ∧ s ≤ 29) ∨ (r = 13 ∧ s ≤ 23) ∨ (r = 17 ∧ s = 19)) →
    (11 ∣ n → 13 ∣ n → e ≤ 3 ∧ (e = 3 → n.factorization 7 = 1)) →
    r = 13 →
    n.Pseudoperfect

def H4 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 9 →
    ∀ (r s : ℕ) (tail : List ℕ), n.primeFactors.sort = 3 :: 7 :: r :: s :: tail →
    let e := n.factorization 3
    1 ≤ e → e ≤ 23 →
    r ≤ (if e = 1 then 17 else if e = 2 then 29 else if e = 3 then 37 else 41) →
    (e = 1 → (r = 11 ∧ s ≤ 29) ∨ (r = 13 ∧ s ≤ 23) ∨ (r = 17 ∧ s = 19)) →
    (11 ∣ n → 13 ∣ n → e ≤ 3 ∧ (e = 3 → n.factorization 7 = 1)) →
    17 ≤ r →
    n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 n hn ho ha hprim hcard r s tail hsort e he1 he23 hrcap he1r h1113
  have hsorted : (3 :: 7 :: r :: s :: tail).Pairwise (· < ·) :=
    hsort ▸ List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  have h7r : 7 < r := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 r (by simp)
  have hrmem : r ∈ n.primeFactors := by
    rw [← Finset.mem_sort (r := (· ≤ ·)), hsort]
    simp
  have hrprime : r.Prime := Nat.prime_of_mem_primeFactors hrmem
  have hrodd : Odd r := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hrmem)
  by_cases h11 : r = 11
  · by_cases heq1 : n.factorization 3 = 1
    · exact h1 n hn ho ha hprim hcard r s tail hsort he1 he23 hrcap he1r h1113 h11 heq1
    · have h2e : 2 ≤ n.factorization 3 := by omega
      exact h2 n hn ho ha hprim hcard r s tail hsort he1 he23 hrcap he1r h1113 h11 h2e
  · by_cases h13 : r = 13
    · exact h3 n hn ho ha hprim hcard r s tail hsort he1 he23 hrcap he1r h1113 h13
    · have h17 : 17 ≤ r := by
        have h9 : r ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ hrprime)
        have h15 : r ≠ 15 := fun h => (by decide : ¬ Nat.Prime 15) (h ▸ hrprime)
        obtain ⟨k, hk⟩ := hrodd
        omega
      exact h4 n hn ho ha hprim hcard r s tail hsort he1 he23 hrcap he1r h1113 h17

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R1_H2_R1
