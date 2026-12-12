import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R1_H1_R41

-- Credit: @billylubanski
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R1_H1_R41_H4_R1

/-- The large prime divisor of 137089^8+1 repeats with restricted exponent. -/
def H1 : Prop := ∀ (n : ℕ) (S : Finset ℕ), n ≠ 0 →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 17 ∣ n → 137089 ∈ S → n.factorization 137089 % 16 = 8 →
    (2794657 ∈ S ∨ 1397329 ∈ S) → 22318364151844200756591470395612513 ∈ S ∧ Even (n.factorization 22318364151844200756591470395612513) ∧ n.factorization 22318364151844200756591470395612513 % 16 ≠ 8

/-- Bound the two-adic valuation in the remaining case. -/

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (3 ∣ n ∨ (Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n ∧
      (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) ∧
      ∀ p ∈ n.primeFactors, p ≠ 2 → (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) →
        n.factorization p = 1 → ∃ c : ℕ, Odd c ∧ p + 1 = 2 ^ c)) →
    (∀ P ∈ n.primeFactors, (∀ q ∈ n.primeFactors, q ≤ P) →
      P ∣ 2 ^ padicValNat 2 n + 1 ∨
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r ∧ P ∣ 1 + r ^ n.factorization r) →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    137089 ∈ S →
    n.factorization 137089 % 16 = 8 → n.factorization 137089 % 112 ≠ 56 →
    2794657 ∣ n → (2794657 ∈ S ∨ 1397329 ∈ S) →
    (22318364151844200756591470395612513 ∈ S ∧ Even (n.factorization 22318364151844200756591470395612513) ∧ n.factorization 22318364151844200756591470395612513 % 16 ≠ 8) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R1_H1_R41.H4 := by
  rintro h1 ⟨A,hA⟩
  refine ⟨A,?_⟩
  intro n hn hf hg hsq S hS hz hu h3 h5 h7 h19 hN h31 hsmall h223 ha hr he he' hf1 hm
  have h17 : ¬ 17 ∣ n := by
    intro h
    have hx := hsmall 17 (by decide) h (by decide)
    norm_num at hx
  have restriction := h1 n S hn.2.ne' (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
    hS hz hu h17 hr he hm
  exact hA n hn hf hg hsq S hS hz hu h3 h5 h7 h19 hN h31 hsmall h223 ha hr he he' hf1 hm restriction
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R1_H1_R41_H4_R1

