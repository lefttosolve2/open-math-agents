import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H4_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H1.R1.H4.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H1.R1.H4.R1.H1
-- Credit: @stoyanov-x

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H4_R1_H1_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    512 ∣ n.factorization 65537 →
    (∀ p d : ℕ, p.Prime → p ≠ 2 → p ∣ 65537 ^ n.factorization 65537 + 1 →
      Nat.Coprime d 2 → d ∣ p+1 → ¬ d ∣ n → p ∈ S ∧ Even (n.factorization p)) →
    (¬ 3∣padicValNat 2 n) → (¬ 7∣padicValNat 2 n) → (¬ 43∣padicValNat 2 n) →
    n.factorization 65537%1024=512 → 70657∈S → S.card≤61 →
    n.factorization 70657%64=32 →
    (n.factorization 65537%13312=6656 → 13313∈S ∧ 279553∈S ∧ S.card≤14) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    512 ∣ n.factorization 65537 →
    (∀ p d : ℕ, p.Prime → p ≠ 2 → p ∣ 65537 ^ n.factorization 65537 + 1 →
      Nat.Coprime d 2 → d ∣ p+1 → ¬ d ∣ n → p ∈ S ∧ Even (n.factorization p)) →
    (¬ 3∣padicValNat 2 n) → (¬ 7∣padicValNat 2 n) → (¬ 43∣padicValNat 2 n) →
    n.factorization 65537%1024=512 → 70657∈S → S.card≤61 →
    128 ∣ n.factorization 70657 →
    (n.factorization 65537%13312=6656 → 13313∈S ∧ 279553∈S ∧ S.card≤14) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H4_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hnsq S hS hlarge hprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 hs16 h65537
    h512 h609 hnot3 hnot7 hnot43 he65537 h70657 hcard hbranch h13312
  rcases hbranch with he70657 | h12870657
  · exact (h1 n hn hnsq S hS hlarge hprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 hs16
      h65537 h512 h609 hnot3 hnot7 hnot43 he65537 h70657 hcard he70657 h13312).trans
      (Nat.le_max_left _ _)
  · exact (h2 n hn hnsq S hS hlarge hprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 hs16
      h65537 h512 h609 hnot3 hnot7 hnot43 he65537 h70657 hcard h12870657 h13312).trans
      (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H4_R1_H1_R1
