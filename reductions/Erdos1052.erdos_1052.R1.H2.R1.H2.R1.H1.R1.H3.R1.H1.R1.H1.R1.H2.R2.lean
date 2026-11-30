import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2
-- Credit: @athenasgarden
-- Split on the residue of a = padicValNat 2 n modulo 128. The step already forces
-- a % 32 = 16, so a % 128 is one of 16, 48, 80 or 112; the four hypotheses are the
-- uniform bound in each of those four classes. The classes are genuinely different:
-- a % 128 = 16 or 80 makes a / 16 odd but not divisible by 4 in two distinct ways mod 8,
-- while 48 and 112 give a / 16 = 3 or 7 mod 8, so the Fermat-type prime divisors forced
-- into 2 ^ a + 1 and the order conditions on the members of S differ by class.
-- Proving all four hypotheses proves the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    n.factorization 3967 = 1 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → n.factorization q = 1 →
      q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) → 5057 ≤ q) →
    padicValNat 2 n % 32 = 16 → ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    65537 ∈ S → n.factorization 65537 % 32 = 16 →
    4365089 ∈ S → Even (n.factorization 4365089) →
    38899171806337 ∈ S → 731762088686190817 ∈ S → 4 ≤ S.card →
    padicValNat 2 n % 128 = 16 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    n.factorization 3967 = 1 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → n.factorization q = 1 →
      q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) → 5057 ≤ q) →
    padicValNat 2 n % 32 = 16 → ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    65537 ∈ S → n.factorization 65537 % 32 = 16 →
    4365089 ∈ S → Even (n.factorization 4365089) →
    38899171806337 ∈ S → 731762088686190817 ∈ S → 4 ≤ S.card →
    padicValNat 2 n % 128 = 48 →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    n.factorization 3967 = 1 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → n.factorization q = 1 →
      q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) → 5057 ≤ q) →
    padicValNat 2 n % 32 = 16 → ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    65537 ∈ S → n.factorization 65537 % 32 = 16 →
    4365089 ∈ S → Even (n.factorization 4365089) →
    38899171806337 ∈ S → 731762088686190817 ∈ S → 4 ≤ S.card →
    padicValNat 2 n % 128 = 80 →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    n.factorization 3967 = 1 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → n.factorization q = 1 →
      q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) → 5057 ≤ q) →
    padicValNat 2 n % 32 = 16 → ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    65537 ∈ S → n.factorization 65537 % 32 = 16 →
    4365089 ∈ S → Even (n.factorization 4365089) →
    38899171806337 ∈ S → 731762088686190817 ∈ S → 4 ≤ S.card →
    padicValNat 2 n % 128 = 112 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max (max A1 A2) A3) A4, ?_⟩
  intro n hn hnsq S hS hz hprod h3n h5n h7n h19n h31n h223n h607n h3967n hfact3967 hsmall hlarge ha32 ha3 ha7 h65537 hfact65537 h4365 heven4365 h3889 h7317 hcard
  have h128 : padicValNat 2 n % 128 = 16 ∨ padicValNat 2 n % 128 = 48 ∨ padicValNat 2 n % 128 = 80 ∨ padicValNat 2 n % 128 = 112 := by omega
  rcases h128 with h | h | h | h
  · exact (h1 n hn hnsq S hS hz hprod h3n h5n h7n h19n h31n h223n h607n h3967n hfact3967 hsmall hlarge ha32 ha3 ha7 h65537 hfact65537 h4365 heven4365 h3889 h7317 hcard h).trans (by omega)
  · exact (h2 n hn hnsq S hS hz hprod h3n h5n h7n h19n h31n h223n h607n h3967n hfact3967 hsmall hlarge ha32 ha3 ha7 h65537 hfact65537 h4365 heven4365 h3889 h7317 hcard h).trans (by omega)
  · exact (h3 n hn hnsq S hS hz hprod h3n h5n h7n h19n h31n h223n h607n h3967n hfact3967 hsmall hlarge ha32 ha3 ha7 h65537 hfact65537 h4365 heven4365 h3889 h7317 hcard h).trans (by omega)
  · exact (h4 n hn hnsq S hS hz hprod h3n h5n h7n h19n h31n h223n h607n h3967n hfact3967 hsmall hlarge ha32 ha3 ha7 h65537 hfact65537 h4365 heven4365 h3889 h7317 hcard h).trans (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2
