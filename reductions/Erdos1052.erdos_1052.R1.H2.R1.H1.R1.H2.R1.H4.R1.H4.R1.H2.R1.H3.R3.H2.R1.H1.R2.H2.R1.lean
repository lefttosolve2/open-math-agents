import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3.H2.R1.H1.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3.H2.R1.H1.R2.H2
-- Credit: @athenasgarden
-- Splits the step by the next bit of the exponent of 257. The step already fixes
-- e = n.factorization 257 with e % 1048576 = 524288, so e is 524288 times an odd
-- number. That odd quotient is 1 or 3 modulo 4, so e % 2097152 is 524288 or
-- 1572864 and no other case is possible. The two classes are genuinely different
-- problems. In the first class 257 ^ 524288 + 1 divides 257 ^ e + 1 through a
-- quotient that is 1 modulo 4, while in the second class the quotient is 3 modulo
-- 4 and 257 ^ e + 1 also picks up the forced divisors of 257 ^ (3 * 524288) + 1,
-- whose prime factors have order exactly 3 * 2 ^ 20 modulo the forced factor and
-- cannot divide 257 ^ 524288 + 1. The parent reduction excluded exact valuations
-- of this exponent one bit at a time; this split continues that sieve one bit
-- deeper, and the obstructions available against large prime divisors of the
-- 257-component differ between the two classes. Proving the uniform bound on
-- padicValNat 2 n in each class separately proves the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R1

def H1 : Prop :=
∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 →
    padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → 19 ∣ n → 31 ∣ n →
    ¬ 37 ∣ n → ¬ 61 ∣ n → ¬ 127 ∣ n → ¬ 151 ∣ n → 223 ∣ n → 1783 ∣ n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ n →
      q ∉ ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ) → 651 ≤ q) →
    (∀ r ∈ ({163, 173, 191, 193, 211, 223, 227, 229} : Finset ℕ),
      padicValNat 2 n % (16 * r) ≠ 8 * r) →
    n.factorization 257 % 1048576 = 524288 →
    n.factorization 257 % 2097152 = 524288 → padicValNat 2 n ≤ A

def H2 : Prop :=
∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 →
    padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → 19 ∣ n → 31 ∣ n →
    ¬ 37 ∣ n → ¬ 61 ∣ n → ¬ 127 ∣ n → ¬ 151 ∣ n → 223 ∣ n → 1783 ∣ n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ n →
      q ∉ ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ) → 651 ≤ q) →
    (∀ r ∈ ({163, 173, 191, 193, 211, 223, 227, 229} : Finset ℕ),
      padicValNat 2 n % (16 * r) ≠ 8 * r) →
    n.factorization 257 % 1048576 = 524288 →
    n.factorization 257 % 2097152 = 1572864 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n hp hu hf32 ha16 ha24 h3 h5 h7 hn13 h19 h31 hn37 hn61 hn127 hn151 h223 h1783 hq hr he => ?_⟩
  by_cases hcase : n.factorization 257 % 2097152 = 524288
  · exact (h1 n hp hu hf32 ha16 ha24 h3 h5 h7 hn13 h19 h31 hn37 hn61 hn127 hn151 h223 h1783 hq hr he hcase).trans (le_max_left _ _)
  · have h2res : n.factorization 257 % 2097152 = 1572864 := by omega
    exact (h2 n hp hu hf32 ha16 ha24 h3 h5 h7 hn13 h19 h31 hn37 hn61 hn127 hn151 h223 h1783 hq hr he h2res).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R1
