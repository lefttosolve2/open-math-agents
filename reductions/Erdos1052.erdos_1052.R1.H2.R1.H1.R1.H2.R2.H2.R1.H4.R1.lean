import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1.H4.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1.H4
-- Credit: @John-A-McMahon

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H4_R1

-- H1 (sieve on a = v2(n)): for the z = 17 unitary perfect numbers with a = 4 mod 8 and 11 | n,
-- no prime l in the list divides a. For each l an explicit prime r of 2^(4l)+1 (r != 17)
-- is a simple prime of n whose r + 1 is divisible by 3 (second supplier of 3 next to 11)
-- or by a square 11^2 or 5^2.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    padicValNat 2 n % 8 = 4 →
    11 ∣ n →
    ∀ l ∈ ({3, 11, 17, 19, 29, 31, 41, 59, 61, 67, 71, 79, 103, 109, 113} : Finset ℕ),
      ¬ l ∣ padicValNat 2 n

-- H2: the parent H4 with the extra sieve premise that no listed prime divides a.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 64 = 0 →
    padicValNat 2 n % 8 = 4 →
    ¬ 5 ∣ n →
    (∀ q ∈ ({3, 7, 11, 13, 31} : Finset ℕ), q ∣ n) →
    ((43 ∣ n ∧ 61 ∣ n) ∨ (43 ∣ n ∧ 67 ∣ n) ∨ (61 ∣ n ∧ 67 ∣ n)) →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization 17 = d * w →
      Nat.Coprime w (1 + 17 ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 17 ∧ r ∣ (b * (1 + 17 ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 17 ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → ¬ q * q ∣ b * (1 + 17 ^ d) * ∏ p ∈ F, (p + 1)) →
    (∀ l ∈ ({3, 11, 17, 19, 29, 31, 41, 59, 61, 67, 71, 79, 103, 109, 113} : Finset ℕ),
      ¬ l ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1.H4 := by
  rintro h1 ⟨A, h2⟩
  refine ⟨A, ?_⟩
  intro n hn hs he64 ha h5 hfixed hpairs hclean
  have h11 : 11 ∣ n := hfixed 11 (by decide)
  exact h2 n hn hs he64 ha h5 hfixed hpairs hclean (h1 n hn hs ha h11)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H4_R1
