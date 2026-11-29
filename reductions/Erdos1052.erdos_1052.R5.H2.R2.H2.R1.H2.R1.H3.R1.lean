import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R1_H2_R1_H3_R1

-- At an odd prime the order of the base is 2d. Since q does not
-- divide q - 1, only the cyclotomic factor of that order can supply q.
def H1 : Prop :=
  ∀ p e q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + p ^ e →
    Nat.ModEq (q ^ 2) (p ^ (q - 1)) 1 →
    ∃ d : ℕ, 0 < d ∧ d ∣ e ∧ Odd (e / d) ∧ 2 * d ∣ q - 1 ∧
      (q : ℤ) ^ 2 ∣ (Polynomial.cyclotomic (2 * d) ℤ).eval (p : ℤ)

-- The order-two contribution comes from square factors of p + 1.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    ∀ p ∈ n.primeFactors, Odd (n.factorization p) →
      ∀ q ∈ n.primeFactors, Even (n.factorization q) →
        (q : ℤ) ^ 2 ∣ (p : ℤ) + 1 → q ≤ 2 * padicValNat 2 n

-- Control repeated prime divisors in the higher even-index factors
-- of the local divisor sum, restricting to primes coprime to the index.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    ∀ p ∈ n.primeFactors, ∀ d : ℕ, 1 < d → d ∣ n.factorization p →
      Odd (n.factorization p / d) → ∀ q ∈ n.primeFactors,
        Even (n.factorization q) → 2 * d ∣ q - 1 →
        (q : ℤ) ^ 2 ∣ (Polynomial.cyclotomic (2 * d) ℤ).eval (p : ℤ) →
        q ≤ 2 * padicValNat 2 n

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R1_H2_R1.H3 := by
  rintro hloc ⟨A, hlin⟩ ⟨B, hhigh⟩
  refine ⟨max A B, ?_⟩
  rintro n hn ht p hp q hq hqn he hw hs
  by_cases htwo : q = 2
  · omega
  have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩
  obtain ⟨d, hd, hdvd, hodd, hi, hsq⟩ := hloc p _ q hq htwo hs hw
  by_cases hone : d = 1
  · subst d
    apply hlin n hn (lt_of_le_of_lt (le_max_left A B) ht) p hp (by simpa using hodd) q hmem he
    simpa [Polynomial.cyclotomic_two] using hsq
  · exact hhigh n hn (lt_of_le_of_lt (le_max_right A B) ht) p hp d
      (by omega) hdvd hodd q hmem he hi hsq

end OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R1_H2_R1_H3_R1
