import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R1_H2_R1_H1_R1

-- The order modulo the prime square can acquire an extra factor q only
-- when the exponent of the shifted power absorbs that factor.
def H1 : Prop :=
  ∀ p e q : ℕ, q.Prime → 2 < q → q ^ 2 ∣ 1 + p ^ e →
    q ∣ e ∨ q ^ 2 ∣ p ^ (q - 1) - 1

-- Bound exponent divisors which also divide the corresponding shifted power.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    ∀ p ∈ n.primeFactors, ∀ q : ℕ, q.Prime → Even (n.factorization q) →
      q ∣ n.factorization p → q ∣ 1 + p ^ n.factorization p →
        q ≤ 2 * padicValNat 2 n

-- Bound the exceptional bases where Fermat's congruence lifts modulo q squared.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    ∀ p ∈ n.primeFactors, ∀ q : ℕ, q.Prime → Even (n.factorization q) →
      q ^ 2 ∣ p ^ (q - 1) - 1 → q ∣ 1 + p ^ n.factorization p →
        q ≤ 2 * padicValNat 2 n

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R1_H2_R1.H1 := by
  rintro hl ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨max A B, ?_⟩
  intro n hn ht p hp q hq he hs
  by_cases hsmall : q ≤ 2
  · omega
  have hd := (dvd_pow_self q (by decide : 2 ≠ 0)).trans hs
  rcases hl p _ q hq (by omega) hs with h | h
  · exact ha n hn (by omega) p hp q hq he h hd
  · exact hb n hn (by omega) p hp q hq he h hd

end OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R1_H2_R1_H1_R1
