import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R1_H2_R1

-- For an odd prime, lifting a root of minus one to the prime square
-- either costs a factor of q in the exponent or gives a Wieferich pair.
def H1 : Prop :=
  ∀ p e q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ 1 + p ^ e →
    q ∣ e ∨ Nat.ModEq (q ^ 2) (p ^ (q - 1)) 1

-- Control prime divisors shared by a local exponent and the
-- corresponding unitary divisor sum.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    ∀ p ∈ n.primeFactors, ∀ q : ℕ, q.Prime → Even (n.factorization q) →
      q ∣ n → q ∣ n.factorization p → q ∣ 1 + p ^ n.factorization p →
      q ≤ 2 * padicValNat 2 n

-- Control Wieferich pairs among the prime factors when the local power
-- of the base represents minus one modulo the prime.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    ∀ p ∈ n.primeFactors, ∀ q : ℕ, q.Prime → q ∣ n → Even (n.factorization q) →
      Nat.ModEq (q ^ 2) (p ^ (q - 1)) 1 → q ∣ 1 + p ^ n.factorization p →
      q ≤ 2 * padicValNat 2 n

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R1.H2 := by
  rintro hlift ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨max A B, ?_⟩
  rintro n hn ht q hq hqn he ⟨p, hp, hs⟩
  have hA := lt_of_le_of_lt (le_max_left A B) ht
  have hB := lt_of_le_of_lt (le_max_right A B) ht
  by_cases htwo : q = 2
  · omega
  have hd : q ∣ 1 + p ^ n.factorization p :=
    dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hs
  rcases hlift p _ q hq htwo hs with hexp | hwie
  · exact ha n hn hA p hp q hq he hqn hexp hd
  · exact hb n hn hB p hp q hq hqn he hwie hd

end OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R1_H2_R1
