import OMAReductions.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1

-- Reduction Erdos1160.erdos_1160.R1.H1.R1.H3.R1.H2.R2 of step Erdos1160.erdos_1160.R1.H1.R1.H3.R1.H2
-- Credit: @wojcik-kacper

/-!
# Reduction Erdos1160.erdos_1160.R1.H1.R1.H3.R1.H2.R2 of Erdos1160.erdos_1160.R1.H1.R1.H3.R1.H2

Splits the finite odd-order solvable regime `5 ≤ m < 300` (with primes, prime squares, and
semiprimes excluded) into four self-contained sub-regimes matching the structural methods:

1. `H1`: analytic/envelope regime `17 ≤ m < 300` (large-order cubic envelope `62 ≤ m < 300`
   plus mixed-profile envelope and high residual `17 ≤ m ≤ 61`),
2. `H2`: dyadic computational window `11 ≤ m ≤ 16` (fast factorization scan plus exceptional
   pure prime-power bounds),
3. `H3`: small-exponent regime `5 ≤ m ≤ 10` away from the three critical 3-power obstructions
   `81 = 3^4`, `243 = 3^5`, and `729 = 3^6`,
4. `H4`: the three critical 3-power orders `n ∈ {81, 243, 729}` in `5 ≤ m ≤ 10`.
-/

namespace OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1_H2_R2

def H1 : Prop :=
  ∀ n m : ℕ, 17 ≤ m → m < 300 → Odd n → ¬ n.Prime →
    2 ^ (m - 1) < n → n < 2 ^ m →
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsSolvable G}).ncard ≤ Erdos1160.g (2 ^ m)

def H2 : Prop :=
  ∀ n m : ℕ, 11 ≤ m → m ≤ 16 → Odd n → ¬ n.Prime →
    2 ^ (m - 1) < n → n < 2 ^ m →
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsSolvable G}).ncard ≤ Erdos1160.g (2 ^ m)

def H3 : Prop :=
  ∀ n m : ℕ, 5 ≤ m → m ≤ 10 → Odd n → ¬ n.Prime →
    (∀ p : ℕ, p.Prime → n ≠ p ^ 2) →
    (∀ p q : ℕ, p.Prime → q.Prime → p < q → n ≠ p * q) →
    n ≠ 81 → n ≠ 243 → n ≠ 729 →
    2 ^ (m - 1) < n → n < 2 ^ m →
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsSolvable G}).ncard ≤ Erdos1160.g (2 ^ m)

def H4 : Prop :=
  ∀ n m : ℕ, 5 ≤ m → m ≤ 10 → (n = 81 ∨ n = 243 ∨ n = 729) →
    2 ^ (m - 1) < n → n < 2 ^ m →
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsSolvable G}).ncard ≤ Erdos1160.g (2 ^ m)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 n m hm5 hm300 hodd hnp hp2 hpq hlo hhi
  by_cases h17 : 17 ≤ m
  · exact h1 n m h17 hm300 hodd hnp hlo hhi
  by_cases h11 : 11 ≤ m
  · exact h2 n m h11 (by omega) hodd hnp hlo hhi
  by_cases h81 : n = 81
  · exact h4 n m hm5 (by omega) (Or.inl h81) hlo hhi
  by_cases h243 : n = 243
  · exact h4 n m hm5 (by omega) (Or.inr (Or.inl h243)) hlo hhi
  by_cases h729 : n = 729
  · exact h4 n m hm5 (by omega) (Or.inr (Or.inr h729)) hlo hhi
  exact h3 n m hm5 (by omega) hodd hnp hp2 hpq h81 h243 h729 hlo hhi

end OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1_H2_R2
