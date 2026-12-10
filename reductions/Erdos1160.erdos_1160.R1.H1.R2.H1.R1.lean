import OMAReductions.R_Erdos1160_erdos_1160_R1_H1_R2

-- Reduction Erdos1160.erdos_1160.R1.H1.R2.H1.R1 of step Erdos1160.erdos_1160.R1.H1.R2.H1
-- Credit: @wojcik-kacper

/-!
# Reduction Erdos1160.erdos_1160.R1.H1.R2.H1.R1 of Erdos1160.erdos_1160.R1.H1.R2.H1

Splits `Erdos1160.erdos_1160.R1.H1.R2.H1` (`g n ≤ g (2 ^ m)` for `2 ≤ m < 3619`, odd `n`,
`2 ^ (m - 1) < n < 2 ^ m`, `3 ≤ n.primeFactorsList.length`) into four regimes according to
elementary (Feit–Thompson-free) solvability families for `62 ≤ m < 3619`:

1. `H1`: `62 ≤ m < 3619` and `n` is an odd prime power `n = p ^ a` (nilpotent, hence solvable),
2. `H2`: `62 ≤ m < 3619` and `n = p ^ a * q` for distinct primes `p, q` (solvable via elementary
   Sylow-intersection induction, without character theory),
3. `H3`: `62 ≤ m < 3619` and `n` is squarefree or Burnside-peelable `n = s * q ^ a` where `s`
   is squarefree and every prime factor of `s` is strictly smaller than `q`
   (solvable via iterated Burnside normal `p`-complement transfer),
4. `H4`: remaining cases (`m < 62`, or `62 ≤ m < 3619` with composite `n` not covered by `H1`–`H3`).
-/

namespace OMA.R_Erdos1160_erdos_1160_R1_H1_R2_H1_R1

def H1 : Prop :=
  ∀ n m : ℕ, 62 ≤ m → m < 3619 → Odd n → 2 ^ (m - 1) < n → n < 2 ^ m →
    3 ≤ n.primeFactorsList.length →
    (∃ p a : ℕ, p.Prime ∧ n = p ^ a) →
    Erdos1160.g n ≤ Erdos1160.g (2 ^ m)

def H2 : Prop :=
  ∀ n m : ℕ, 62 ≤ m → m < 3619 → Odd n → 2 ^ (m - 1) < n → n < 2 ^ m →
    3 ≤ n.primeFactorsList.length →
    (∃ p q a : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p ^ a * q) →
    Erdos1160.g n ≤ Erdos1160.g (2 ^ m)

def H3 : Prop :=
  ∀ n m : ℕ, 62 ≤ m → m < 3619 → Odd n → 2 ^ (m - 1) < n → n < 2 ^ m →
    3 ≤ n.primeFactorsList.length →
    (Squarefree n ∨
      ∃ s q a : ℕ, Squarefree s ∧ q.Prime ∧ (∀ r : ℕ, r.Prime → r ∣ s → r < q) ∧ n = s * q ^ a) →
    Erdos1160.g n ≤ Erdos1160.g (2 ^ m)

def H4 : Prop :=
  ∀ n m : ℕ, 2 ≤ m → m < 3619 → Odd n → 2 ^ (m - 1) < n → n < 2 ^ m →
    3 ≤ n.primeFactorsList.length →
    (m < 62 ∨
      (¬ (∃ p a : ℕ, p.Prime ∧ n = p ^ a) ∧
       ¬ (∃ p q a : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p ^ a * q) ∧
       ¬ (Squarefree n ∨
         ∃ s q a : ℕ, Squarefree s ∧ q.Prime ∧ (∀ r : ℕ, r.Prime → r ∣ s → r < q) ∧ n = s * q ^ a))) →
    Erdos1160.g n ≤ Erdos1160.g (2 ^ m)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1160_erdos_1160_R1_H1_R2.H1 := by
  intro h1 h2 h3 h4 n m hm hmhi ho hlo hhi hlen
  by_cases hm62 : 62 ≤ m
  · by_cases c1 : ∃ p a : ℕ, p.Prime ∧ n = p ^ a
    · exact h1 n m hm62 hmhi ho hlo hhi hlen c1
    by_cases c2 : ∃ p q a : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p ^ a * q
    · exact h2 n m hm62 hmhi ho hlo hhi hlen c2
    by_cases c3 : Squarefree n ∨
        ∃ s q a : ℕ, Squarefree s ∧ q.Prime ∧ (∀ r : ℕ, r.Prime → r ∣ s → r < q) ∧ n = s * q ^ a
    · exact h3 n m hm62 hmhi ho hlo hhi hlen c3
    exact h4 n m hm hmhi ho hlo hhi hlen (Or.inr ⟨c1, c2, c3⟩)
  · exact h4 n m hm hmhi ho hlo hhi hlen (Or.inl (Nat.lt_of_not_ge hm62))

end OMA.R_Erdos1160_erdos_1160_R1_H1_R2_H1_R1
