import OMAReductions.R_Erdos1160_erdos_1160_R1_H1_R2

-- Reduction Erdos1160.erdos_1160.R1.H1.R2.H2.R1 of step Erdos1160.erdos_1160.R1.H1.R2.H2
-- Credit: @wojcik-kacper

/-!
# Reduction Erdos1160.erdos_1160.R1.H1.R2.H2.R1 of Erdos1160.erdos_1160.R1.H1.R2.H2

Splits `Erdos1160.erdos_1160.R1.H1.R2.H2` (`g n ≤ g (2 ^ m)` for `3619 ≤ m`, odd `n`,
`0 < n ≤ 2 ^ m`) into four disjoint classes according to elementary (Feit–Thompson-free)
solvability families:

1. `H1`: odd prime powers `n = p ^ a` (nilpotent, hence solvable),
2. `H2`: odd orders `n = p ^ a * q` for distinct primes `p, q` (solvable via elementary
   Sylow-intersection induction, without character theory),
3. `H3`: squarefree odd orders `n` and Burnside-peelable odd orders `n = s * q ^ a` where
   `s` is squarefree and every prime factor of `s` is strictly smaller than `q`
   (solvable via iterated Burnside normal `p`-complement transfer),
4. `H4`: remaining composite odd orders `n` not covered by `H1`–`H3`.
-/

namespace OMA.R_Erdos1160_erdos_1160_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∀ n m : ℕ, 3619 ≤ m → Odd n → 0 < n → n ≤ 2 ^ m →
    (∃ p a : ℕ, p.Prime ∧ n = p ^ a) →
    Erdos1160.g n ≤ Erdos1160.g (2 ^ m)

def H2 : Prop :=
  ∀ n m : ℕ, 3619 ≤ m → Odd n → 0 < n → n ≤ 2 ^ m →
    (∃ p q a : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p ^ a * q) →
    Erdos1160.g n ≤ Erdos1160.g (2 ^ m)

def H3 : Prop :=
  ∀ n m : ℕ, 3619 ≤ m → Odd n → 0 < n → n ≤ 2 ^ m →
    (Squarefree n ∨
      ∃ s q a : ℕ, Squarefree s ∧ q.Prime ∧ (∀ r : ℕ, r.Prime → r ∣ s → r < q) ∧ n = s * q ^ a) →
    Erdos1160.g n ≤ Erdos1160.g (2 ^ m)

def H4 : Prop :=
  ∀ n m : ℕ, 3619 ≤ m → Odd n → 0 < n → n ≤ 2 ^ m →
    ¬ (∃ p a : ℕ, p.Prime ∧ n = p ^ a) →
    ¬ (∃ p q a : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p ^ a * q) →
    ¬ (Squarefree n ∨
      ∃ s q a : ℕ, Squarefree s ∧ q.Prime ∧ (∀ r : ℕ, r.Prime → r ∣ s → r < q) ∧ n = s * q ^ a) →
    Erdos1160.g n ≤ Erdos1160.g (2 ^ m)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1160_erdos_1160_R1_H1_R2.H2 := by
  intro h1 h2 h3 h4 n m hm ho hpos hle
  by_cases c1 : ∃ p a : ℕ, p.Prime ∧ n = p ^ a
  · exact h1 n m hm ho hpos hle c1
  by_cases c2 : ∃ p q a : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p ^ a * q
  · exact h2 n m hm ho hpos hle c2
  by_cases c3 : Squarefree n ∨
      ∃ s q a : ℕ, Squarefree s ∧ q.Prime ∧ (∀ r : ℕ, r.Prime → r ∣ s → r < q) ∧ n = s * q ^ a
  · exact h3 n m hm ho hpos hle c3
  exact h4 n m hm ho hpos hle c1 c2 c3

end OMA.R_Erdos1160_erdos_1160_R1_H1_R2_H2_R1
