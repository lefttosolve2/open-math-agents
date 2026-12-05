import FormalConjectures.Wikipedia.BealConjecture

-- Reduction BealConjecture.beal_conjecture.R5 of the Beal Conjecture ($1,000,000)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Pairwise-Coprime, Minimal-Exponent & Mod-4 Parity Reduction of the Beal Conjecture

Reduces the Beal Conjecture (`A^x + B^y = C^z`, `x, y, z > 2`, `A, B, C ≠ 0` → `1 < gcd {A, B, C}`)
into two exact, lossless steps:

1. `H1`: **Pairwise-Coprime, `{4} ∪ {odd primes}` Exponent & Mod-4 Parity Normalization** — any
   counterexample `(A, B, C, x, y, z)` yields a normalized counterexample `(a, b, c, p, q, r)`
   with `1 ≤ a`, `1 ≤ b`, `2 ≤ c`, pairwise coprimality (`a.Coprime b`, `b.Coprime c`,
   `a.Coprime c`), exponents in `{4} ∪ {odd primes}`, and exact parity/mod-4 constraint:
   either `a` is even (with `b, c` odd), `b` is even (with `a, c` odd), or `c` is even (with
   `a, b` odd and at least one of `p, q` odd, since `odd^even + odd^even ≡ 2 ≠ 0 (mod 4)`).
2. `H2`: **Normalized Pairwise-Coprime Beal Core** — eliminates `Finset.gcd`, composite exponents,
   and invalid parity classes completely.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R5

/-- Normalization bridge: any counterexample to the Beal Conjecture gives a pairwise-coprime
solution `a ^ p + b ^ q = c ^ r` with `1 ≤ a, 1 ≤ b, 2 ≤ c`, exponents in `{4} ∪ {odd primes}`,
and valid parity / mod-4 structure. -/
def H1 : Prop :=
  ∀ A B C x y z : ℕ, A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A ^ x + B ^ y = C ^ z → ¬ (1 < Finset.gcd ({A, B, C} : Finset ℕ) id) →
    ∃ a b c p q r : ℕ,
      1 ≤ a ∧ 1 ≤ b ∧ 2 ≤ c ∧ a ^ p + b ^ q = c ^ r ∧
      a.Coprime b ∧ b.Coprime c ∧ a.Coprime c ∧
      (p = 4 ∨ (p.Prime ∧ Odd p)) ∧ (q = 4 ∨ (q.Prime ∧ Odd q)) ∧ (r = 4 ∨ (r.Prime ∧ Odd r)) ∧
      ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨
        (Odd a ∧ Odd b ∧ Even c ∧ (Odd p ∨ Odd q)))

/-- Normalized pairwise-coprime Beal core: no solution `a ^ p + b ^ q = c ^ r` exists with
`1 ≤ a, 1 ≤ b, 2 ≤ c`, pairwise coprime bases, exponents in `{4} ∪ {odd primes}`, and valid
parity / mod-4 structure. -/
def H2 : Prop :=
  ¬ ∃ a b c p q r : ℕ,
      1 ≤ a ∧ 1 ≤ b ∧ 2 ≤ c ∧ a ^ p + b ^ q = c ^ r ∧
      a.Coprime b ∧ b.Coprime c ∧ a.Coprime c ∧
      (p = 4 ∨ (p.Prime ∧ Odd p)) ∧ (q = 4 ∨ (q.Prime ∧ Odd q)) ∧ (r = 4 ∨ (r.Prime ∧ Odd r)) ∧
      ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨
        (Odd a ∧ Odd b ∧ Even c ∧ (Odd p ∨ Odd q)))

theorem main : H1 → H2 → type_of% @BealConjecture.beal_conjecture := by
  intro h1 h2 A B C x y z hA hB hC hx hy hz heq
  by_contra hgcd
  exact h2 (h1 A B C x y z hA hB hC hx hy hz heq hgcd)

end OMA.R_BealConjecture_beal_conjecture_R5
