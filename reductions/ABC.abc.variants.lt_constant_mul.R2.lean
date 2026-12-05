import FormalConjectures.Wikipedia.ABC

-- Reduction ABC.abc.variants.lt_constant_mul.R2 of the abc Conjecture (constant-factor variant)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Finiteness-of-Exceptions Reduction of `ABC.abc.variants.lt_constant_mul`

Proves the standard implication `ABC.abc → ABC.abc.variants.lt_constant_mul`:
1. `H1`: **Finiteness-to-Effective-Constant Implication** — for any `ε > 0`, if only finitely many
   coprime positive triples `(a, b, c)` with `a + b = c` satisfy `(radical (a*b*c))^(1+ε) < c`,
   then there exists `K : ℝ` such that every coprime positive triple satisfies
   `c < K * (radical (a*b*c))^(1+ε)` (taking `K = 2 + sup c` over the finite exception set).
2. `H2`: **Standard *abc* Finiteness Core** — for every `ε > 0`, the exception set of coprime
   positive triples with `a + b = c` and `(radical (a*b*c))^(1+ε) < c` is finite.
-/

namespace OMA.R_ABC_abc_variants_lt_constant_mul_R2

/-- Finiteness of `abc` exceptions implies the multiplicative-constant bound for every `ε > 0`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < c}.Finite →
    ∃ K : ℝ, ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (ABC.radical (a * b * c) : ℝ) ^ (1 + ε)

/-- Standard *abc* finiteness core. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < c}.Finite

theorem main : H1 → H2 → type_of% @ABC.abc.variants.lt_constant_mul :=
  fun h1 h2 ε hε => h1 ε hε (h2 ε hε)

end OMA.R_ABC_abc_variants_lt_constant_mul_R2
