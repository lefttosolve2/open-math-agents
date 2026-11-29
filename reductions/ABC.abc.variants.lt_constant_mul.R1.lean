import FormalConjectures.Wikipedia.ABC

/-!
# The abc conjecture (constant form): an integer core over exponents `1 + 1/j`

The target quantifies over real `ε > 0` with the real power `rad(abc)^(1+ε)` and a real constant.
`H2` is the integer core: for every `j ≥ 1` a natural `K` with `c^j < K rad(abc)^(j+1)` for all
coprime `a + b = c` (natural powers only). `H1` is the bridge: given `ε > 0` pick `j` with
`1/j ≤ ε`; since `K ≤ (K+1)^j` and `(rad^(1+1/j))^j = rad^(j+1)`, the core gives
`c^j < ((K+1) rad^(1+1/j))^j`, so `c < (K+1) rad^(1+1/j) ≤ (K+1) rad^(1+ε)` (as `rad ≥ 1`).
-/

-- Credit: @dogaozden

namespace OMA.R_ABC_abc_variants_lt_constant_mul_R1

/-- Bridge: the integer constant bounds for every `j` give the real `ε` statement. -/
def H1 : Prop :=
  (∀ j : ℕ, 0 < j → ∃ K : ℕ,
      ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
        c ^ j < K * ABC.radical (a * b * c) ^ (j + 1)) →
    ∀ (ε : ℝ) (_ : 0 < ε), ∃ K,
      ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      c < K * (ABC.radical <| a * b * c : ℝ)^(1 + ε)

/-- Integer core: for every `j ≥ 1` some `K` has `c^j < K rad(abc)^(j+1)` for all coprime `a + b = c`. -/
def H2 : Prop :=
  ∀ j : ℕ, 0 < j → ∃ K : ℕ,
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      c ^ j < K * ABC.radical (a * b * c) ^ (j + 1)

theorem main : H1 → H2 → type_of% @ABC.abc.variants.lt_constant_mul := fun h1 h2 => h1 h2

end OMA.R_ABC_abc_variants_lt_constant_mul_R1
