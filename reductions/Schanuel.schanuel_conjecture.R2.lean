import FormalConjectures.Wikipedia.Schanuel

-- Reduction Schanuel.schanuel_conjecture.R2 of Schanuel's Conjecture
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Algebraic-Independence Witness & Base-Case `n = 0` Reduction of Schanuel's Conjecture

Eliminates `Algebra.trdeg` and handles `n = 0` plus nonvanishing/injectivity from
`Schanuel.schanuel_conjecture`:
1. `H1`: **Base Case `n = 0`, Nonvanishing/Injectivity & `AlgebraicIndependent`-to-`trdeg` Bridge** —
   (a) For `n = 0`, `0 ≤ Algebra.trdeg ℚ ...` holds unconditionally.
   (b) For any `ℚ`-linearly independent `z : Fin n → ℂ`, `z` is injective and every `z i ≠ 0`.
   (c) Exhibiting any `ℚ`-algebraically independent `Fin n`-tuple inside
       `IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (cexp ∘ z))` implies
       `(n : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (cexp ∘ z)))`.
2. `H2`: **Explicit `AlgebraicIndependent` Witness Core for `n ≥ 1`** — for every `n ≥ 1` and
   `ℚ`-linearly independent `z : Fin n → ℂ`, existence of a `ℚ`-algebraically independent
   `Fin n`-tuple in `ℚ(z₁, ..., zₙ, e^{z₁}, ..., e^{zₙ})`.
-/

namespace OMA.R_Schanuel_schanuel_conjecture_R2

open scoped Real Complex
open IntermediateField

/-- Base case `n = 0`, injectivity/nonvanishing of `z`, and `AlgebraicIndependent`-to-`trdeg` bridge. -/
def H1 : Prop :=
  (∀ (z : Fin 0 → ℂ), (0 : Cardinal) ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (cexp ∘ z)))) ∧
  (∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z → Function.Injective z ∧ ∀ i, z i ≠ 0) ∧
  (∀ (n : ℕ) (z : Fin n → ℂ)
    (f : Fin n → adjoin ℚ (Set.range z ∪ Set.range (cexp ∘ z))),
    AlgebraicIndependent ℚ f →
    (n : Cardinal) ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (cexp ∘ z))))

/-- Explicit `AlgebraicIndependent` witness core for `n ≥ 1`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (z : Fin n → ℂ), LinearIndependent ℚ z →
    ∃ f : Fin n → adjoin ℚ (Set.range z ∪ Set.range (cexp ∘ z)),
      AlgebraicIndependent ℚ f

theorem main : H1 → H2 → type_of% @Schanuel.schanuel_conjecture := by
  rintro ⟨h0, _, hbridge⟩ hcore n z hlin
  by_cases hn : n = 0
  · subst hn
    simpa using h0 z
  · obtain ⟨f, hind⟩ := hcore n (by omega) z hlin
    exact hbridge n z f hind

end OMA.R_Schanuel_schanuel_conjecture_R2
