import FormalConjectures.Wikipedia.ABC

-- Reduction ABC.abc.variants.quality.R2 of the abc Conjecture (quality variant)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Exact Equivalence Reduction of `ABC.abc.variants.quality` to `ABC.abc`

Eliminates `ABC.quality` and `Real.log` division from `ABC.abc.variants.quality`:
1. `H1`: **Lower Bound `2 ≤ ABC.radical (a * b * c)` & Exact Quality Equivalence** —
   for all positive `a, b, c` with `a + b = c` and all `ε > 0`:
   (a) `2 ≤ ABC.radical (a * b * c)` (hence `0 < Real.log (ABC.radical (a * b * c) : ℝ)`), and
   (b) `ABC.quality a b c > 1 + ε ↔ (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < (c : ℝ)`.
2. `H2`: **Standard *abc* Finiteness Core** — for every `ε > 0`, the set of coprime positive
   triples `(a, b, c)` with `a + b = c` and `(ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < c` is finite.
-/

namespace OMA.R_ABC_abc_variants_quality_R2

/-- Exact equivalence between `ABC.quality a b c > 1 + ε` and `(ABC.radical (a*b*c))^(1+ε) < c`
for all positive triples with `a + b = c`. -/
def H1 : Prop :=
  (∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → 2 ≤ ABC.radical (a * b * c)) ∧
  (∀ (a b c : ℕ) (ε : ℝ), 0 < a → 0 < b → a + b = c → 0 < ε →
    (ABC.quality a b c > 1 + ε ↔ (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < (c : ℝ)))

/-- Standard *abc* finiteness core (without `ABC.quality` or `Real.log`). -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < c}.Finite

theorem main : H1 → H2 → type_of% @ABC.abc.variants.quality := by
  rintro ⟨_, hiff⟩ hcore ε hε
  refine (hcore ε hε).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hpair, habc, hq⟩
  exact ⟨ha, hb, hc, hpair, habc, (hiff a b c ε ha hb habc hε).mp hq⟩

end OMA.R_ABC_abc_variants_quality_R2
