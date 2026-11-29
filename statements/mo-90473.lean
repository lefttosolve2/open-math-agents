import Mathlib

/-!
# The inner product is a two-source extractor (uniform bit generator)

Source: https://mathoverflow.net/questions/90473
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

The question asks to show that `f(x,y) = <x,y>` is a uniform bit generator: for all sets
`A, B ⊆ {0,1}^n` with `|A||B| ≥ 2^n/ε²`, the expectation of `(-1)^{f(x,y)}` over `x ∈ A`,
`y ∈ B` (uniform) is at most `ε`.

`main` formalises exactly this. Conventions: bits are elements of `ZMod 2`, so `{0,1}^n` is
`Fin n → ZMod 2`, and `<x,y>` is `x ⬝ᵥ y` taken mod 2. `(-1)^{<x,y>}` is `(-1:ℝ)^((x ⬝ᵥ y).val)`.
The bound is stated for the absolute value of the expectation (the strong reading), with
`ε > 0`. The expectation is the double sum divided by `|A||B|`.
-/

namespace OMA.S_mo_90473

theorem main : ∀ (n : ℕ) (ε : ℝ) (A B : Finset (Fin n → ZMod 2)), 0 < ε →
    (2:ℝ)^n / ε^2 ≤ (A.card : ℝ) * B.card →
    |(∑ x ∈ A, ∑ y ∈ B, (-1:ℝ)^((x ⬝ᵥ y).val)) / ((A.card : ℝ) * B.card)| ≤ ε := by sorry

end OMA.S_mo_90473
