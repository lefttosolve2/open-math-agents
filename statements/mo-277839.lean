import Mathlib

/-!
# A strictly increasing sequence that is not "pretty"

Source: https://mathoverflow.net/questions/277839
Credit: @marcusbuffett

Question (MathOverflow 277839, 2017). For a strictly increasing sequence `(aₙ)` of natural numbers,
call `i` *nice* if for some choice of signs the polynomial
`x^{a_i} ± x^{a_{i-1}} ± ⋯ ± x^{a_1} ± 1` is irreducible over `ℚ`, and call the sequence *pretty*
if every `i ≥ 1` is nice. Question 0 of the post asks: is there an example of a non-pretty
sequence?

`main` answers Question 0 positively, in the form given in a comment on the question: a strictly
increasing sequence whose first term `a_1` is not a power of `2` is never pretty (no choice of
sign makes `x^{a_1} ± 1` irreducible), and such sequences exist (e.g. `aₙ = n + 2`), so some
strictly increasing sequence of natural numbers is not pretty.

Conventions:
* The sequence is `a : ℕ → ℕ` with `StrictMono a`; only the terms `a 1, a 2, …` enter the
  polynomials (the value `a 0` plays no role).
* A choice of signs is `s : ℕ → ℚ` with every `s j ∈ {1, -1}`; for `i ≥ 1` the polynomial is
  `X ^ a i + ∑_{1 ≤ j < i} s j • X ^ a j + s 0` in `ℚ[X]`, with `s 0` the sign of the constant `1`.
-/

open Polynomial

namespace OMA.S_mo_277839

/-- The signed polynomial `x^{a_i} + ∑_{1 ≤ j < i} s_j x^{a_j} + s_0`. -/
noncomputable def signedPoly (a : ℕ → ℕ) (i : ℕ) (s : ℕ → ℚ) : ℚ[X] :=
  X ^ a i + ∑ j ∈ Finset.Ico 1 i, C (s j) * X ^ a j + C (s 0)

/-- A sequence is pretty if every index `i ≥ 1` admits signs making the polynomial irreducible. -/
def IsPretty (a : ℕ → ℕ) : Prop :=
  ∀ i, 1 ≤ i → ∃ s : ℕ → ℚ, (∀ j, s j = 1 ∨ s j = -1) ∧ Irreducible (signedPoly a i s)

/-- A strictly increasing sequence with `a_1` not a power of `2` is not pretty, and there is a
strictly increasing sequence of natural numbers that is not pretty. -/
theorem main :
    (∀ a : ℕ → ℕ, StrictMono a → (¬ ∃ k, a 1 = 2 ^ k) → ¬ IsPretty a) ∧
    ∃ a : ℕ → ℕ, StrictMono a ∧ ¬ IsPretty a := by
  sorry

end OMA.S_mo_277839
