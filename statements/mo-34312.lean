import Mathlib

/-!
# Approximating the radical of a Lie algebra by iterated Killing radicals

Source: https://mathoverflow.net/questions/34312
-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

Question (MathOverflow 34312, 2010). Let `𝔤` be a finite-dimensional Lie algebra over a field of
characteristic zero, with Killing form `κ(x, y) = tr(ad x ∘ ad y)`, solvable radical `𝔯` and
Killing radical `𝔤^⊥ = {x | κ(x, y) = 0 for all y}`. Then `𝔤^⊥ ⊆ 𝔯`, usually strictly. The asker
defines `𝔤₀ = 𝔤` and `𝔤ᵢ₊₁ = 𝔤ᵢ / 𝔤ᵢ^⊥`, the quotient by the Killing radical of `𝔤ᵢ` computed
with the Killing form of `𝔤ᵢ` itself, and observes that the process ends with `𝔤_N` semisimple or
`𝔤_N = 0`. In the second case `𝔤` is solvable and `𝔯 = 𝔤`; in the first `𝔯` is the kernel of the
composite `𝔤 → 𝔤₁ → ⋯ → 𝔤_N`. The asker asks for a conceptual explanation of this
and for a reference.

`main` states this claim, which is the mathematical content of the question. Write `Iᵢ` for the
kernel of `𝔤 → 𝔤ᵢ`, so `𝔤ᵢ ≅ 𝔤 / Iᵢ`, with `I₀ = 0`. Then `Iᵢ₊₁` is the preimage in `𝔤` of the Killing
radical of `𝔤 / Iᵢ`. The statement says that some `N` has `I_m = 𝔯` for every `m ≥ N`, and that
`𝔤 / I_N` has trivial solvable radical. In characteristic zero that means `𝔤 / I_N` is semisimple
or zero. A disproof is a finite-dimensional Lie algebra over a field of characteristic zero whose
sequence `Iᵢ` never reaches the radical, or stops at an ideal other than the radical.

Conventions:
* The sequence `I : ℕ → LieIdeal K L` is pinned down by `I 0 = ⊥` and the membership condition
  for `I (k + 1)`. For each `k` the set described is the preimage of the ideal
  `LinearMap.ker (killingForm K (L ⧸ I k))` under the quotient map, which is an ideal, so exactly
  one such sequence exists. Quantifying over it is the same as speaking of the asker's sequence.
* `killingForm K (L ⧸ I k)` is the Killing form of the quotient Lie algebra `L ⧸ I k` itself, as in
  the question, not the restriction of the Killing form of `L`.
* `LieAlgebra.radical K L` is the solvable radical: the supremum of all solvable ideals.
* `LieAlgebra.HasTrivialRadical K M` says the solvable radical of `M` is `⊥`. In characteristic
  zero this is equivalent to `M` being semisimple or zero.
-/

namespace OMA.S_mo_34312

open LieAlgebra

universe u v

theorem main :
    ∀ (K : Type u) [Field K] [CharZero K] (L : Type v) [LieRing L] [LieAlgebra K L]
      [FiniteDimensional K L] (I : ℕ → LieIdeal K L),
      I 0 = ⊥ →
      (∀ (k : ℕ) (x : L), x ∈ I (k + 1) ↔
        ∀ y : L, killingForm K (L ⧸ I k) (LieSubmodule.Quotient.mk x)
          (LieSubmodule.Quotient.mk y) = 0) →
      ∃ N : ℕ, (∀ m : ℕ, N ≤ m → I m = LieAlgebra.radical K L) ∧
        LieAlgebra.HasTrivialRadical K (L ⧸ I N) := by
  sorry

end OMA.S_mo_34312
