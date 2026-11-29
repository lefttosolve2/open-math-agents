import Mathlib

/-!
# Outer approximation of bounded open sets by finitely many dyadic cubes

Source: https://mathoverflow.net/questions/250714

Let `S` be a bounded open subset of `ℝⁿ`. The question asks whether, for every `ε > 0`,
there are finitely many closed dyadic cubes `C₁, …, C_K` with `S ⊆ C₁ ∪ ⋯ ∪ C_K` and
`μ(C₁ ∪ ⋯ ∪ C_K) < μ(S) + ε`, where `μ` is Lebesgue measure. A closed dyadic cube is a set
`∏ᵢ [kᵢ / 2^m, (kᵢ + 1) / 2^m]` with `m ∈ ℤ` and `kᵢ ∈ ℤ`; it is encoded by the pair `(m, k)`.
This file states that the answer is no.
-/

namespace OMA.S_mo_250714

open MeasureTheory

theorem main : ¬ ∀ (n : ℕ) (S : Set (Fin n → ℝ)), IsOpen S → Bornology.IsBounded S →
    ∀ ε : ℝ, 0 < ε → ∃ C : Finset (ℤ × (Fin n → ℤ)),
      S ⊆ (⋃ c ∈ C, {x : Fin n → ℝ | ∀ i, (c.2 i : ℝ) / 2 ^ c.1 ≤ x i ∧
        x i ≤ ((c.2 i : ℝ) + 1) / 2 ^ c.1}) ∧
      volume (⋃ c ∈ C, {x : Fin n → ℝ | ∀ i, (c.2 i : ℝ) / 2 ^ c.1 ≤ x i ∧
        x i ≤ ((c.2 i : ℝ) + 1) / 2 ^ c.1}) < volume S + ENNReal.ofReal ε := by
  sorry

end OMA.S_mo_250714
