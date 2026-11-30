import Mathlib

/-!
# Periodicity of complex-base numeral systems

Source: https://mathoverflow.net/questions/295430

The author asks whether a nearly bijective expansion in base `z` with `n` digits
forces `z² ∈ ℤ z + ℤ`. We use the meaning of nearly bijective from Definition 1
of https://arxiv.org/abs/0712.1309: every complex number has an expansion, and
outside a set of planar Lebesgue measure zero the expansion is unique.
-/

namespace OMA.S_mo_295430

/-- The digits lie in `{0, …, n - 1}` and vanish above some integer index. -/
abbrev DigitSequence (n : ℕ) :=
  {a : ℤ → ℕ // (∀ k, a k < n) ∧ ∃ K : ℤ, ∀ k > K, a k = 0}

/-- The sum of the base-`z` expansion, with integer exponents. -/
noncomputable def expansionValue {n : ℕ} (z : ℂ) (a : DigitSequence n) : ℂ :=
  ∑' k : ℤ, (a.val k : ℂ) * z ^ k

theorem main :
    ∀ (n : ℕ) (z : ℂ), 2 ≤ n → ‖z‖ ^ 2 = (n : ℝ) →
      Function.Surjective (expansionValue (n := n) z) →
      (∃ E : Set ℂ, MeasureTheory.volume E = 0 ∧
        Set.InjOn (expansionValue (n := n) z) (expansionValue (n := n) z ⁻¹' Eᶜ)) →
      ∃ a b : ℤ, z ^ 2 = (a : ℂ) * z + (b : ℂ) := by
  sorry

end OMA.S_mo_295430
