import OMAReductions.R_Green24_variants_conjecture_R1_H1_R1
import Mathlib

/-!
# Step `Green24…conjecture.R1.H1.R1.H2.R1`: split off the empty-set case

`H2` of that reduction is the thresholded density bound for three-term progressions:

    ∀ m ≥ 1, ∃ N, ∀ A : Finset ℤ, N ≤ A.card →
      3 * m * #{(x,y) ∈ A × A | x ≠ y ∧ x + 3(y - x) ∈ A} ≤ (m + 3) * A.card ^ 2

The split is by `A.card = 0` versus `A.card ≠ 0`, applied inside the `∀ A`:

* `H1` — `A.card = 0`: with `A` empty both sides are `0` (the filtered product is empty and `A.card ^ 2 = 0`), so
  the inequality is `0 ≤ 0` and holds for **any** `N`. The branch carries no arithmetic content.
* `H2` — `A.card ≠ 0`: the substantive branch, where the density estimate for 3-term progressions is the actual
  claim. It also rules out the degenerate reading in which the bound is met only because `A` is empty.

**Glue note.** The outer `∃ N` is an existential constant, so combining the two branches needs a single threshold
that works for both. `N = max N₁ N₂` is correct here because the hypothesis `N ≤ A.card` is **monotone in the right
direction**: enlarging `N` makes the hypothesis stronger (fewer `A` qualify), so any `A` with `max N₁ N₂ ≤ A.card`
also satisfies `N₁ ≤ A.card` and `N₂ ≤ A.card`. This is the case round 582 warned about, resolved because the
monotonicity direction is favourable and `N` appears only in that hypothesis.
-/

-- Reduction Green24.variants.conjecture.R1.H1.R1.H2.R1 of step Green24.variants.conjecture.R1.H1.R1.H2
-- Credit: @thread3d

namespace OMA.R_Green24_variants_conjecture_R1_H1_R1_H2_R1

/-- The empty-set branch. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ A : Finset ℤ, N ≤ A.card → A.card = 0 →
    3 * m * ((A ×ˢ A).filter (fun (x, y) => x ≠ y ∧ x + 3 * (y - x) ∈ A)).card ≤
      (m + 3) * A.card ^ 2

/-- The nonempty branch. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ A : Finset ℤ, N ≤ A.card → A.card ≠ 0 →
    3 * m * ((A ×ˢ A).filter (fun (x, y) => x ≠ y ∧ x + 3 * (y - x) ∈ A)).card ≤
      (m + 3) * A.card ^ 2

theorem main : H1 → H2 →
    OMA.R_Green24_variants_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 m hm
  obtain ⟨N1, hN1⟩ := h1 m hm
  obtain ⟨N2, hN2⟩ := h2 m hm
  refine ⟨max N1 N2, fun A hA => ?_⟩
  by_cases h : A.card = 0
  · exact hN1 A (le_trans (le_max_left _ _) hA) h
  · exact hN2 A (le_trans (le_max_right _ _) hA) h

end OMA.R_Green24_variants_conjecture_R1_H1_R1_H2_R1
