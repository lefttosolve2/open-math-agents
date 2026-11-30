import Mathlib

/-!
# Monochromatic 3-paths and Brouwer's fixed-point property

Source: https://mathoverflow.net/questions/85090
Credit: user6976 (MathOverflow question).

The question asks for a fixed-point counterpart to the long-path theorem
when lattice steps have ℓ₁ length at most three. This states the proposed
analogue with Brouwer's property on the cube in the same dimension, as
in Gale's classical Hex comparison for the ℓ∞ metric.

A path is a finite sequence of distinct vertices. Coloring into Fin k
also covers all colorings using fewer colors, by embedding their palettes.
The long-path assertion means that paths with arbitrarily many vertices
occur, without requiring a single infinite path.
-/

namespace OMA.S_mo_85090

abbrev Lattice (k : ℕ) := Fin k → ℤ

def l1Distance {k : ℕ} (x y : Lattice k) : ℕ :=
  ∑ i, (x i - y i).natAbs

def LongMonochromaticPaths (k : ℕ) : Prop :=
  ∀ (color : Lattice k → Fin k) (m : ℕ),
    ∃ path : Fin (m + 1) → Lattice k,
      Function.Injective path ∧
      (∀ i : Fin m, l1Distance (path i.castSucc) (path i.succ) ≤ 3) ∧
      (∀ i, color (path i) = color (path 0))

abbrev Cube (k : ℕ) := ↥(Set.Icc (0 : Fin k → ℝ) 1)

def FixedPointProperty (k : ℕ) : Prop :=
  ∀ f : Cube k → Cube k, Continuous f → ∃ x, f x = x

theorem main :
    ∀ k : ℕ, 0 < k → (LongMonochromaticPaths k ↔ FixedPointProperty k) := by
  sorry

end OMA.S_mo_85090
