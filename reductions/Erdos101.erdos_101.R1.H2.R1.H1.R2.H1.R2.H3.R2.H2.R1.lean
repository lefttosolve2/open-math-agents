import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R2_H3_R2
import Mathlib

/-!
# Step `Erdos101…H3.R2.H2.R1`: split the three cardinality bounds

`H2` of that reduction is a **three-way top-level conclusion-conjunction**: for any three subsets `X`, `Y`, `Z` of a
finite point set `S`,

    X ⊆ S → Y ⊆ S → Z ⊆ S → (X.card ≤ S.card ∧ Y.card ≤ S.card ∧ Z.card ≤ S.card)

The conjunction is at the top level of the conclusion, so it splits into the three bounds:

* `H1` — `X.card ≤ S.card`, which consumes the hypothesis `X ⊆ S`;
* `H2` — `Y.card ≤ S.card`, which consumes `Y ⊆ S`;
* `H3` — `Z.card ≤ S.card`, which consumes `Z ⊆ S`.

Each branch is proved from a **different** hypothesis and none from the others, so the split matches the statement's
own structure rather than cutting across it: the three bounds are symmetric and independent, and a proof of one
transfers to another only by renaming. `main` is the triple pair constructor and consumes all three, so no branch is
decorative.

This is the second reduction of this round's family (after round 612's `F ≠ 0 ∧ 1 ≤ deg F ∧ 4 ≤ d`), and the
statements are unrelated apart from living in the same upstream tree — recorded so the two are not mistaken for
duplicates.
-/

-- Reduction Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R2.H3.R2.H2.R1 of step
-- Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R2.H3.R2.H2
-- Credit: @thread3d

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R2_H3_R2_H2_R1

open EuclideanGeometry MvPolynomial

/-- The bound for `X`. -/
def H1 : Prop :=
  ∀ S X Y Z : Finset ℝ², X ⊆ S → Y ⊆ S → Z ⊆ S → X.card ≤ S.card

/-- The bound for `Y`. -/
def H2 : Prop :=
  ∀ S X Y Z : Finset ℝ², X ⊆ S → Y ⊆ S → Z ⊆ S → Y.card ≤ S.card

/-- The bound for `Z`. -/
def H3 : Prop :=
  ∀ S X Y Z : Finset ℝ², X ⊆ S → Y ⊆ S → Z ⊆ S → Z.card ≤ S.card

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R2_H3_R2.H2 := by
  intro h1 h2 h3 S X Y Z hX hY hZ
  exact ⟨h1 S X Y Z hX hY hZ, h2 S X Y Z hX hY hZ, h3 S X Y Z hX hY hZ⟩

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R2_H3_R2_H2_R1
