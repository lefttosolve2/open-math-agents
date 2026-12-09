import OMAReductions.R_erdos_132_R1_H1_R1_H3_R1
import Mathlib

/-!
# Step `erdos-132…H1.R1.H3.R1.H2.R1`: split the two rare-distance claims

`H2` of that reduction extends a configuration: given a finite point set `C` in the plane with the
convex-position, even-cardinality, minimum-size and "half as many distinct distances as points" hypotheses, and a
point `x` outside `C` at a *known* distance from every point of `C`, the set `insert x C` satisfies two
conclusions:

    (i)  `2 ≤ (rareDistances (insert x C)).card` — the enlarged set has at least two rare distances;
    (ii) `∀ y ∉ insert x C, 2 ≤ #(points of insert x C at an unfamiliar distance from y)` — every further
         outside point sees at least two unfamiliar distances.

These are a **conclusion-conjunction** and split cleanly. They are genuinely different obligations:
(i) is a statement about the enlarged set itself, whereas (ii) is a statement about *every* point outside it,
i.e. a uniformity property of the construction. A proof of one gives nothing toward the other, and `main` is
the pair constructor after the hypotheses.
-/

-- Reduction erdos-132.R1.H1.R1.H3.R1.H2.R1 of step erdos-132.R1.H1.R1.H3.R1.H2
-- Credit: @thread3d

namespace OMA.R_erdos_132_R1_H1_R1_H3_R1_H2_R1

open OMA.S_erdos_132 (rareDistances)

/-- The claim about the enlarged set itself. -/
def H1 : Prop :=
  ∀ C : Finset (EuclideanSpace ℝ (Fin 2)),
    (∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set (EuclideanSpace ℝ (Fin 2)))) →
    Even C.card → 8 ≤ C.card →
    (C.offDiag.image (fun p => dist p.1 p.2)).card = C.card / 2 →
    ∀ x ∉ C, (∀ c ∈ C, dist x c ∈ C.offDiag.image (fun p => dist p.1 p.2)) →
      2 ≤ (rareDistances (insert x C)).card

/-- The uniformity claim for every further outside point. -/
def H2 : Prop :=
  ∀ C : Finset (EuclideanSpace ℝ (Fin 2)),
    (∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set (EuclideanSpace ℝ (Fin 2)))) →
    Even C.card → 8 ≤ C.card →
    (C.offDiag.image (fun p => dist p.1 p.2)).card = C.card / 2 →
    ∀ x ∉ C, (∀ c ∈ C, dist x c ∈ C.offDiag.image (fun p => dist p.1 p.2)) →
      ∀ y ∉ insert x C,
        2 ≤ ((insert x C).filter
          (fun z => dist y z ∉ C.offDiag.image (fun p => dist p.1 p.2))).card

theorem main : H1 → H2 → OMA.R_erdos_132_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 C hconv heven hcard hdist x hx hall
  exact ⟨h1 C hconv heven hcard hdist x hx hall, h2 C hconv heven hcard hdist x hx hall⟩

end OMA.R_erdos_132_R1_H1_R1_H3_R1_H2_R1
