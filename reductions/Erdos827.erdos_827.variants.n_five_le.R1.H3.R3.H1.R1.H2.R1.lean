import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1
import Mathlib

-- Reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1 of step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2
-- Credit: @bnb9001

/-! # Erdős 827, a vertex with two dense radii: the fan four-cycle count without a per-vertex cap

Notation as in `n_five_le.R1.H3.R3.H2.R1.H2.R1`: `EX` is the dense excess, `Def'` the doubled pair
deficit, `M` the number of four-sets with at least four ordered pairs of distinct faces of equal
circumradius, `I` the number of pairs `(a, Q)` with `Q` a fan four-cycle at `a`, and `P` the number
of four-sets that are a fan four-cycle at some vertex.

* H1 (the count). The count of `n_five_le.R1.H3.R3.H2.R1.H2.R1.H1` uses the cap `EX ≤ 37 * 864`
  only in its last line. Without it, the same two inequalities
  `21 Def' + 50 M + 34 d₃ + GN ≤ EX - 23310` and `4 I ≥ 21978 - 2 Def' - 16 d₃ - GN`
  add up to `45288 + 19 Def' + 50 M ≤ 4 I + EX`, unless a rainbow five-set exists.
* H2 (parallelograms). `P ≤ M`, exactly as in `n_five_le.R1.H3.R3.H2.R1.H2.R1.H2`.
* H3 (incidences). `4 I ≤ 50 P + 12546`. Every apex of a fan four-cycle `Q` lies on the
  rectangular hyperbola through `Q` (as in `n_five_le.R1.H3.R3.H2.R1.H2.R1.H3`). If two
  four-cycles have hyperbolas sharing five points of a set with no three collinear, the conics
  coincide and the centres agree. A four-cycle `Q` with `a_Q ≥ 13` apexes has `a_Q + 4 ≥ 17` points
  on its hyperbola, so three such four-cycles with distinct centres would need `51 - 12 > 37`
  points; two with distinct centres have `a_Q + a_Q' ≤ 33`; and at most `153` four-cycles share a
  centre. Hence the four-cycles with `13` or more apexes add at most `153 * 82 = 12546` to `4 I - 50 P`.
* H4 (residual). The hypotheses of `n_five_le.R1.H3.R3.H1.R1.H2` together with
  `EX ≥ 32742 + 19 Def'`, which `main` derives from H1, H2 and H3. -/

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- The count without a per-vertex cap: a rainbow five-set, or `45288 + 19 Def' + 50 M ≤ 4 I + EX`. -/
def H1 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  (∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y) ∨
  45288 + 19 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) + 50 * ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)).card ≤
    4 * (∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card) + (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12))

/-- Parallelograms: every four-set that is a fan four-cycle at some vertex has at least four
ordered pairs of distinct faces with equal circumradius. -/
def H2 : Prop := ∀ (X : Finset ℝ²), InGeneralPosition (X : Set ℝ²) →
  ((X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card ≤
  ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)).card

/-- Incidences: `4 I ≤ 50 P + 12546`. Every apex of a fan four-cycle `Q` lies on the rectangular
hyperbola through `Q`; two four-cycles whose hyperbolas share five points of a set with no three
collinear have the same centre, so at most two centres carry a four-cycle with `13` apexes, at most
`153` four-cycles share a centre, and two four-cycles with different centres have at most `33`
apexes together. -/
def H3 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  4 * (∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card) ≤
    50 * ((X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card + 12546

/-- The residual: leaf `n_five_le.R1.H3.R3.H1.R1.H2` with `EX ≥ 32742 + 19 Def'` added. -/
def H4 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  23310 + 21 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤
    (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
    ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) →
  38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤
    222 + (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) →
  (∃ a ∈ X, ∃ r s : ℝ, r ≠ s ∧
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card ∧
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) s)).card) →
  32742 + 19 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤
    (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1.H2 := by
  intro count para inc resid X size gp hEX hull two
  rcases count X size gp with h | h
  · exact h
  · have hP := para X gp
    have hI := inc X size gp
    exact resid X size gp hEX hull two (by omega)

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1
