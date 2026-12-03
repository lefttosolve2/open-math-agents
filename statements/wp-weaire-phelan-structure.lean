import Mathlib

/-!
# Kelvin problem (Weaire-Phelan structure optimality)

Source: https://en.wikipedia.org/wiki/Weaire%E2%80%93Phelan_structure
Credit: @JosiahMcj

The Kelvin problem asks for the partition of 3-space into cells of equal volume that has
the least surface area per cell. The Weaire-Phelan structure (Weaire and Phelan, 1993)
has mean surface area 2.65854 per unit cell volume, less than any other partition found
(Kelvin's bitruncated cubic honeycomb attains 2.65866). The conjecture here states that
no partition of space into unit-volume cells attains less than the Weaire-Phelan value.

This statement is over convex-cell tessellations (the quantity is the surface area per
unit volume, since every cell has unit volume). The known relaxation to warped
minimal-surface cells is the open geometry outside this statement.
-/

namespace OMA.S_wp_weaire_phelan_structure

open MeasureTheory Set Topology

/-- The canonical model of 3-space used here. -/
abbrev R3 : Type := ℝ × ℝ × ℝ

/-- A tessellation: a collection of cells with pairwise disjoint interiors whose union
is all of space. -/
def Tessellation (S : Set (Set R3)) : Prop :=
  (Pairwise fun A B : Set R3 => interior A ∩ interior B = ∅) ∧ ⋃₀ S = univ

/-- An admissible cell: convex, compact, of unit volume. -/
def AdmissibleCell (A : Set R3) : Prop := Convex ℝ A ∧ IsCompact A ∧ volume A = 1

/-- Local finiteness: every point of space has a neighbourhood that meets finitely many
cells. -/
def LocallyFinite (S : Set (Set R3)) : Prop :=
  ∀ x : R3, ∃ N ∈ nhds x, {A : Set R3 | A ∈ S ∧ A ∩ N ≠ ∅}.Finite

/-- The closed cube of side `2R` centred at the origin. -/
def cube (R : ℝ) : Set R3 := Set.Icc (-R) R ×ˢ Set.Icc (-R) R ×ˢ Set.Icc (-R) R

/-- The total boundary area of the cells lying inside the cube of radius `R`. -/
noncomputable def windowArea (S : Set (Set R3)) (R : ℝ) : ℝ :=
  (volume (⋃ A ∈ S, frontier A ∩ cube R)).toReal

/-- The surface-area density of a locally finite tessellation: the upper asymptotic
density of the union of the cells' boundaries as the observed window grows. -/
noncomputable def areaDensity (S : Set (Set R3)) : ℝ :=
  sSup {a : ℝ | ∃ W : ℝ, ∀ R : ℝ, W ≤ R → a ≤ windowArea S R}

/-- The mean surface area per unit volume of the Weaire-Phelan structure. -/
noncomputable def AWP : ℝ := 2.65854

/-- **Kelvin problem (Weaire-Phelan conjecture):** every locally finite tessellation of
3-space into convex unit-volume cells has surface-area density at least that of the
Weaire-Phelan structure. -/
theorem main : ∀ S : Set (Set R3), Tessellation S → (∀ A ∈ S, AdmissibleCell A) →
    LocallyFinite S → AWP ≤ areaDensity S := sorry

end OMA.S_wp_weaire_phelan_structure
