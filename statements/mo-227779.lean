import Mathlib

/-! # Simplicial approximation of an open subset
https://mathoverflow.net/questions/227779
-/
namespace OMA.S_mo_227779
open Set

/-- A geometric subdivision of the single closed edge [0,1], expressed by its
nonempty closed faces (points and closed subsegments). -/
structure EdgeSubdivision where
  faces : Finset (Set ℝ)
  segment : ∀ s ∈ faces, ∃ a b : ℝ, a ≤ b ∧ s = Icc a b
  cover : ⋃₀ (↑faces : Set (Set ℝ)) = Icc 0 1
  ends : ∀ a b : ℝ, Icc a b ∈ faces → a ≤ b → ({a} : Set ℝ) ∈ faces ∧ ({b} : Set ℝ) ∈ faces
  meetFace : ∀ s ∈ faces, ∀ t ∈ faces, s ≠ t → ∀ x ∈ s ∩ t, ∀ a b c d : ℝ, s = Icc a b → t = Icc c d → (x = a ∨ x = b) ∧ (x = c ∨ x = d)

def Subcomplex (K : EdgeSubdivision) (L : Finset (Set ℝ)) : Prop :=
  L ⊆ K.faces ∧ ∀ a b : ℝ, Icc a b ∈ L → a ≤ b → ({a} : Set ℝ) ∈ L ∧ ({b} : Set ℝ) ∈ L

def DeformationRetract (U X : Set ℝ) : Prop :=
  U ⊆ X ∧ ∃ H : C(unitInterval × X, X), (∀ x, H (0,x) = x) ∧
    (∀ x, (H (1,x) : ℝ) ∈ U) ∧ ∀ t (x : X), (x : ℝ) ∈ U → H (t,x) = x

/-- The open interior of one abstract 1-simplex, in its standard realization,
is a counterexample to the proposed universal construction. -/
theorem main : IsOpen (Ioo (0:ℝ) 1) ∧ Ioo (0:ℝ) 1 ⊆ Icc 0 1 ∧
    ¬ ∃ (K : EdgeSubdivision) (L : Finset (Set ℝ)), Subcomplex K L ∧
      DeformationRetract (Ioo 0 1) (⋃₀ (↑L : Set (Set ℝ))) := by sorry
end OMA.S_mo_227779
