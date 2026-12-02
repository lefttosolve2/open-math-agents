import Mathlib
/-! # Curves of constant width that contain triangles
https://mathoverflow.net/questions/403485

Inside-out question for the width objective (equivalently perimeter by Barbier's theorem).
Every given body is a smallest container for distinct triangles: use two opposite
support points and vary the third vertex off their line.
-/
namespace OMA.S_mo_403485
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def Body (K : Set Plane) (w : ℝ) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ 0 < w ∧
  ∀ u : Plane, ‖u‖ = 1 → ∃ a ∈ K, ∃ b ∈ K,
    inner ℝ u b - inner ℝ u a = w ∧
    ∀ x ∈ K, inner ℝ u a ≤ inner ℝ u x ∧ inner ℝ u x ≤ inner ℝ u b
def Tri (a b c : Plane) := convexHull ℝ ({a,b,c} : Set Plane)
def Optimal (K : Set Plane) (w : ℝ) (T : Set Plane) : Prop :=
  T ⊆ K ∧ ∀ L v, Body L v → T ⊆ L → w ≤ v
theorem main : ∀ K w, Body K w → ∃ a b : Plane, a ≠ b ∧
  ∃ c d : Plane, ¬ Collinear ℝ ({a,b,c} : Set Plane) ∧
    ¬ Collinear ℝ ({a,b,d} : Set Plane) ∧ Tri a b c ≠ Tri a b d ∧
    Optimal K w (Tri a b c) ∧ Optimal K w (Tri a b d) := by sorry
end OMA.S_mo_403485
