import Mathlib
/-! # Herding sheep in a polygon
https://mathoverflow.net/questions/282234

Non-herdability of acute triangles, even with arbitrary dog relocation inside the triangle.
-/
namespace OMA.S_mo_282234
abbrev Pt := EuclideanSpace ℝ (Fin 2)
open scoped RealInnerProductSpace
def Acute (v : Fin 3 → Pt) : Prop :=
  AffineIndependent ℝ v ∧ ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 0 < ⟪v j - v i, v k - v i⟫
def Floor (v : Fin 3 → Pt) : Set Pt :=
  {p | ∃ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ p = ∑ i, w i • v i}
/-- Relaxed bark: permit any finite sequence of steps with positive outward projection. -/
def Bark (v : Fin 3 → Pt) (d : Pt) : Pt → Pt → Prop :=
  Relation.ReflTransGen (fun p q => q ∈ Floor v ∧ 0 < ⟪p - d, q - p⟫)
def CanExit (v : Fin 3 → Pt) (g : Fin 3) : List Pt → Pt → Prop
  | [], p => p = v g
  | d :: ds, p => p = v g ∨ (d ∈ Floor v ∧ p ≠ d ∧ ∃ q, Bark v d p q ∧ CanExit v g ds q)
theorem main : ∀ v : Fin 3 → Pt, Acute v → ∀ g x : Fin 3, ∀ ds : List Pt,
    ∃ s ∈ Floor v, s ≠ v x ∧ ¬ CanExit v g (v x :: ds) s := by sorry
end OMA.S_mo_282234
