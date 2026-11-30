import Mathlib

/-!
# Countability of minimal connected rectilinear-convex hulls

https://mathoverflow.net/questions/219515

Definition 4 and the final edit ask about the minimal connected rectilinear
hulls joining a pair of points. Minimality here is by inclusion.
-/

namespace OMA.S_mo_219515

def RectilinearConvex (S : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r : ℝ × ℝ,
    p.1 ≤ r.1 → r.1 ≤ q.1 → p.2 ≤ r.2 → r.2 ≤ q.2 →
      (p.1 = q.1 ∨ p.2 = q.2) → r ∈ S

def IsMinimalHull (p q : ℝ × ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  p ∈ S ∧ q ∈ S ∧ IsConnected S ∧ RectilinearConvex S ∧
    ∀ T ⊆ S, p ∈ T → q ∈ T → IsConnected T →
      RectilinearConvex T → S ⊆ T

theorem main : ∀ p q : ℝ × ℝ, {S | IsMinimalHull p q S}.Countable := by
  sorry

end OMA.S_mo_219515
