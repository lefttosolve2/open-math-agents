import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
Source: https://mathoverflow.net/questions/221280

Bounded curved strips give examples beyond proper convex cones. The formulas
are rational in the ambient coordinates, with nonvanishing denominators on
the indicated domains. For c ≠ 0 the boundary includes parabolic arcs.
-/
namespace OMA.S_mo_221280
def strip (c : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 - c*p.1^2 ∧ p.2 - c*p.1^2 < 1}
def quadrant : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2}
noncomputable def forward (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1/(1-p.1), (p.2-c*p.1^2)/(1-(p.2-c*p.1^2)))
noncomputable def backward (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1/(1+p.1), p.2/(1+p.2) + c*(p.1/(1+p.1))^2)

theorem main : ∀ c : ℝ, Set.MapsTo (forward c) (strip c) quadrant ∧
    Set.MapsTo (backward c) quadrant (strip c) ∧
    Set.LeftInvOn (backward c) (forward c) (strip c) ∧
    Set.LeftInvOn (forward c) (backward c) quadrant ∧
    ContDiffOn ℝ ⊤ (forward c) (strip c) ∧ ContDiffOn ℝ ⊤ (backward c) quadrant := by
  sorry
end OMA.S_mo_221280

