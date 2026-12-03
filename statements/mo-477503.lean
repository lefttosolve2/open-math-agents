import Mathlib

namespace OMA.S_mo_477503

structure Rect where
  left : ℝ
  right : ℝ
  bottom : ℝ
  top : ℝ

def Rect.points (r : Rect) : Set (ℝ × ℝ) :=
  Set.Icc r.left r.right ×ˢ Set.Icc r.bottom r.top

def Rect.Valid (r : Rect) : Prop := r.left ≤ r.right ∧ r.bottom ≤ r.top

-- A closed orthogonal polygon is represented by the closures of its interior
-- grid cells. Cutting at all vertex coordinates gives this finite union.
def region (tiles : Finset Rect) : Set (ℝ × ℝ) :=
  ⋃ t ∈ tiles, t.points

noncomputable def grid (tiles : Finset Rect) : Finset ℝ := by
  classical
  exact tiles.image Rect.left ∪ tiles.image Rect.right ∪
    tiles.image Rect.bottom ∪ tiles.image Rect.top

def Rect.OnGrid (r : Rect) (g : Finset ℝ) : Prop :=
  r.left ∈ g ∧ r.right ∈ g ∧ r.bottom ∈ g ∧ r.top ∈ g

def feasible (tiles : Finset Rect) (k : ℕ) (cover : Finset Rect) : Prop :=
  cover.card ≤ k ∧ ∀ r ∈ cover, r.Valid ∧ r.points ⊆ region tiles

-- At most k rectangles, with union area (overlap counted once).
theorem main : ∀ (tiles : Finset Rect) (k : ℕ), ∃ best : Finset Rect,
    feasible tiles k best ∧ (∀ r ∈ best, r.OnGrid (grid tiles)) ∧
    ∀ cover : Finset Rect, feasible tiles k cover →
      MeasureTheory.volume (region cover) ≤ MeasureTheory.volume (region best) := by
  sorry

end OMA.S_mo_477503
