import Mathlib

/-!
# Minimal covers instead of tilings in Maxwell Allman's problem

Source: https://mathoverflow.net/questions/248225
Credit: @youremailaddress

The square is normalized to the unit square. Covering and irredundancy are
with respect to that square, and contact with a polygon's boundary counts as
an intersection.
-/

namespace OMA.S_mo_248225

abbrev Point := ℝ × ℝ

def square : Set Point := Set.Icc 0 1 ×ˢ Set.Icc 0 1

def IsPolygon (P : Set Point) : Prop :=
  (interior P).Nonempty ∧ ∃ V : Finset Point, P = convexHull ℝ (V : Set Point)

def Covers (F : Finset (Set Point)) : Prop :=
  ∀ p ∈ square, ∃ P ∈ F, p ∈ P

def Irredundant (F : Finset (Set Point)) : Prop :=
  ∀ P ∈ F, ∃ p ∈ square, p ∈ P ∧ ∀ Q ∈ F, Q ≠ P → p ∉ Q

noncomputable def LineBound (F : Finset (Set Point)) (k : ℕ) : Prop := by
  classical
  exact ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    (F.filter fun P => ∃ p ∈ P, a * p.1 + b * p.2 = c).card ≤ k

theorem main : ∀ k : ℕ, ∃ N : ℕ, ∀ F : Finset (Set Point),
    (∀ P ∈ F, IsPolygon P) → Covers F → Irredundant F → LineBound F k → F.card ≤ N := by
  sorry

end OMA.S_mo_248225
