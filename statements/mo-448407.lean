import Mathlib

/-! Distinct interior intersections in complete straight-line drawings.
MathOverflow 448407, asked by Manfred Weis.

The vertices are distinct points, no three collinear. Count each meeting
location once, even if several open segments pass through it. For every k,
membership is equivalent to a finite disjunction of first-order tests on real
coordinates. Fixed finite index quantifiers expand into finite Boolean
combinations. In addition, the conjectured first gap at two is genuine. -/

namespace OMA.S_mo_448407

abbrev Pt := ℝ × ℝ

def orient (a b c : Pt) : ℝ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

def mix (a b : Pt) (t : ℝ) : Pt :=
  ((1-t)*a.1+t*b.1,(1-t)*a.2+t*b.2)

def inside (z a b : Pt) : Prop := ∃ t : ℝ, 0 < t ∧ t < 1 ∧ z=mix a b t

def general (S : Finset Pt) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a≠b → a≠c → b≠c → orient a b c≠0

def crossing (S : Finset Pt) (z : Pt) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
    a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧ inside z a b ∧ inside z c d

def realizes (S Z : Finset Pt) : Prop := general S ∧ ∀ z, z∈Z ↔ crossing S z

def spectrum (k : ℕ) : Prop := ∃ S Z : Finset Pt, Z.card=k ∧ realizes S Z

def coordinateTest (n k : ℕ) : Prop :=
  ∃ p : Fin n → Pt, ∃ q : Fin k → Pt, Function.Injective q ∧
    (∀ i j l, p i≠p j → p i≠p l → p j≠p l → orient (p i) (p j) (p l)≠0) ∧
    ∀ z, (∃ h, q h=z) ↔
      ∃ a b c d, p a≠p b ∧ p a≠p c ∧ p a≠p d ∧ p b≠p c ∧ p b≠p d ∧ p c≠p d ∧
        inside z (p a) (p b) ∧ inside z (p c) (p d)

theorem main : (∀ k, spectrum k ↔ ∃ n ≤ 4*k, coordinateTest n k) ∧ ¬spectrum 2 := by
  sorry

end OMA.S_mo_448407
