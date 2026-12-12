import Mathlib

/-!
# A two-bend mirror-symmetric three-rope tangle

Source: https://mathoverflow.net/questions/235759 (Charles Dupont)
Credit: @asternberg

The post leaves simplicity and binding qualitative. We use the convex
hull of the six axis ends as the tangle region, namely the unit
octahedron. Ropes are proper, touching the boundary only at their ends.
Count bends inside the region. Straight radial tails can be added outside.

For a checkable binding criterion, close the two bent ropes by their
short boundary edges. The middle rope threads each triangular disk once
in its strict interior, transversely. Thus the two closed components have
linking number of absolute value one with the axis closed outside. We
also give the four crossings directly in the projection (2x+y,z), with
depth x−2y. The opposite sides of a triangle have opposite over/under
status at the two crossings. The second bent rope is the central inverse.
Central inversion is reflection followed by a half-turn.

The lower bound applies to every matching of the six ends by three
disjoint proper polygonal ropes in this region. The word "simplest"
here refers to the number of bends and the stated closure convention.
-/
namespace OMA.S_mo_235759
open Set
noncomputable section
abbrev V := ℝ × ℝ × ℝ

def X : V := (1,0,0)
def Y : V := (0,1,0)
def Z (t : ℝ) : V := (0,0,t)
def pin (x : V) := x=X ∨ x= -X ∨ x=Y ∨ x= -Y ∨ x=Z 1 ∨ x=Z (-1)
def interiorO (x : V) := |x.1| + |x.2.1| + |x.2.2| < 1

def leg (e b : V) (t : ℝ) := (1-t) • e + t • b
def arc (e b : V) := leg e b '' Icc 0 1
def rope (b : V) := arc X b ∪ arc Y b
def opposite (R : Set V) := (fun x => -x) '' R
def core := Z '' Icc (-1) 1
def screen (x : V) : ℝ × ℝ := (2*x.1+x.2.1,x.2.2)
def depth (x : V) := x.1-2*x.2.1

def pierces (b : V) (t : ℝ) : Prop :=
  ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u+v+w=1 ∧
    u • X + v • Y + w • b = Z t

def transverse (b : V) : Prop :=
  (X.1-b.1)*(Y.2.1-b.2.1) - (X.2.1-b.2.1)*(Y.1-b.1) ≠ 0

def crossing (e b : V) (t : ℝ) : Prop :=
  ∃ x ∈ arc e b, screen x = screen (Z t)

def tangle (b : V) : Prop :=
  (∀ e ∈ ({X,Y} : Set V), Function.Injective (leg e b) ∧
    ∀ t ∈ Ioc (0:ℝ) 1, interiorO (leg e b t)) ∧
  arc X b ∩ arc Y b = {b} ∧
  Disjoint (rope b) (opposite (rope b)) ∧
  Disjoint (rope b) core ∧ Disjoint (opposite (rope b)) core ∧
  opposite (rope b ∪ opposite (rope b) ∪ core) = rope b ∪ opposite (rope b) ∪ core ∧
  transverse b ∧
  (∃ t ∈ Ioo (0:ℝ) 1, ∀ r, pierces b r ↔ r=t) ∧
  Set.InjOn screen (rope b) ∧
  Disjoint (screen '' rope b) (screen '' opposite (rope b)) ∧
  ∃ u v : ℝ, 0 < v ∧ v < u ∧ u < 1 ∧
    (∀ t, crossing X b t ↔ t=u) ∧ (∀ t, crossing Y b t ↔ t=v) ∧
    (∀ x ∈ arc X b, screen x = screen (Z u) → 0 < depth x) ∧
    (∀ x ∈ arc Y b, screen x = screen (Z v) → depth x < 0)

def properStraight (p q : V) : Prop :=
  pin p ∧ pin q ∧ ∀ t ∈ Ioo (0:ℝ) 1, interiorO (leg p q t)

theorem main :
    (∀ p q h : ℝ, 0 < p → 0 < q → 0 < h → p+q+h < 1 →
      tangle (-p,-q,h)) ∧
    (∀ p q r s : V, properStraight p q → properStraight r s →
      (0 : V) ∈ arc p q ∩ arc r s) ∧
    (∀ x : V, let mirror := fun y : V => (-y.1,y.2.1,y.2.2)
              let turn := fun y : V => (y.1,-y.2.1,-y.2.2)
              turn (mirror x) = -x) := by
  sorry

end
end OMA.S_mo_235759
