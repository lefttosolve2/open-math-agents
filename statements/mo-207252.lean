import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue

/-!
# Outward regions of open oriented cubics

Source: https://mathoverflow.net/questions/207252 (mathandy)
Credit: @woud420

Identify ℂ with ℝ². Use the standard regular-arc interpretation of a
specified unit normal on (0,1). The velocity is allowed to vanish at
either endpoint. Positive σ selects the left normal, negative σ the
right. P emits the normals and Q is the curve being tested. Simplicity
and the optional no-self-contact condition are not needed by the test.

The implicit normal equation F from Hanniel's answer on MathOverflow
is used here with a new endpoint test. The proposed shortcut accepting
a hit of an endpoint normal can give a false positive for open arcs.
The example below has two genuine cubics and the hit is interior on Q.

Cancel vanishing endpoint factors before turning the velocity. Then
maximize the forward projection times u(1−u)v(1−v) subject to F = 0.
A positive maximum gives a solution of two polynomial equations F = 0
and det(∇F,∇H) = 0, with H > 0, including at singular points of F.

For the boundary, pieces gives explicit parametrizations of the base,
the two limiting rays and the rational envelope. Keep precisely the
parts passing visible, a real algebraic filter using only the coefficients
and arbitrarily small boxes. This trims portions covered by other normals.
No claim that the surviving arcs always form exactly two smooth curves.
-/

namespace OMA.S_mo_207252

open Set

abbrev Plane := ℝ × ℝ
abbrev Arc := ℝ → Plane

def detP (p q : Plane) : ℝ := p.1*q.2 - p.2*q.1

def dotP (p q : Plane) : ℝ := p.1*q.1 + p.2*q.2

def crossAt (C N : Arc) (z : Plane) (t : ℝ) : ℝ := detP (N t) (z - C t)

def alongAt (C N : Arc) (z : Plane) (t : ℝ) : ℝ := dotP (N t) (z - C t)

def sweep (C N : Arc) : Set Plane :=
  {z | ∃ t ∈ Ioo (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧ z = C t + r • N t}

def reaches (C N : Arc) : Set Plane :=
  {z | ∃ t ∈ Ioo (0 : ℝ) 1, crossAt C N z t = 0 ∧ 0 < alongAt C N z t}

def closedSweep (C N : Arc) : Set Plane :=
  {z | ∃ t ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 ≤ r ∧ z = C t + r • N t}

/-- Power coefficients of the velocity, and the initial point. -/
structure Cubic where
  a : Plane
  b : Plane
  c : Plane
  d : Plane

noncomputable def point (P : Cubic) (t : ℝ) : Plane :=
  (t^3/3) • P.a + (t^2/2) • P.b + t • P.c + P.d

def speedVec (P : Cubic) (t : ℝ) : Plane := t^2 • P.a + t • P.b + P.c

def regular (P : Cubic) : Prop := ∀ t ∈ Ioo (0 : ℝ) 1, speedVec P t ≠ 0

/-- Cancel only endpoint factors, taking them positive on the open interval. -/
noncomputable def direction (P : Cubic) (t : ℝ) : Plane :=
  if P.c = 0 then
    if P.b = 0 then P.a else if P.a + P.b = 0 then P.b else t • P.a + P.b
  else if P.a + P.b + P.c = 0 then
    if P.c = P.a then P.c else P.c - t • P.a
  else speedVec P t

def turn (σ : ℝ) (v : Plane) : Plane := (-σ*v.2, σ*v.1)

noncomputable def normal (P : Cubic) (σ t : ℝ) : Plane := turn σ (direction P t)

noncomputable def unitNormal (P : Cubic) (σ t : ℝ) : Plane :=
  let v := turn σ (speedVec P t)
  (Real.sqrt (dotP v v))⁻¹ • v

noncomputable def slopeP (V : Arc) (t : ℝ) : Plane :=
  (deriv (fun x => (V x).1) t, deriv (fun x => (V x).2) t)

noncomputable def radius (P : Cubic) (σ t : ℝ) : ℝ :=
  detP (normal P σ t) (speedVec P t) / detP (slopeP (normal P σ) t) (normal P σ t)

def visible (C N : Arc) (z : Plane) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ w : Plane, |w.1 - z.1| < ε ∧ |w.2 - z.2| < ε ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, crossAt C N w t ≠ 0 ∨ alongAt C N w t ≤ 0

def pieces (P : Cubic) (σ : ℝ) : Set Plane :=
  {z | ∃ t ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 ≤ r ∧ z = point P t + r • normal P σ t ∧
    (r = 0 ∨ t = 0 ∨ t = 1 ∨ r = radius P σ t)}

def weighted (G : Plane → ℝ) (p : Plane) : ℝ :=
  p.1 * (1 - p.1) * p.2 * (1 - p.2) * G p

def stationary (F H : Plane → ℝ) (p : Plane) : Prop :=
  detP ((fderiv ℝ F p) (1, 0), (fderiv ℝ F p) (0, 1))
    ((fderiv ℝ H p) (1, 0), (fderiv ℝ H p) (0, 1)) = 0

def contact (P Q : Cubic) (σ : ℝ) : Prop :=
  ∃ v ∈ Ioo (0 : ℝ) 1, point Q v ∈ sweep (point P) (unitNormal P σ)

/-- Two polynomial equations on the closed square with one strict sign check.
The first variable belongs to the curve emitting normals. -/
def checkContact (P Q : Cubic) (σ : ℝ) : Prop :=
  let F := fun p : Plane => crossAt (point P) (normal P σ) (point Q p.2) p.1
  let G := fun p : Plane => alongAt (point P) (normal P σ) (point Q p.2) p.1
  ∃ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
    F p = 0 ∧ 0 < weighted G p ∧ stationary F (weighted G) p

def boundaryFormula (P : Cubic) (σ : ℝ) : Prop :=
  frontier (sweep (point P) (unitNormal P σ)) =
    {z | z ∈ pieces P σ ∧ visible (point P) (normal P σ) z}

def endpointExample : Prop :=
  ∃ P Q : Cubic, regular P ∧ regular Q ∧ P.a ≠ 0 ∧ Q.a ≠ 0 ∧
    (∃ v ∈ Ioo (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
      point Q v = point P 1 + r • normal P 1 1) ∧ ¬ contact P Q 1

theorem main : (∀ (P Q : Cubic) (σ : ℝ), regular P → σ ≠ 0 →
    (contact P Q σ ↔ checkContact P Q σ) ∧ boundaryFormula P σ) ∧ endpointExample := by
  sorry

end OMA.S_mo_207252
