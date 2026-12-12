import Mathlib

/-!
# The equilateral triangulation invariant for all flat two-tori

Source: https://mathoverflow.net/questions/489889/
Credit: @treybeathard-jpg

The question asks for conditions and values on various Riemannian surfaces.
Here we give an exact formula on the entire flat torus family. Use genuine
simplicial triangulations and intrinsic geodesic edges. Put ζ = exp(π i/3)
and normalize the torus periods to 1 and x + yζ, y > 0. A lift of any such
triangulation develops into the unit triangular tiling after a similarity.
The scaled periods are u and v. Conversely the tiling descends simplicially
exactly when the center and its six neighbors remain distinct modulo periods.
The index is the positive determinant, with two triangular faces per vertex.

The theorem in these coordinates characterizes finiteness and computes the
minimum using a least-norm denominator. The geometric correspondence is
explained in the proof file. This does not impose a curvature convention on
the separate question of higher-dimensional generalization.
-/

namespace OMA.S_mo_489889
open Set
open scoped Classical

abbrev Pt := ℤ × ℤ

def normSq (p : Pt) : ℤ := p.1^2 + p.1*p.2 + p.2^2

def star : Finset Pt := {(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)}

def det (u v : Pt) : ℤ := u.1*v.2 - u.2*v.1

/-- In coordinates 1, ζ with ζ = exp(π i/3), this says u ≠ 0 and v = (x+yζ)u. -/
def Fits (x y : ℝ) (u v : Pt) : Prop :=
  u ≠ 0 ∧ (v.1 : ℝ) = x * u.1 - y * u.2 ∧
    (v.2 : ℝ) = y * u.1 + (x + y) * u.2

def period (u v m : Pt) : Pt :=
  (m.1*u.1 + m.2*v.1, m.1*u.2 + m.2*v.2)

/-- The seven vertices around a lifted vertex are distinct modulo periods. -/
def Simplicial (u v : Pt) : Prop :=
  ∀ a ∈ star, ∀ b ∈ star, ∀ m, a - b = period u v m → a = b

def counts (x y : ℝ) : Set ℤ :=
  {n | ∃ u v, Fits x y u v ∧ Simplicial u v ∧ n = 2 * det u v}

def PrimitivePair (x y : ℝ) (u v : Pt) : Prop :=
  Fits x y u v ∧ ∀ p q, Fits x y p q → normSq u ≤ normSq p

def HasLengthSq (u v : Pt) (n : ℤ) : Prop := ∃ m, normSq (period u v m) = n

noncomputable def enlargement (u v : Pt) : ℤ :=
  if HasLengthSq u v 1 then 7 else
  if HasLengthSq u v 3 ∨ HasLengthSq u v 4 then 3 else 1

theorem main :
    ∀ x y : ℝ, 0 < y →
      ((counts x y).Nonempty ↔
        ∃ a b d : ℤ, 0 < d ∧ (d : ℝ) * x = a ∧ (d : ℝ) * y = b) ∧
      ((∃ u v, Fits x y u v) → ∃ u v, PrimitivePair x y u v) ∧
      ∀ u v, PrimitivePair x y u v →
        IsLeast (counts x y) (2 * det u v * enlargement u v) := by
  sorry

end OMA.S_mo_489889
