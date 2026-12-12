import Mathlib

/-!
# Spherical geodesic nets by algebraic families and total length

Source: https://mathoverflow.net/questions/407338 (Leo Moos)
Credit: @asternberg

For each finite directed incidence table and list of positive integer
weights we give an exact real-algebraic description of all the embedded
nets on the unit two-sphere. Orientations are bookkeeping. Each edge is
a positive arc of a great circle traversed once at most. Full circles
give loops. Multiplicity is recorded on the arc. There is no valence or
generic-position restriction. The parameters include the initial unit
tangents, so antipodal endpoints are allowed.

The test below uses polynomial relations, comparisons, finite sums and
products, and quantification over points of the unit circle (pairs of
reals). It has no angle, length or trigonometric oracle. Set q = 5 for
the requested cutoff 10π. Listing finite tables and their tests gives
families with coordinates in a fixed frame, allowing repeated descriptions
by relabeling, reorientation and isometries. Families need not be discrete.

For fixed incidence and multiplicities the set of possible total lengths
is finite, and the corresponding points exp(i·length) are algebraic.
-/

namespace OMA.S_mo_407338
open Complex
open scoped Real
noncomputable section

abbrev Vec := Fin 3 → ℝ
structure Graph (n k : ℕ) where
  src : Fin k → Fin n
  dst : Fin k → Fin n
  extra : Fin k → ℕ

structure Frame (n k : ℕ) where
  p : Fin n → Vec
  v : Fin k → Vec

variable {n k : ℕ}
def weight (g : Graph n k) (e : Fin k) := g.extra e + 1

def dot (x y : Vec) := ∑ j, x j * y j
def point (g : Graph n k) (a : Frame n k) (e : Fin k) (u : ℂ) : Vec :=
  fun j => u.re * a.p (g.src e) j + u.im * a.v e j
def back (g : Graph n k) (a : Frame n k) (e : Fin k) (u : ℂ) : Vec :=
  fun j => u.im * a.p (g.src e) j - u.re * a.v e j

def circle (z : ℂ) : Prop := z.re^2 + z.im^2 = 1

def balanced (g : Graph n k) (a : Frame n k) (z : Fin k → ℂ) : Prop :=
  (∀ i, dot (a.p i) (a.p i) = 1) ∧
  (∀ e, dot (a.v e) (a.v e) = 1 ∧ dot (a.p (g.src e)) (a.v e) = 0 ∧
    point g a e (z e) = a.p (g.dst e)) ∧
  ∀ i j, ∑ e, (weight g e : ℝ) *
    ((if g.src e = i then a.v e j else 0) +
     (if g.dst e = i then back g a e (z e) j else 0)) = 0

def embedded (g : Graph n k) (a : Frame n k) (inside : Fin k → ℂ → Prop) : Prop :=
  Function.Injective a.p ∧
  (∀ e u, inside e u → ∀ i, point g a e u ≠ a.p i) ∧
  ∀ e f, e ≠ f → ∀ u v, inside e u → inside f v → point g a e u ≠ point g a f v

def phase (t : ℝ) : ℂ := exp ((t:ℂ)*I)
def total (g : Graph n k) (l : Fin k → ℝ) := ∑ e, (weight g e : ℝ) * l e

def net (g : Graph n k) (a : Frame n k) (l : Fin k → ℝ) : Prop :=
  (∀ e, 0 < l e ∧ l e ≤ 2*π) ∧ balanced g a (fun e => phase (l e)) ∧
  embedded g a (fun e u => ∃ t : ℝ, 0 < t ∧ t < l e ∧ phase t = u)

def earlier (u v : ℂ) : Prop :=
  (0 ≤ u.im ∧ v.im < 0) ∨
  (0 ≤ u.im ∧ 0 ≤ v.im ∧ v.re < u.re) ∨
  (u.im < 0 ∧ v.im < 0 ∧ u.re < v.re)

def interiorArc (v u : ℂ) : Prop :=
  circle u ∧ u ≠ 1 ∧ (v = 1 ∨ earlier u v)

open scoped Classical in
def sweep : List ℂ → ℕ × ℂ
  | [] => (0,1)
  | z :: l =>
    let r := sweep l
    (r.1 + (if z = 1 ∨ earlier (r.2*z) r.2 then 1 else 0), r.2*z)

def within (q : ℕ) (s : ℕ × ℂ) : Prop := s.1 < q ∨ (s.1 = q ∧ s.2 = 1)

def test (g : Graph n k) (q : ℕ) (a : Frame n k) (z : Fin k → ℂ) : Prop :=
  (∀ e, circle (z e)) ∧ balanced g a z ∧ embedded g a (fun e => interiorArc (z e)) ∧
  within q (sweep ((List.ofFn fun e => List.replicate (weight g e) (z e)).flatten))

theorem main :
    ∀ (n k : ℕ) (g : Graph n k),
    (∀ q a z, test g q a z ↔
      ∃ l, net g a l ∧ (∀ e, phase (l e) = z e) ∧ total g l ≤ 2*π*q) ∧
    (∃ P : Polynomial ℚ, P ≠ 0 ∧ ∀ a l, net g a l → Polynomial.aeval (phase (total g l)) P = 0) ∧
    Set.Finite {t : ℝ | ∃ a l, net g a l ∧ total g l = t} := by
  sorry

end
end OMA.S_mo_407338
