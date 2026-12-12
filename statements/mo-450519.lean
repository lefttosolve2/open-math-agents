import Mathlib

/-!
# Equiangular spherical knot diagrams

Source: https://mathoverflow.net/questions/450519 (Ian Agol)
Credit: @asternberg

We give an arithmetic recognition criterion and two concrete examples.
Represent an oriented diagram by a cyclic traversal. Each visit is a
vertex label paired with a tag, 0 for a plain subdivision, 1 for over,
2 or 3 for under according to the orientation at the crossing. A
crossing occurs twice, once over and once under. The sign records
det(vertex, incoming under neighbor, incoming over neighbor).

Use positive homogeneous coordinates on S². Each edge is the shorter
great-circle arc between successive rays. Its interior consists of the
rays through all strictly positive combinations of its endpoints. Every
longer geodesic arc can be subdivided into short arcs with plain visits.
The disjointness check uses half-open edges and forbids all unintended
crossings. For two edge interiors, divide the four positive coefficients
by the coefficient at the initial endpoint of the second edge. Allowing
the last coefficient to be zero tests vertex hits as well.

At a vertex p, the normal p × x is, up to a common positive scale and
quarter turn, the tangent pointing toward x. The condition at an under
visit says the two signed determinants are opposite in sign and the
oriented sines and cosines give equal angles on the two sides of the
same over ray. The determinant is proportional to the signed sine
before normalization, while the dot product gives the corresponding
cosine. No right-angle exclusion is made.

This is a criterion on all subdivided signed words, so knot types are
obtained by taking the diagram classes represented by the accepted words.
It makes no assertion that a single rejected diagram rules out a knot.
The examples give eight-crossing diagrams. Each has four plain visits.
The traces are compared directly to three-strand closures. In the second
case the last identity, followed by cyclic conjugation, gives a³ b⁻³.
The standard topological names for the closures are explanatory only.
-/

namespace OMA.S_mo_450519
abbrev Word := List (ℕ × ℕ)
abbrev Turn := ℕ × ℕ × ℕ × ℕ
abbrev V (R : Type) := R × R × R

def turns (w : Word) : List Turn :=
  (List.range w.length).map fun i =>
    ((w.getD i (0,0)).1, (w.getD i (0,0)).2,
      (w.getD ((i+w.length-1)%w.length) (0,0)).1,
      (w.getD ((i+1)%w.length) (0,0)).1)

def legal (w : Word) : Bool :=
  decide (0 < w.length) && w.all fun a =>
    let H := w.filter fun b => b.1 == a.1
    if a.2 == 0 then H.length == 1 else
      H.length == 2 && H.any (fun b => b.2 == 1) &&
        H.any (fun b => b.2 == 2 || b.2 == 3)

section
variable {R : Type} [CommRing R]

def dot (u v : V R) := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2

def cross (u v : V R) : V R :=
  (u.2.1*v.2.2-u.2.2*v.2.1, u.2.2*v.1-u.1*v.2.2, u.1*v.2.1-u.2.1*v.1)

def det (p u v : V R) := dot p (cross u v)
def side (p u v : V R) := dot (cross p u) (cross p v)
def blend (x y : R) (u v : V R) : V R :=
  (x*u.1+y*v.1, x*u.2.1+y*v.2.1, x*u.2.2+y*v.2.2)

variable [LinearOrder R]

def turnOK (t : Turn) (p a b : V R) : Prop :=
  0 < dot p p ∧ 0 < side p b b ∧
  (t.2.1 < 2 → det p a b = 0 ∧ side p a b < 0)

def crossOK (t u : Turn) (p a b c : V R) : Prop :=
  (t.1 = u.1 ∧ 2 ≤ t.2.1 ∧ u.2.1 = 1) →
    (if t.2.1 = 2 then 0 < det p a c ∧ det p b c < 0
      else det p a c < 0 ∧ 0 < det p b c) ∧
    det p a c * side p b c + det p b c * side p a c = 0

def distinct (p q : V R) : Prop := 0 < side p q q ∨ dot p q < 0
end

def clear (p b q d : V ℝ) : Prop :=
  ∀ x y z : ℝ, 0 < x → 0 < y → 0 ≤ z → blend x y p b ≠ blend 1 z q d

def realizes (w : Word) (P : ℕ → V ℝ) : Prop :=
  legal w = true ∧
  (∀ t ∈ turns w, turnOK t (P t.1) (P t.2.2.1) (P t.2.2.2)) ∧
  ∀ t ∈ turns w, ∀ u ∈ turns w,
    (t.1 ≠ u.1 → distinct (P t.1) (P u.1)) ∧
    crossOK t u (P t.1) (P t.2.2.1) (P t.2.2.2) (P u.2.2.1) ∧
    (t ≠ u → clear (P t.1) (P t.2.2.2) (P u.1) (P u.2.2.2))

/-- First diagram, the closure of a three-strand torus braid. -/
def A : Word :=
  [(0,1), (10,0), (6,1), (7,2), (3,2), (1,1), (9,0), (4,1), (6,2), (2,2), (3,1), (11,0), (5,1), (4,2), (0,2), (2,1), (12,0), (7,1), (5,2), (1,2)]

/-- Second diagram, a square knot. -/
def B : Word :=
  [(0,1), (10,0), (6,2), (13,3), (5,1), (1,2), (3,0), (12,2), (6,1), (4,3), (5,2), (7,1), (12,1), (2,0), (0,3), (4,1), (13,1), (7,3), (11,0), (1,1)]

/-- Radial projection of cube corners and face centers. -/
def cube : ℕ → V ℤ
  | 0 => (-1, -1, -1)
  | 1 => (-1, -1, 1)
  | 2 => (-1, 1, -1)
  | 3 => (-1, 1, 1)
  | 4 => (1, -1, -1)
  | 5 => (1, -1, 1)
  | 6 => (1, 1, -1)
  | 7 => (1, 1, 1)
  | 8 => (-1, 0, 0)
  | 9 => (0, -1, 0)
  | 10 => (0, 0, -1)
  | 11 => (0, 0, 1)
  | 12 => (0, 1, 0)
  | 13 => (1, 0, 0)
  | _ => (0,0,0)

def directions (i : ℕ) : V ℝ := ((cube i).1,(cube i).2.1,(cube i).2.2)

/-- A letter in a three-strand braid gives the left lane of the crossing
(0 or 1) and whether the left strand passes over. -/
abbrev Braid := List (ℕ × Bool)

def first : Braid :=
  [(0,true),(1,true),(0,true),(1,true),(0,true),(1,true),(0,true),(1,true)]
def second : Braid :=
  [(0,true),(1,false),(0,true),(1,true),(0,false),(1,true),(0,false),(1,false)]

def follow (mirror : Bool) (x : Braid) (j : ℕ) : ℕ × Word :=
  ((List.range x.length).zip x).foldl (fun r letter =>
    let b := letter.2.1
    let sign := letter.2.2
    if r.1 = b ∨ r.1 = b+1 then
      let goesAbove := (decide (r.1=b) == sign)
      let tag := if goesAbove then 1 else if sign == mirror then 3 else 2
      (2*b+1-r.1, r.2 ++ [(letter.1,tag)])
    else r) (j,[])

/-- Delete plain visits and relabel each crossing by its first occurrence. -/
def canonical (w : Word) : Word :=
  let y := w.filter (fun t => t.2 != 0)
  y.map (fun t => ((y.map Prod.fst).idxOf t.1,t.2))

def sameTrace (w : Word) (x : Braid) (mirror : Bool) : Prop :=
  let a := follow mirror x 0
  let b := follow mirror x a.1
  let c := follow mirror x b.1
  a.1 = 2 ∧ b.1 = 1 ∧ c.1 = 0 ∧ canonical w = canonical (a.2 ++ b.2 ++ c.2)

theorem main :
    (∃ test : Word → Bool, Primrec test ∧ ∀ w, test w = true ↔ ∃ P, realizes w P) ∧
    realizes A directions ∧ realizes B directions ∧
    sameTrace A first false ∧ sameTrace B second true ∧
    (∀ (G : Type) [Group G] (a b : G), a*b*a = b*a*b →
      a*b⁻¹*a*b*a⁻¹*b*a⁻¹*b⁻¹ = a*(b⁻¹)^3*a^2) := by
  sorry

end OMA.S_mo_450519
