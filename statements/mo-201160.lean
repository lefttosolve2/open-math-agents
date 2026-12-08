import Mathlib

/-!
# Is there a universal straightedge and compass construction of a segment incommensurable to a given one in the hyperbolic plane?

Source: https://mathoverflow.net/questions/201160
Credit: @bufoproover

Is there a single hyperbolic straightedge-and-compass algorithm that, given any
segment of positive length, halts after finitely many steps and returns a segment
whose length divided by the input length is irrational? The algorithm is fixed
independently of the input length; finite geometric tests may govern branching,
and no common bound on the number of steps is required. The source conjectures
that no such algorithm exists.

In the Euclidean plane the diagonal of a square on the input segment works.
Without the universality requirement, the source instead uses Bolyai's
construction of a segment of Schweikart's length from an arbitrary input
segment. Schweikart's length is the length of a perpendicular for which the
asymptotic parallel through its free endpoint makes angle π/4 with the
perpendicular. One could use the resulting segment if it is incommensurable
with the input, and otherwise construct a segment incommensurable with it.
This case distinction is not a permitted test of commensurability.

Use the upper half-plane with its hyperbolic metric. The initial point list
consists only of the two distinct input endpoints, in order. All point and test
indices start at zero. A straightedge line is specified by two distinct known
points; a compass circle is specified by a known center and the positive radius
of a known segment. Curves can be referred to by these defining indices.
Intersecting distinct curves appends all their intersection points, with no
duplicates within that intersection list, in any order, and reports their
number, possibly zero. An auxiliary point may be taken in the plane or on a
specified curve, optionally restricted to a relatively open region defined by
a permitted test. Success must not depend on which admissible auxiliary point
or intersection ordering is chosen.

The controller is computable on the finite list of discrete replies. Its fixed
tests on tuples of known points are isometry-invariant semialgebraic predicates:
finite disjunctions of finite conjunctions of integer-polynomial equalities
and strict positivity conditions in the point coordinates. Coordinates are
used to specify the model, not supplied as measurements to the controller.
The command tags are 0 for halt with two output indices, 1 for auxiliary
choice, 2 for intersection, 3 for a Boolean test, and 4 for a discrete step
that changes no points. Tests report 1 for true and 0 for false; auxiliary
choices and discrete steps report 0. An invalid command or an unavailable
choice does not count as a halt. Every run must terminate at a valid halt with
an irrational output-to-input length ratio. The ratio uses the hyperbolic
distances themselves, or equivalently the logarithms of their exponentials.
-/

namespace OMA.S_mo_201160

abbrev Point := UpperHalfPlane

def geodesic (a b : Point) : Set Point :=
  {p | (b.re - a.re) * (Complex.normSq (p : ℂ) - Complex.normSq (a : ℂ)) =
       (p.re - a.re) * (Complex.normSq (b : ℂ) - Complex.normSq (a : ℂ))}

def Draw (s : List Point) (code : List ℕ) (C : Set Point) : Prop :=
  match code with
  | [i, j] =>
      ∃ a b : Point, s[i]? = some a ∧ s[j]? = some b ∧
        a ≠ b ∧ C = geodesic a b
  | [i, j, k] =>
      ∃ o a b : Point, s[i]? = some o ∧ s[j]? = some a ∧ s[k]? = some b ∧
        a ≠ b ∧ C = Metric.sphere o (dist a b)
  | _ => False

abbrev Test := (n : ℕ) × Set (Fin n → Point)

def PolynomialSign {n : ℕ} (p : Fin n → Point)
    (a : Bool × MvPolynomial (Fin n × Bool) ℤ) : Prop :=
  let v := MvPolynomial.eval₂ (Int.castRingHom ℝ)
    (fun j : Fin n × Bool => if j.2 = true then (p j.1).im else (p j.1).re) a.2
  if a.1 = true then v = 0 else 0 < v

def IsGeometricTest (T : Test) : Prop :=
  (∃ clauses : List (List (Bool × MvPolynomial (Fin T.1 × Bool) ℤ)),
    ∀ p : Fin T.1 → Point,
      p ∈ T.2 ↔ ∃ clause ∈ clauses, ∀ a ∈ clause, PolynomialSign p a) ∧
  (∀ (e : Point ≃ᵢ Point) (p : Fin T.1 → Point),
    (fun i => e (p i)) ∈ T.2 ↔ p ∈ T.2)

def TestHolds (T : Test) (ps : List Point) : Prop :=
  ∃ p : Fin T.1 → Point, List.ofFn p = ps ∧ p ∈ T.2

def readPoints (s : List Point) (js : List ℕ) : Option (List Point) :=
  js.mapM (fun j => s[j]?)

abbrev Command := ℕ × List ℕ × List ℕ

abbrev Controller := List ℕ → Command

abbrev State := List ℕ × List Point

def Step (tests : List Test) (cmd : Command) (s t : List Point) (reply : ℕ) : Prop :=
  match cmd with
  | (1, c, args) =>
      reply = 0 ∧
        ∃ C : Set Point, ((c = [] ∧ C = Set.univ) ∨ Draw s c C) ∧
          ∃ U : Set C,
            ((args = [] ∧ U = Set.univ) ∨
              ∃ (k : ℕ) (js : List ℕ) (T : Test) (ps : List Point),
                args = k :: js ∧ tests[k]? = some T ∧ readPoints s js = some ps ∧
                  U = {p : C | TestHolds T (ps ++ [p.val])}) ∧
            IsOpen U ∧ (∃ p ∈ U, t = s ++ [p.val])
  | (2, c, d) =>
      ∃ (C D : Set Point) (ps : List Point),
        Draw s c C ∧ Draw s d D ∧ C ≠ D ∧ ps.Nodup ∧
          (∀ p : Point, p ∈ ps ↔ p ∈ C ∩ D) ∧
          t = s ++ ps ∧ reply = ps.length
  | (3, k :: js, []) =>
      ∃ (T : Test) (ps : List Point),
        tests[k]? = some T ∧ readPoints s js = some ps ∧ ps.length = T.1 ∧
          t = s ∧ ((reply = 1 ∧ TestHolds T ps) ∨ (reply = 0 ∧ ¬ TestHolds T ps))
  | (4, [], []) => reply = 0 ∧ t = s
  | _ => False

def Next (tests : List Test) (control : Controller) (s t : State) : Prop :=
  ∃ reply : ℕ, t.1 = s.1 ++ [reply] ∧ Step tests (control s.1) s.2 t.2 reply

def SolvesAt (tests : List Test) (control : Controller) (a b : Point) : Prop :=
  let start : State := ([], [a, b])
  let R := Next tests control
  Acc (fun t s => R s t) start ∧
    ∀ s : State, Relation.ReflTransGen R start s →
      (∃ t, R s t) ∨
        ∃ (i j : ℕ) (p q : Point),
          control s.1 = (0, [i, j], []) ∧
            (s.2)[i]? = some p ∧ (s.2)[j]? = some q ∧
            Irrational (dist p q / dist a b)

theorem main :
    ¬ (∃ (tests : List Test) (control : Controller),
      (∀ T ∈ tests, IsGeometricTest T) ∧ Computable control ∧
        ∀ a b : Point, a ≠ b → SolvesAt tests control a b) := by
  sorry

end OMA.S_mo_201160
