import Mathlib

/-!
# Collinearity in two breadth-first enumerations of the positive rationals

Manfred Weis asks which points lie on a line through an earlier pair and
which lie on a line through exactly one earlier pair. The theorem answers
both questions for the Calkin-Wilf and Stern-Brocot orders, starting at
index zero for 1/1. In both orders the binary paths label the same points.

The statement proposed in pull request 161954 gives the Calkin-Wilf
zero-pair classification. This statement also specifies the exactly-one
classifications and the result for Stern-Brocot order.

Source: https://mathoverflow.net/questions/288210
-/

namespace OMA.S_mo_288210

abbrev Word := List Bool

/-- The head denotes the outermost shear. False is the left shear. -/
def point : Word → ℤ × ℤ
  | [] => (1, 1)
  | false :: w => ((point w).1, (point w).1 + (point w).2)
  | true :: w => ((point w).1 + (point w).2, (point w).2)

/-- Heap label, starting at one, with the least significant bit first. -/
def code : Word → ℕ
  | [] => 1
  | b :: w => 2 * code w + b.toNat

inductive Order where
  | calkinWilf | sternBrocot
  deriving DecidableEq, Repr

/-- Zero-based breadth-first index. In Stern-Brocot order the outermost
shear selects the half of the row. In Calkin-Wilf order it selects the child. -/
def index (o : Order) (w : Word) : ℕ :=
  code (match o with | .calkinWilf => w | .sternBrocot => w.reverse) - 1

/-- All paths of length strictly less than the bound. -/
def shorter : ℕ → Finset Word
  | 0 => ∅
  | n + 1 => insert [] (((shorter n).image (false :: ·)) ∪ ((shorter n).image (true :: ·)))

def collinear (p q r : ℤ × ℤ) : Prop :=
  (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1)

instance (p q r : ℤ × ℤ) : Decidable (collinear p q r) :=
  inferInstanceAs (Decidable (_ = _))

/-- Order the two witnesses by their distinct heap labels so each pair
is counted once, irrespective of which enumeration orders the target. -/
def pairs (u : Finset Word) (w : Word) : Finset (Word × Word) :=
  (u ×ˢ u).filter (fun ab =>
    code ab.1 < code ab.2 ∧ collinear (point ab.1) (point ab.2) (point w))

def earlierPairs (o : Order) (w : Word) : ℕ :=
  (pairs ((shorter (w.length + 1)).filter (fun v => index o v < index o w)) w).card

def noPair (n : ℕ) : Prop := n ∈ ({0, 1, 2, 4, 5} : Finset ℕ)
def onePair (o : Order) (n : ℕ) : Prop :=
  n ∈ ({3, 6, (match o with | .calkinWilf => 10 | .sternBrocot => 8)} : Finset ℕ)

instance (n : ℕ) : Decidable (noPair n) := inferInstanceAs (Decidable (_ ∈ _))
instance (o : Order) (n : ℕ) : Decidable (onePair o n) := inferInstanceAs (Decidable (_ ∈ _))

/-- In both enumerations the five exceptional indices have no earlier
pair. The exactly-one indices depend on the enumeration. Every other
point has at least two distinct unordered pairs of earlier points. -/
theorem main : ∀ (o : Order) (w : Word),
    (earlierPairs o w = 0 ↔ noPair (index o w)) ∧
    (earlierPairs o w = 1 ↔ onePair o (index o w)) := by
  sorry

end OMA.S_mo_288210
