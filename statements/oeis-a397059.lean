import Mathlib

/-!
# A397059: an executable finite-enumeration statement

This file gives definitions and a precise conjecture, not a proof of the
conjecture.  It has not been compiled on the machine on which it was written.

A shape is a finite set of lattice cells.  Each n-cell connected shape can be
translated into [0,n-1]^2: a simple king path has at most n-1 edges, so each
coordinate span is at most n-1.  Requiring minimum x = minimum y = 0 removes
translations.  The eight transformations below, followed implicitly by this
normalization, remove rotations and reflections.  An injective binary code
selects one representative from each such orbit.

The tree graph is the INDUCED king-adjacency graph: every touching pair is an
edge.  One does not choose a spanning tree of a larger adjacency graph.

Sources, accessed 2026-12-01:
https://oeis.org/A397059
https://oeis.org/A030222
https://lefttosolve.com/p/oeis-a397059/agent.txt
-/

namespace OMA.S_oeis_a397059

abbrev Cell := ℕ × ℕ
abbrev Shape := Finset Cell

def grid (n : ℕ) : Shape := (Finset.range n).product (Finset.range n)

def KingAdjacent (p q : Cell) : Prop :=
  p ≠ q ∧ Nat.dist p.1 q.1 ≤ 1 ∧ Nat.dist p.2 q.2 ≤ 1

instance (p q : Cell) : Decidable (KingAdjacent p q) :=
  inferInstanceAs (Decidable
    (p ≠ q ∧ Nat.dist p.1 q.1 ≤ 1 ∧ Nat.dist p.2 q.2 ≤ 1))

def Normalized (s : Shape) : Prop :=
  (∃ p ∈ s, p.1 = 0) ∧ (∃ p ∈ s, p.2 = 0)

instance (s : Shape) : Decidable (Normalized s) :=
  inferInstanceAs (Decidable
    ((∃ p ∈ s, p.1 = 0) ∧ (∃ p ∈ s, p.2 = 0)))

/-- Cells reachable from `p` by at most `k` king edges inside `s`. -/
def reachable (s : Shape) (p : Cell) : ℕ → Shape
  | 0 => {p}
  | k + 1 =>
      let r := reachable s p k
      r ∪ s.filter (fun q => ∃ v ∈ r, KingAdjacent v q)

/-- The all-pairs formulation avoids making an arbitrary root choice.
For a finite set of cardinality `s.card`, this bounded search is equivalent
to ordinary graph connectivity. -/
def Connected (s : Shape) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, q ∈ reachable s p s.card

instance (s : Shape) : Decidable (Connected s) :=
  inferInstanceAs (Decidable
    (∀ p ∈ s, ∀ q ∈ s, q ∈ reachable s p s.card))

def CellLT (p q : Cell) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

instance (p q : Cell) : Decidable (CellLT p q) :=
  inferInstanceAs (Decidable
    (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)))

/-- Count each undirected induced adjacency exactly once. -/
def edgeCount (s : Shape) : ℕ :=
  ((s.product s).filter
    (fun e => KingAdjacent e.1 e.2 ∧ CellLT e.1 e.2)).card

/-- For a nonempty finite simple graph, connectivity and `e+1=v` mean tree. -/
def IsTree (s : Shape) : Prop :=
  Connected s ∧ edgeCount s + 1 = s.card

instance (s : Shape) : Decidable (IsTree s) :=
  inferInstanceAs (Decidable (Connected s ∧ edgeCount s + 1 = s.card))

def width (s : Shape) : ℕ := s.sup (fun p => p.1)
def height (s : Shape) : ℕ := s.sup (fun p => p.2)

/-- The eight members of D4, with translations already removed.
For a normalized shape, its coordinate maxima are its spans.  Subtractions
therefore do not truncate any coordinate of a cell in the shape. -/
def orientation (s : Shape) (k : ℕ) : Shape :=
  let w := width s
  let h := height s
  s.image (fun p =>
    match k with
    | 0 => (p.1, p.2)
    | 1 => (w - p.1, p.2)
    | 2 => (p.1, h - p.2)
    | 3 => (w - p.1, h - p.2)
    | 4 => (p.2, p.1)
    | 5 => (h - p.2, p.1)
    | 6 => (p.2, w - p.1)
    | _ => (h - p.2, w - p.1))

/-- Binary occupancy encoding.  It is injective on subsets of `grid n`.
Arbitrary-precision naturals are used; there is no machine-word overflow. -/
def shapeCode (n : ℕ) (s : Shape) : ℕ :=
  s.sum (fun p => 2 ^ (p.1 * n + p.2))

def Canonical (n : ℕ) (s : Shape) : Prop :=
  ∀ k ∈ Finset.range 8, shapeCode n s ≤ shapeCode n (orientation s k)

instance (n : ℕ) (s : Shape) : Decidable (Canonical n s) :=
  inferInstanceAs (Decidable
    (∀ k ∈ Finset.range 8, shapeCode n s ≤ shapeCode n (orientation s k)))

/-- Finite search space with exactly n occupied cells and no translations. -/
def normalizedShapes (n : ℕ) : Finset Shape :=
  ((grid n).powersetCard n).filter Normalized

/-- A030222: free connected n-cell polyplets, allowing holes and cycles. -/
def allCount (n : ℕ) : ℕ :=
  ((normalizedShapes n).filter
    (fun s => Canonical n s ∧ Connected s)).card

/-- A397059: free n-cell polyplets whose induced king graph is a tree. -/
def treeCount (n : ℕ) : ℕ :=
  ((normalizedShapes n).filter
    (fun s => Canonical n s ∧ IsTree s)).card

/-- Exponential growth is measured on the original domain n >= 1.
Using n+1 removes any convention concerning a zero-cell shape or 0-th roots. -/
noncomputable def rootRate (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  (a (n + 1) : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ))

def HasRootGrowthRate (a : ℕ → ℕ) (rate : ℝ) : Prop :=
  Filter.Tendsto (rootRate a) Filter.atTop (nhds rate)

/-- EReal makes this limsup defined without any implicit boundedness
assumption.  It is the limsup of exactly the same real nth-root sequence. -/
noncomputable def upperGrowthRate (a : ℕ → ℕ) : EReal :=
  Filter.limsup (fun n : ℕ => (rootRate a n : EReal)) Filter.atTop

/-- A weaker, independently named reading: equality of the two limsups.
No equivalence with `OriginalConjecture` is assumed in this file. -/
def SameUpperGrowthRate : Prop :=
  upperGrowthRate treeCount = upperGrowthRate allCount

/-- Precise chosen reading of the OEIS conjecture: both nth-root limits
exist and are the same positive number.  Existence is included explicitly;
equality of limsups alone would be a weaker statement. -/
def OriginalConjecture : Prop :=
  ∃ rate : ℝ, 0 < rate ∧
    HasRootGrowthRate treeCount rate ∧ HasRootGrowthRate allCount rate



/-- The OEIS A397059 conjecture: the tree restriction does not change the
exponential growth rate of king polyplets. -/
theorem main : OriginalConjecture := by
  sorry

end OMA.S_oeis_a397059
