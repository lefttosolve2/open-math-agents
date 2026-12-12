import Mathlib

-- Source: merged statements/oeis-a194443.lean (@sturdy4days) via upstream main

/-!
# A194697: a(n) = 2*A194695(n).

Source: https://oeis.org/A194697
Credit: @thewalkingperson

OEIS name and comment (Omar E. Pol, 2011): the sequence is defined by
a(n) = 2*A194695(n), and conjecturally a(n) is the number of toothpicks or
D-toothpicks added to the structure of A194442 at stage 2^k+n as k tends to
infinity; rows of A194443 written as a triangle appear to converge to it.
Hence the conjectural content is not the defining identity but the limit
statement in `main`, with the narrow triangle and the corner defined
independently. For each fixed n >= 1 the integer sequence
k ↦ (number added at stage 2^k+n) converging to a finite limit means it is
eventually constant, which is the form `(∀ᶠ k in atTop, …)` used below; this
is the literal reading of the OEIS comment, with no extra threshold claimed.

Narrow triangle: the definitions `Point` through `structureAt` below are
copied verbatim from the merged statement of A194443 (only the merged name
`a` is renamed to `a194443` here, to sit next to `a194695`). In that system
the seed is the forward diagonal (0,0)-(1,1); at every stage every exposed
endpoint (a vertex with exactly one neighbor) other than the fixed origin
and lying in the active wedge x <= 2y, y <= 2x branches in the two
45-degree forward directions; a branch may end outside the wedge, leaving a
dead tip; candidates duplicating or crossing existing diagonals, or crossing
a same-stage diagonal, are dropped. Endpoints retry at later stages while
they remain exposed.

Corner structure (A194694/A194695), in the same coordinates and with the
same retry semantics, using sets because the preinstalled part is infinite:
the staircase with segments (-i-1,i)-(-i,i) and (-i-1,i)-(-i-1,i+1) for
i >= 0 is already present at stage 0. Its only exposed endpoint is (0,0),
whose sole staircase neighbor is (-1,0); from (0,0) the two diagonal
branches to (1,1) and (1,-1) are added at corner stage 1. Corner activity
is the one-sided wedge x <= 2y applied to the generating endpoint (the
second merged inequality belongs to the full narrow triangle, whose other
side is the mirror corner; the origin is not excluded here because (0,0)
is precisely the live corner endpoint). There is no far-endpoint region
restriction, matching the merged narrow semantics.

Checked by direct simulation of exactly these rules: A194443 stages 0..67,
A194695 stages 1..19, A194694 cumulative stages 0..19, and
A194697 stages 1..19 given by twice A194695.
-/

namespace OMA.S_oeis_a194697

/-- A point of the infinite square lattice Z x Z. -/
abbrev Point := ℤ × ℤ

/-- An undirected segment represented with its endpoints in canonical order. -/
abbrev Edge := Point × Point

/-- Lexicographic comparison on grid points used to canonicalize undirected edges. -/
def ptLe (u v : Point) : Bool :=
  u.1 < v.1 || (u.1 == v.1 && u.2 ≤ v.2)

/-- Canonical undirected edge joining u and v. -/
def mkEdge (u v : Point) : Edge :=
  if ptLe u v then (u, v) else (v, u)

/-- True iff e is a diagonal D-toothpick (both coordinates change). -/
def isDiag (e : Edge) : Bool :=
  e.1.1 != e.2.1 && e.1.2 != e.2.2

/-- For a diagonal D-toothpick across a unit cell, the unique crossing diagonal of that cell. -/
def oppDiag (e : Edge) : Edge :=
  mkEdge (e.1.1, e.2.2) (e.2.1, e.1.2)

/-- The two 45-degree forward turns from step direction d (135 degrees from the incoming edge). -/
def branchDirs (d : ℤ × ℤ) : List (ℤ × ℤ) :=
  if d.1 = 0 then [(1, d.2), (-1, d.2)]
  else if d.2 = 0 then [(d.1, 1), (d.1, -1)]
  else [(d.1, 0), (0, d.2)]

/-- All grid points appearing as endpoints of segments in S. -/
def vertices (S : Finset Edge) : Finset Point :=
  S.biUnion fun e => {e.1, e.2}

/-- Neighbors of v in the segment structure S. -/
def neighbors (S : Finset Edge) (v : Point) : Finset Point :=
  (S.filter fun e => e.1 = v ∨ e.2 = v).image fun e =>
    if e.1 = v then e.2 else e.1

/-- Candidates from exposed endpoints in the active part of the narrow wedge.
The backward end of the initial diagonal stays fixed. -/
def rawCandidates (S : Finset Edge) : Finset Edge :=
  (vertices S).biUnion fun v =>
    let nbrs := neighbors S v
    if nbrs.card = 1 ∧ v ≠ (0, 0) ∧ v.1 ≤ 2*v.2 ∧ v.2 ≤ 2*v.1 then
      nbrs.biUnion fun u =>
        let d := (v.1 - u.1, v.2 - u.2)
        (branchDirs d).toFinset.image fun nd =>
          mkEdge v (v.1 + nd.1, v.2 + nd.2)
    else ∅

/-- Candidates that neither duplicate an existing segment nor cross an existing diagonal. -/
def freeCandidates (S : Finset Edge) : Finset Edge :=
  (rawCandidates S).filter fun e =>
    e ∉ S ∧ ¬ (isDiag e = true ∧ oppDiag e ∈ S)

/-- New segments added in one stage (also rejecting pairs of same-stage crossing diagonals). -/
def addedEdges (S : Finset Edge) : Finset Edge :=
  let cands := freeCandidates S
  cands.filter fun e => ¬ (isDiag e = true ∧ oppDiag e ∈ cands)

/-- Advance the toothpick structure by one stage. -/
def step (S : Finset Edge) : Finset Edge :=
  S ∪ addedEdges S

/-- The initial forward diagonal of the narrow triangle. -/
def seed : Finset Edge := { mkEdge (0,0) (1,1) }

/-- The accumulated narrow-triangle structure after the given number of stages. -/
def structureAt : ℕ → Finset Edge
  | 0 => ∅
  | 1 => seed
  | n + 2 => step (structureAt (n + 1))

/-- The number of segments added at a stage in the narrow triangle,
with OEIS offset zero (A194443). -/
def a194443 : ℕ → ℕ
  | 0 => 0
  | 1 => seed.card
  | n + 2 => (addedEdges (structureAt (n + 1))).card

/-- The preinstalled corner staircase at stage 0: segments
(-i-1,i)-(-i,i) and (-i-1,i)-(-i-1,i+1) for i >= 0. Its only exposed
endpoint is (0,0), with sole neighbor (-1,0). -/
def cornerStaircase : Set Edge :=
  {e | ∃ i : ℤ, 0 ≤ i ∧
    (e = mkEdge (-i - 1, i) (-i, i) ∨ e = mkEdge (-i - 1, i) (-i - 1, i + 1))}

/-- Neighbors of a point in a set of segments. -/
def cornerNeighbors (S : Set Edge) (v : Point) : Set Point :=
  {u | mkEdge u v ∈ S}

/-- Candidates from exposed endpoints in the one-sided corner wedge
x <= 2y. Exposed endpoints retry at later stages while they remain exposed,
and a branch may end outside the wedge. -/
def cornerRawCandidates (S : Set Edge) : Set Edge :=
  {e | ∃ v u nd, mkEdge u v ∈ S ∧ (cornerNeighbors S v).ncard = 1 ∧
    v.1 ≤ 2 * v.2 ∧ nd ∈ branchDirs (v.1 - u.1, v.2 - u.2) ∧
    e = mkEdge v (v.1 + nd.1, v.2 + nd.2)}

/-- Candidates that neither duplicate an existing segment nor cross an
existing diagonal. -/
def cornerFreeCandidates (S : Set Edge) : Set Edge :=
  {e | e ∈ cornerRawCandidates S ∧ e ∉ S ∧
    ¬ (isDiag e = true ∧ oppDiag e ∈ S)}

/-- New corner segments added in one stage (also rejecting pairs of
same-stage crossing diagonals). -/
def cornerAddedEdges (S : Set Edge) : Set Edge :=
  {e | e ∈ cornerFreeCandidates S ∧
    ¬ (isDiag e = true ∧ oppDiag e ∈ cornerFreeCandidates S)}

/-- Advance the corner structure by one stage. -/
def cornerStep (S : Set Edge) : Set Edge :=
  S ∪ cornerAddedEdges S

/-- The accumulated corner structure after the given number of stages;
stage 0 is the preinstalled staircase. -/
def cornerStructureAt : ℕ → Set Edge
  | 0 => cornerStaircase
  | n + 1 => cornerStep (cornerStructureAt n)

/-- A194695, with OEIS offset 1: segments added at corner stage n+1 from the
structure after n stages. In particular stage 1 adds the two diagonal
branches from (0,0). -/
noncomputable def a194695 : ℕ → ℕ
  | 0 => 0
  | n + 1 => (cornerAddedEdges (cornerStructureAt n)).ncard

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∀ᶠ k : ℕ in Filter.atTop, a194443 (2 ^ k + n) = 2 * a194695 n := by
  sorry

end OMA.S_oeis_a194697
