import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Sublists

/-!
# Tutte polynomials of square grid graphs
Source: https://mathoverflow.net/questions/476344 (James Propp)
Credit: @MacChan1203

An open square grid has n rows and n columns of vertices, with no wraparound.
The answer is given in transfer form. The two arguments are arbitrary elements
of any commutative ring, so one can use formal indeterminates or substitute
integers directly, including 1 in either coordinate.
-/

namespace OMA.S_mo_476344

abbrev Edge := ℕ × ℕ

/-- Vertex (i,j) has label i*n+j. Emit its right and down edges once each. -/
def grid (n : ℕ) : List Edge :=
  (List.range n).flatMap fun i =>
    (List.range n).flatMap fun j =>
      let v := i * n + j
      (if j + 1 < n then [(v, v + 1)] else []) ++
      (if i + 1 < n then [(v, v + n)] else [])

/-- Undirected connectivity by the cut characterization. No cut separating
the two vertices can be constant along every edge. -/
def Linked (p : List Edge) (a b : ℕ) : Prop :=
  ∀ C : ℕ → Prop, (∀ e ∈ p, C e.1 ↔ C e.2) → (C a ↔ C b)

open scoped Classical in
/-- Graphic rank gained by adding a list of edges to the edges in p.
This is the greedy spanning-forest definition of graphic rank at p = []. -/
noncomputable def gain (p : List Edge) : List Edge → ℕ
  | [] => 0
  | e :: a => if Linked p e.1 e.2 then gain p a else gain (e :: p) a + 1

variable {R : Type} [CommRing R]

/-- Spanning-subgraph expansion of the Tutte polynomial of the connected
grid. The full rank is n² - 1. Sublists select each edge subset once. -/
noncomputable def tutte (n : ℕ) (x y : R) : R :=
  ((grid n).sublists'.map fun a =>
    (x - 1) ^ (n*n - 1 - gain [] a) * (y - 1) ^ (a.length - gain [] a)).sum

/-- Endpoints still to be queried. -/
def live : List Edge → Finset ℕ
  | [] => ∅
  | e :: es => insert e.1 (insert e.2 (live es))

/-- A state contains only the off-diagonal pairs in the same component
on the cut. Unseen vertices are implicit singletons. -/
abbrev State := Finset Edge

def dropPast (q : State) (s : Finset ℕ) : State :=
  q.filter fun z => z.1 ∈ s ∧ z.2 ∈ s

/-- Join the two classes touched by e. Keep only live endpoints. -/
def fuse (q : State) (e : Edge) (s : Finset ℕ) : State :=
  let block := s.filter fun i =>
    i = e.1 ∨ (i, e.1) ∈ q ∨ i = e.2 ∨ (i, e.2) ∈ q
  dropPast q s ∪ ((block ×ˢ block).filter fun z => z.1 ≠ z.2)

/-- Transfer expression, indexed by the unprocessed suffix, the cut
partition and remaining rank budget. Equal triples can share one gate.
Loops contribute y. A successful join spends one unit of rank. -/
def transfer (x y : R) : List Edge → State → ℕ → R
  | [], _, k => (x - 1) ^ k
  | e :: es, q, k =>
    let s := live es
    let skip := transfer x y es (dropPast q s) k
    if e.1 = e.2 ∨ e ∈ q then y * skip
    else skip + transfer x y es (fuse q e s) (k - 1)

/-- The complete bivariate answer for every size requested, in factored form. -/
theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 16 → ∀ (R : Type) [CommRing R] (x y : R),
    tutte n x y = transfer x y (grid n) ∅ (n*n - 1) := by
  sorry

end OMA.S_mo_476344
