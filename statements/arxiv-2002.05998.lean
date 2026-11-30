import Mathlib

/-!
# B_k^m ⊊ B_k for k ∈ {4, 6} (monotonic k-bend EPG graphs)

Source: https://arxiv.org/abs/2002.05998
-- Credit: @max-otc

Claim (conjecture): for k = 4 and k = 6, the class `B_k^m` of graphs with a monotonic
k-bend EPG representation is a proper subclass of the class `B_k` of graphs with a
k-bend EPG representation, i.e. `B_k^m ⊊ B_k`.

Conventions: graphs are finite simple graphs on `Fin n`, packaged as `Σ n, SimpleGraph (Fin n)`.
A path on the grid `ℤ × ℤ` is a list of pairwise distinct grid points with at least one edge,
consecutive points at distance 1. Its bends are the places where two consecutive steps have
different directions. A path is monotonic (ascending in both columns and rows) if each step is
`(1,0)` or `(0,1)`; a path traversed in the opposite direction is covered by reversing the list.
Two vertices are adjacent iff their paths share a grid edge.
-/

namespace OMA.S_arxiv_2002_05998

/-- The step vectors of a path given as a list of grid points. -/
def dirs (l : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  (l.zip l.tail).map (fun ab => (ab.2.1 - ab.1.1, ab.2.2 - ab.1.2))

/-- The grid edges used by a path. -/
def edges (l : List (ℤ × ℤ)) : List (Sym2 (ℤ × ℤ)) :=
  (l.zip l.tail).map (fun ab => s(ab.1, ab.2))

/-- A path on the grid: distinct points, at least one edge, each step a unit step. -/
def IsGridPath (l : List (ℤ × ℤ)) : Prop :=
  l.Nodup ∧ 2 ≤ l.length ∧
    ∀ d ∈ dirs l, d = (1, 0) ∨ d = (-1, 0) ∨ d = (0, 1) ∨ d = (0, -1)

/-- The number of bends of a path. -/
def bends (l : List (ℤ × ℤ)) : ℕ :=
  (((dirs l).zip (dirs l).tail).filter (fun de => de.1 ≠ de.2)).length

/-- A path is monotonic (ascending in columns and rows). -/
def IsMonotone (l : List (ℤ × ℤ)) : Prop :=
  ∀ d ∈ dirs l, d = (1, 0) ∨ d = (0, 1)

/-- `G` has a `k`-bend EPG representation. -/
def HasEPG (k : ℕ) (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ p : Fin n → List (ℤ × ℤ),
    (∀ v, IsGridPath (p v) ∧ bends (p v) ≤ k) ∧
    ∀ u v, u ≠ v → (G.Adj u v ↔ ∃ e, e ∈ edges (p u) ∧ e ∈ edges (p v))

/-- `G` has a monotonic `k`-bend EPG representation. -/
def HasMonoEPG (k : ℕ) (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ p : Fin n → List (ℤ × ℤ),
    (∀ v, IsGridPath (p v) ∧ bends (p v) ≤ k ∧ IsMonotone (p v)) ∧
    ∀ u v, u ≠ v → (G.Adj u v ↔ ∃ e, e ∈ edges (p u) ∧ e ∈ edges (p v))

/-- The class `B_k`. -/
def B (k : ℕ) : Set (Σ n : ℕ, SimpleGraph (Fin n)) :=
  {g | HasEPG k g.1 g.2}

/-- The class `B_k^m`. -/
def Bm (k : ℕ) : Set (Σ n : ℕ, SimpleGraph (Fin n)) :=
  {g | HasMonoEPG k g.1 g.2}

theorem main : ∀ k : ℕ, (k = 4 ∨ k = 6) → Bm k ⊂ B k := by
  sorry

end OMA.S_arxiv_2002_05998
