import Mathlib

/-!
# Above/below directed graph on cells of arrangement of lines

Source: https://mathoverflow.net/questions/218543
Credit: @youremailaddress

Q1 asks for the exact maximum sink weight as a function of the number of lines.
A solution should give an explicit function witnessing `main`. Q2 asks about
the history of the construction.

A line is given by its slope and intercept. An admissible arrangement has
distinct slopes and has slopes of both signs, as in the source's description
of the extreme lines. For `n ≥ 2`, a shear `(x, y) ↦ (x, y - c * x)` can
make the extreme slopes have opposite signs and preserves vertical adjacency.
Concurrences of three or more lines are allowed.
-/

namespace OMA.S_mo_218543

/-- An indexed family of nonvertical lines in the real plane. -/
structure Arrangement (n : ℕ) where
  slope : Fin n → ℝ
  intercept : Fin n → ℝ

def Admissible {n : ℕ} (A : Arrangement n) : Prop :=
  Function.Injective A.slope ∧ (∃ i, A.slope i < 0) ∧ ∃ i, 0 < A.slope i

def height {n : ℕ} (A : Arrangement n) (i : Fin n) (x : ℝ) : ℝ :=
  A.slope i * x + A.intercept i

/-- A cell is specified by the lines strictly above it. Each nonempty
intersection of the indicated open half-planes is convex and is one cell. -/
def IsCell {n : ℕ} (A : Arrangement n) (s : Finset (Fin n)) : Prop :=
  ∃ x y : ℝ, (∀ i ∈ s, y < height A i x) ∧
    (∀ i ∉ s, height A i x < y)

def Cell {n : ℕ} (A : Arrangement n) := { s : Finset (Fin n) // IsCell A s }

/-- Going down across a shared edge adds exactly one line to the set above.
Conversely a segment between points in two cells whose signs differ on just
one line crosses that line in the interior of an edge, since the strict signs
for all other lines persist along the segment. The cardinality of the set
strictly increases along each arc, giving a directed acyclic graph. -/
def AdjacentBelow {n : ℕ} {A : Arrangement n} (s t : Cell A) : Prop :=
  ∃ i ∉ s.val, t.val = insert i s.val

/-- On a directed path from the top cell to the bottom cell, the sets of lines
above the cells are the successive prefixes of a permutation of all the lines. -/
def pathPrefix {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun i => i.val < k).map p.toEmbedding

/-- The source has weight one. Summing the incoming weights counts exactly
the paths from the source. The sink has all lines above it. -/
noncomputable def sinkWeight {n : ℕ} (A : Arrangement n) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : Equiv.Perm (Fin n) =>
    ∀ k : Fin (n + 1), IsCell A (pathPrefix p k.val)).card

/-- A candidate for Q1 must bound every sink weight and be attained. -/
def IsMaximum (n value : ℕ) : Prop :=
  (∀ A : Arrangement n, Admissible A → sinkWeight A ≤ value) ∧
    ∃ A : Arrangement n, Admissible A ∧ sinkWeight A = value

theorem main : ∃ answer : ℕ → ℕ, ∀ n : ℕ, 2 ≤ n → IsMaximum n (answer n) := by
  sorry

end OMA.S_mo_218543
