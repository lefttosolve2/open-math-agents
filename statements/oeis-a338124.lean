import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Set.Card
import Mathlib.Topology.Connected.Basic

/-!
# OEIS A338124: edges formed by rays from three points on a circle

Source: https://oeis.org/A338124 (Lars Blomberg, 2020).
Drawing convention and illustrations: https://oeis.org/A338122.
Credit: @John2305

For `n ≥ 3` the illustrations clip the rays beyond every finite intersection and join the
cut points in cyclic order. Clipping preserves one edge for each unbounded ray edge and
adds one polygon side per cut point. At `n = 3` there are 15 ray edges and 9 polygon sides.
The first two published terms, 3 and 9, count only the ray edges. All indices appearing in
the conjectures are at least 3. The reference circle only locates the three starting points.
-/

namespace OMA.S_oeis_a338124

abbrev Point := ℝ × ℝ
abbrev Ray (n : ℕ) := Fin 3 × Fin n

noncomputable def unit (angle : ℝ) : Point := (Real.cos angle, Real.sin angle)

noncomputable def source (i : Fin 3) : Point := unit (2 * Real.pi * (i.val : ℝ) / 3)

noncomputable def direction {n : ℕ} (r : Ray n) : Point :=
  unit (2 * Real.pi * ((r.1.val : ℝ) / 3 + (r.2.val : ℝ) / (n : ℝ)))

noncomputable def rayPoint {n : ℕ} (r : Ray n) (t : ℝ) : Point :=
  source r.1 + t • direction r

/-- The first encounter with another starting point is included. -/
def trace {n : ℕ} (r : Ray n) : Set Point :=
  {p | ∃ t : ℝ, 0 ≤ t ∧ rayPoint r t = p ∧
    ∀ (i : Fin 3) (s : ℝ), i ≠ r.1 → 0 < s → s < t → rayPoint r s ≠ source i}

def vertices (n : ℕ) : Set Point :=
  Set.range source ∪ {p | ∃ r s : Ray n, p ∈ trace r ∧ p ∈ trace s ∧
    (direction r).1 * (direction s).2 ≠ (direction r).2 * (direction s).1}

/-- Removing the vertices separates the drawing into open edges. Coincident traces on the
same edge contribute a single component, including when two rays meet head-on. -/
def rayEdges (n : ℕ) : Set (Set Point) :=
  let interior := (⋃ r : Ray n, trace r) \ vertices n
  connectedComponentIn interior '' interior

noncomputable def edgeCount (n : ℕ) : ℕ :=
  (rayEdges n).ncard + if 3 ≤ n then {e ∈ rayEdges n | ¬ Bornology.IsBounded e}.ncard else 0

structure QuadraticRow where
  modulus : ℕ
  residues : List ℕ
  quadratic : ℤ
  linear : ℤ
  constant : ℤ
  denominator : ℤ

def quadraticRows : List QuadraticRow :=
  [⟨12, [1, 5], 6, 21, -3, 4⟩,
   ⟨12, [2, 10], 3, 3, 12, 2⟩,
   ⟨12, [3], 6, 9, 15, 4⟩,
   ⟨12, [6], 3, -6, 48, 2⟩,
   ⟨12, [7], 6, 21, 39, 4⟩,
   ⟨12, [9], 6, 9, 33, 4⟩,
   ⟨12, [11], 6, 21, -9, 4⟩,
   ⟨24, [4, 20], 3, -6, 48, 2⟩,
   ⟨24, [8, 16], 3, -6, 84, 2⟩,
   ⟨120, [0], 3, -33, -12, 2⟩,
   ⟨120, [12, 36, 84, 108], 3, -33, 240, 2⟩,
   ⟨120, [24, 48, 72, 96], 3, -33, 276, 2⟩,
   ⟨120, [60], 3, -33, -48, 2⟩]

def quadraticTableHolds (n : ℕ) : Prop :=
  ∀ row ∈ quadraticRows, n % row.modulus ∈ row.residues →
    row.denominator * (edgeCount n : ℤ) =
      row.quadratic * (n : ℤ) ^ 2 + row.linear * (n : ℤ) + row.constant

theorem main :
    (∀ n : ℕ, 78 < n →
      edgeCount n + edgeCount (n - 4) + edgeCount (n - 72) + edgeCount (n - 76) =
        4320 + edgeCount (n - 12) + edgeCount (n - 16) + edgeCount (n - 60) + edgeCount (n - 64)) ∧
    (∀ n : ℕ, 3 ≤ n → n ≤ 800 → quadraticTableHolds n) := by
  sorry

end OMA.S_oeis_a338124

