import Mathlib

/-!
# A080866: Number of equal shortest edges in the solutions of the Tammes' problem.

Source: https://oeis.org/A080866
Credit: @SirMacke

Tammes' problem: place `n` points on the unit sphere in 3-space so that the smallest distance
between two of them is as large as possible.  a(n) (offset 2) is the number of equal shortest
edges of the solution, i.e. the number of pairs of points at that smallest distance.
The entry comments:

  A conjectured continuation of the sequence starting with n=15 would be: 30, 32, 34, 34, 34,
  39, 40, 42, 43, 60, 48, 46, 52, 52, 54, 63, 60, 66, 66, 68, 66, 72, 66, 72, 76, 78, 81, 85,
  82, 88, 84, 91, 89, 120, 96, 102.

These are 36 values, for n = 15, ..., 50.

Reading chosen (the source speaks of "the" solution, but a solution need not be unique up to
isometry; e.g. for n = 5 both the triangular bipyramid, with 6 shortest edges, and the square
pyramid, with 8, are optimal, and the entry lists a(5) = 6): the conjecture for (n, k) is that
some solution of Tammes' problem for `n` points has exactly `k` pairs of points at the smallest
distance.
-/

namespace OMA.S_oeis_a080866

/-- Euclidean 3-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- `p` is a solution of Tammes' problem for `n` points with smallest distance `d`: the points
lie on the unit sphere, any two distinct points are at distance at least `d`, some two distinct
points are at distance exactly `d`, and no `n` points on the unit sphere have all pairwise
distances larger than `d`. -/
def IsTammesSolution (n : ℕ) (p : Fin n → E3) (d : ℝ) : Prop :=
  (∀ i, ‖p i‖ = 1) ∧
  (∀ i j, i ≠ j → d ≤ dist (p i) (p j)) ∧
  (∃ i j, i ≠ j ∧ dist (p i) (p j) = d) ∧
  ∀ q : Fin n → E3, (∀ i, ‖q i‖ = 1) → ∃ i j, i ≠ j ∧ dist (q i) (q j) ≤ d

/-- The number of shortest edges: unordered pairs of points at distance exactly `d`. -/
noncomputable def shortestEdges (n : ℕ) (p : Fin n → E3) (d : ℝ) : ℕ :=
  {e : Fin n × Fin n | e.1 < e.2 ∧ dist (p e.1) (p e.2) = d}.ncard

/-- Some solution of Tammes' problem for `n` points has exactly `k` shortest edges. -/
def HasSolutionWith (n k : ℕ) : Prop :=
  ∃ (p : Fin n → E3) (d : ℝ), IsTammesSolution n p d ∧ shortestEdges n p d = k

theorem main :
    ∀ nk ∈ ([(15, 30), (16, 32), (17, 34), (18, 34), (19, 34), (20, 39), (21, 40), (22, 42),
      (23, 43), (24, 60), (25, 48), (26, 46), (27, 52), (28, 52), (29, 54), (30, 63), (31, 60),
      (32, 66), (33, 66), (34, 68), (35, 66), (36, 72), (37, 66), (38, 72), (39, 76), (40, 78),
      (41, 81), (42, 85), (43, 82), (44, 88), (45, 84), (46, 91), (47, 89), (48, 120), (49, 96),
      (50, 102)] : List (ℕ × ℕ)), HasSolutionWith nk.1 nk.2 := by
  sorry

end OMA.S_oeis_a080866
