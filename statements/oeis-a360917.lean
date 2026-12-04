import Mathlib

/-!
# A360917: T(m,n) is the number of vertices in the longest induced path in the grid graph P_m X P_n.

Source: https://oeis.org/A360917 (OEIS Foundation, CC BY-SA 4.0)
Credit: @semyonfox

A360917 is the array read by antidiagonals with offset 1: T(m,n), m, n ≥ 1, is the number of
vertices in the longest induced path in the grid graph P_m X P_n.

From the FORMULA section (M. F. Hasler, Jul 13 2026):

*T(4,n) = A047408(n+1) - [n = 4] (conjectured), with Iverson bracket [.] = 1 if true, 0 else.*

A047408 (https://oeis.org/A047408, offset 1) lists the numbers that are congruent to {1, 4, 6}
mod 8: 1, 4, 6, 9, 12, 14, 17, ... `main` states the conjectured formula for every n ≥ 1.

Conventions:
* The grid graph P_m X P_n is the box product `pathGraph m □ pathGraph n` of Mathlib's path graphs.
* An induced path with k vertices is a graph embedding `pathGraph k ↪g G`: an injective map that
  preserves adjacency AND non-adjacency, so its image induces a path. `T m n` is the largest such
  k (the set is nonempty, it contains 0 and 1 when m, n ≥ 1, and bounded by m * n).
* A047408(n+1) is the element of index n (counted from 0) of {x | x % 8 ∈ {1, 4, 6}}, which is
  `Nat.nth` of that predicate at n.

Numerical check (Python brute force over induced paths in the 4 X n grid, same definition):
T(4,n) = 4, 6, 9, 11, 14, 17, 20, 22, 25 for n = 1..9, equal to A047408(n+1) - [n = 4], and
T(m,n) for m, n ≤ 3 agrees with the DATA (1; 2, 2; 3, 3, 3; ...).

Status (not part of the statement): notes on the problem page cite Blondin Massé and Goupil,
arXiv:2606.13155, Theorem 2, for the exact values at height 4.
-/

namespace OMA.S_oeis_a360917

open SimpleGraph

/-- T(m,n): the number of vertices of a longest induced path in the grid graph P_m X P_n. -/
noncomputable def T (m n : ℕ) : ℕ :=
  sSup {k : ℕ | Nonempty (pathGraph k ↪g pathGraph m □ pathGraph n)}

/-- A047408(j) for j ≥ 1, the numbers congruent to 1, 4 or 6 mod 8: index `j - 1` from 0. -/
noncomputable def A047408 (j : ℕ) : ℕ :=
  Nat.nth (fun x => x % 8 = 1 ∨ x % 8 = 4 ∨ x % 8 = 6) (j - 1)

/-- Hasler's conjecture in A360917: T(4,n) = A047408(n+1) - [n = 4] for all n ≥ 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n → T 4 n = A047408 (n + 1) - (if n = 4 then 1 else 0) := by
  sorry

end OMA.S_oeis_a360917
