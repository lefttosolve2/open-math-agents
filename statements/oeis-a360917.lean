import Mathlib

/-!
# A360917: Array read by antidiagonals: T(m,n) is the number of vertices in the longest induced path in the grid graph P_m X P_n.

Source: https://oeis.org/A360917
Credit: @moopmopper

Comment in the entry (M. F. Hasler, Jul 13 2026): [...] T(4,n) = A047408(n+1) - [n = 4]
(conjectured), with Iverson bracket [.] = 1 if true, 0 else.

Conventions:
* P_m is the path graph on m vertices (Mathlib `SimpleGraph.pathGraph m`, vertex type `Fin m`)
  and P_m X P_n is the grid graph, their Cartesian (box) product
  `SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n`.
* An induced path on k vertices is an induced copy of P_k: a graph embedding
  `pathGraph k ↪g (P_m □ P_n)`, i.e. an injective vertex map under which two vertices are
  adjacent exactly when their images are (so the image induces a path, with no chords).
* T(m,n) is the largest such k; the claim T(4,n) = v is stated as: v is the greatest element
  of the set of vertex counts of induced paths in P_4 □ P_n (so in particular this set is
  bounded and v is attained).
* A047408 (offset 1) is the list of numbers congruent to 1, 4 or 6 mod 8; we use the formula
  A047408(j) = 3j - 2 - floor(j/3) given in that entry (j >= 1; the subtraction is exact).
* n ranges over n >= 1 (the array has offset 1).
* A later comment in the entry (A. Goupil, Jul 19 2026) says T(4,n) reaches the upper bound of
  Theorem 2/3 in Blondin Massé, Goupil, L'Heureux and Marin, and the entry's formula of
  Jul 20 2026 gives the same values; the claim may therefore be established. It is stated here
  exactly as in Hasler's comment.
* Sanity check: a brute-force search over induced paths with this definition gives
  T(4,n) = 4, 6, 9, 11, 14, 17, 20 for n = 1..7, matching A047408(n+1) - [n = 4]; it also
  reproduces T(2,n) = floor((3n+1)/2) and T(3,n) = 2n + 2 - [n < 6] from the same comment
  for n <= 7.
-/

namespace OMA.S_oeis_a360917

/-- A047408 (offset 1): the `j`-th positive integer congruent to 1, 4 or 6 mod 8, via the
formula `3 * j - 2 - ⌊j / 3⌋` given in that entry. -/
def A047408 (j : ℕ) : ℕ := 3 * j - 2 - j / 3

/-- The numbers `k` such that the grid graph `P_m □ P_n` contains an induced path on `k`
vertices, i.e. an induced copy (graph embedding) of `pathGraph k`. -/
def inducedPathSizes (m n : ℕ) : Set ℕ :=
  {k | Nonempty (SimpleGraph.pathGraph k ↪g
    (SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n))}

theorem main : ∀ n : ℕ, 1 ≤ n →
    IsGreatest (inducedPathSizes 4 n) (A047408 (n + 1) - (if n = 4 then 1 else 0)) := by
  sorry

end OMA.S_oeis_a360917
