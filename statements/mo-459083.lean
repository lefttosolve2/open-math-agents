import Mathlib

/-!
# Regular solids and Z_5

Source: https://mathoverflow.net/questions/459083
Credit: @zarnab222-dev

The question observes that the number of faces of the five regular solids, taken mod 5, is a
bijection onto Z_5, and asserts more generally: if R^n has k regular polytopes and f is the
number of faces, the mapping f mod k is a bijection iff n = 3 mod 6 or n = 5 mod 6.
Stated here for every n >= 3. Faces means facets (the 2-faces when n = 3). The list of facet
counts is taken from the classification of regular convex polytopes, which is an input here:
n = 3 gives 4, 6, 8, 12, 20; n = 4 gives 5, 8, 16, 24, 120, 600; n >= 5 gives the simplex, the
cube and the cross-polytope with n + 1, 2n and 2^n facets. With k the length of the list, the
map to Z_k is a bijection iff the residues mod k are pairwise distinct (List.Nodup).
-/

namespace OMA.S_mo_459083

/-- Facet counts of the regular convex polytopes in dimension `n` (meaningful for `n ≥ 3`). -/
def facets : ℕ → List ℕ
  | 3 => [4, 6, 8, 12, 20]
  | 4 => [5, 8, 16, 24, 120, 600]
  | n => [n + 1, 2 * n, 2 ^ n]

theorem main : ∀ n : ℕ, 3 ≤ n →
    (((facets n).map (fun f => f % (facets n).length)).Nodup ↔ n % 6 = 3 ∨ n % 6 = 5) := by
  sorry

end OMA.S_mo_459083
