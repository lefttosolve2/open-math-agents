import Mathlib

/-!
# OEIS A049486: Maximum length of non-crossing path (trail) on n x n square lattice

OEIS A049486 (offset 1, 2):
  Name: Maximum length of non-crossing path on n X n square lattice.
  Comment: One can reuse a point, but not an edge.
  Data: 1, 4, 10, 21, 34, 53, 74, 101, 130, 165, 202, 245, 290, 341, 394, ...
  Note (Hugo van der Sanden): a(1) = 1 counts the single zero-length path on the 1 x 1 lattice,
  while for n >= 2, a(n) is the maximum number of edges in an edge-disjoint walk (trail) on the
  n x n square lattice grid graph (which has n^2 vertices and 2n(n-1) edges).

Conjecture (Colin Barker, May 02 2013):
  1. a(n) = (9 + (-1)^n - 8*n + 4*n^2) / 2 for n > 2.
  2. a(n) = 2*a(n-1) - 2*a(n-3) + a(n-4) for n > 6.
  3. G.f.: -x*(x^5 - x^4 + 3*x^3 + 2*x^2 + 2*x + 1) / ((x-1)^3*(x+1)).
-/

namespace OMA.S_oeis_a049486

/-- The n x n square lattice grid graph on Fin n x Fin n, where two vertices are adjacent
if they differ by 1 in one coordinate and agree in the other. -/
def gridGraph (n : ℕ) : SimpleGraph (Fin n × Fin n) where
  Adj u v :=
    (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
    (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val))
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h1.symm, Or.inr h2⟩
    · exact Or.inl ⟨h1.symm, Or.inl h2⟩
    · exact Or.inr ⟨h1.symm, Or.inr h2⟩
    · exact Or.inr ⟨h1.symm, Or.inl h2⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ <;> omega⟩

/-- The maximum number of edges in an edge-disjoint walk (trail) on the n x n square lattice
grid graph. -/
noncomputable def maxTrailLength (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ (u v : Fin n × Fin n) (p : (gridGraph n).Walk u v), p.IsTrail ∧ p.length = k}

/-- OEIS A049486: a(0) = 0 (placeholder for generating function indexing), a(1) = 1 (the single
zero-length path on the 1 x 1 lattice per OEIS convention), and for n >= 2, the maximum number of
edges in a trail on the n x n square lattice grid graph. -/
noncomputable def a049486 (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n = 1 then 1 else maxTrailLength n

theorem main :
    (∀ n : ℕ, 2 < n →
      (a049486 n : ℤ) = (9 + (-1 : ℤ) ^ n - 8 * (n : ℤ) + 4 * (n : ℤ) ^ 2) / 2) ∧
    (∀ n : ℕ, 6 < n →
      (a049486 n : ℤ) =
        2 * (a049486 (n - 1) : ℤ) - 2 * (a049486 (n - 3) : ℤ) + (a049486 (n - 4) : ℤ)) ∧
    (PowerSeries.mk (fun n => (a049486 n : ℤ)) *
        (((PowerSeries.X : PowerSeries ℤ) - 1) ^ 3 * (PowerSeries.X + 1)) =
      -(PowerSeries.X : PowerSeries ℤ) *
        (PowerSeries.X ^ 5 - PowerSeries.X ^ 4 + 3 * PowerSeries.X ^ 3 +
          2 * PowerSeries.X ^ 2 + 2 * PowerSeries.X + 1)) := by
  sorry

end OMA.S_oeis_a049486
