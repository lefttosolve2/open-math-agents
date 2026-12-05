import Mathlib

/-!
# Truncated transfer matrices for the walk graph n -> n, n + 1, n / 2

Source: https://mathoverflow.net/questions/498104
Credit: Sudharsan Rajendiran

Let G be the directed graph on the positive integers with edges (n, n), (n, n + 1) for every n,
and (n, n / 2) for even n. Question Q1 of the post asks whether the largest eigenvalue of the
adjacency matrix of the induced subgraph G_k on 1, ..., k converges, as k tends to infinity, to the
exponential growth rate of walks on G starting from 1. The answers give numerical evidence for a
positive answer (both values are about 2.4821462210) but no proof; this file states the positive
answer, including the existence of the growth rate as the limit of r(n)^(1/n).

Conventions: r n is the number of walks with n steps in G starting at vertex 1 (vertex sequences
of length n + 1; every value is at most n + 1). The largest eigenvalue of the k by k real adjacency
matrix is taken as the supremum of its real eigenvalues (real roots of the characteristic
polynomial); for a nonnegative matrix this is the Perron root.
-/

namespace OMA.S_mo_498104

/-- The edge relation of G: a -> a, a -> a + 1, and a -> a / 2 for even a. -/
def Edge (a b : ℕ) : Prop := b = a ∨ b = a + 1 ∨ (Even a ∧ 2 * b = a)

/-- Number of walks with n steps in G starting at 1. -/
noncomputable def r (n : ℕ) : ℕ := by
  classical
  exact Fintype.card {w : Fin (n + 1) → Fin (n + 2) //
    (w 0 : ℕ) = 1 ∧ ∀ i : Fin n, Edge (w i.castSucc) (w i.succ)}

/-- Adjacency matrix of the induced subgraph G_k on the vertices 1, ..., k (index i is vertex i + 1). -/
noncomputable def adj (k : ℕ) : Matrix (Fin k) (Fin k) ℝ := by
  classical
  exact Matrix.of fun i j => if Edge ((i : ℕ) + 1) ((j : ℕ) + 1) then 1 else 0

/-- The largest real eigenvalue of the adjacency matrix of G_k. -/
noncomputable def lam (k : ℕ) : ℝ := sSup {x : ℝ | (adj k).charpoly.IsRoot x}

theorem main :
    ∃ ρ : ℝ, Filter.Tendsto (fun n : ℕ => ((r n : ℝ)) ^ ((1 : ℝ) / n)) Filter.atTop (nhds ρ) ∧
      Filter.Tendsto lam Filter.atTop (nhds ρ) := by
  sorry

end OMA.S_mo_498104
