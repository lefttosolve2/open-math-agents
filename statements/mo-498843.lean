import Mathlib

/-!
# Determinant Spectrum of Laplacians for Connected graphs

Source: https://mathoverflow.net/questions/498843
Credit: @bufoproover

For a fixed set of N vertices, what formulas or computations give the
distribution of determinants of the (N − 1) × (N − 1) Laplacian submatrices
across all connected graphs on those vertices? By Kirchhoff's matrix-tree
theorem, the determinant of a principal submatrix counts spanning trees.
The question asks for the frequencies across graphs, not the eigenvalues of
a single graph or just the set of attainable determinant values.

Here N ranges over the positive integers, and the graphs are simple and
undirected on the fixed labels 0 through N − 1. Each labeled graph is
counted once, with no quotient by isomorphism. The integer Laplacian is
the degree matrix minus the adjacency matrix. Delete the row and column
with label N − 1, taking the empty determinant to be 1 when N = 1.

The answer is stated as an exact exhaustive formula for the frequency of
every integer k: enumerate all subsets of the edges of the complete graph,
tally the reduced Laplacian determinants, and set the zero bin to zero.
-/

namespace OMA.S_mo_498843

noncomputable def laplacianCofactor {N : ℕ} (G : SimpleGraph (Fin N)) : ℤ := by
  classical
  let keep : Fin (N - 1) → Fin N := Fin.castLE (Nat.sub_le N 1)
  exact ((SimpleGraph.lapMatrix ℤ G).submatrix keep keep).det

noncomputable def connectedHistogram (N : ℕ) (k : ℤ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun G : SimpleGraph (Fin N) =>
    G.Connected ∧ laplacianCofactor G = k)).card

noncomputable def edgeSubsetHistogram (N : ℕ) (k : ℤ) : ℕ := by
  classical
  let edges := (⊤ : SimpleGraph (Fin N)).edgeFinset
  exact (edges.powerset.filter (fun s =>
    laplacianCofactor (SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin N)))) = k)).card

theorem main :
    ∀ (N : ℕ), 0 < N → ∀ (k : ℤ),
      connectedHistogram N k = if k = 0 then 0 else edgeSubsetHistogram N k := by
  sorry

end OMA.S_mo_498843
