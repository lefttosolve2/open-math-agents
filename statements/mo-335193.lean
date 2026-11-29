import Mathlib

/-!
# When is the graph Laplacian the product of the incidence matrix and its transpose?

Source: https://mathoverflow.net/questions/335193
Credit: @jaredwilder

READING CHOICES:
- A graph has finitely many vertices and edges, no loops and no multiple undirected edges.
- Each underlying undirected edge is assigned exactly one orientation, with source and target.
- The oriented incidence matrix has one column per edge, with +1 at the source and -1 at the target.
- The adjacency matrix is the symmetric adjacency of the underlying undirected graph, not a directed in- or out-adjacency.
- The degree counts incident unoriented edges exactly once; the Laplacian is degree minus adjacency.
- Integer-valued unweighted matrices are embedded in real matrices, as in the source.
-/
namespace OMA.S_mo_335193

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

def orientedIncidence (src dst : E → V) : Matrix V E ℝ :=
  fun v e => if v = src e then 1 else if v = dst e then -1 else 0

def degreeMatrix (src dst : E → V) : Matrix V V ℝ :=
  fun v w =>
    if v = w then ∑ e : E, if v = src e ∨ v = dst e then 1 else 0 else 0

def symmetricAdjacency (src dst : E → V) : Matrix V V ℝ :=
  fun v w =>
    ∑ e : E, if (v = src e ∧ w = dst e) ∨ (v = dst e ∧ w = src e) then 1 else 0

/-- For a loopless simple graph with one arbitrarily oriented column per undirected
edge, the incidence matrix times its transpose is degree minus adjacency. -/
theorem main :
    ∀ (src dst : E → V)
    (hloop : ∀ e : E, src e ≠ dst e)
    (hsimple : ∀ e f : E,
      ((src e = src f ∧ dst e = dst f) ∨
       (src e = dst f ∧ dst e = src f)) → e = f),
    orientedIncidence src dst * (orientedIncidence src dst).transpose =
      degreeMatrix src dst - symmetricAdjacency src dst := by
  sorry

end OMA.S_mo_335193
