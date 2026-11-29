import Mathlib

/-!
# What's the full assumption for Laplacian matrix L = B B.transpose = Δ - A?

Source: https://mathoverflow.net/questions/335193
Credit: @jaredwilder

READING CHOICES:
- G is the underlying undirected, loop-free, simple graph. For a directed input this is its symmetrization.
- The column index Sym2 V counts every undirected edge once, rather than both arc directions.
- B is a signed incidence matrix: each incident vertex has coefficient +1 or -1,
  opposite coefficients at the two endpoints, and zero at nonincident vertices.
  The algebraic pointwise equations in the hypotheses encode these precise properties.
- Matrix transpose is ordinary transpose over the real numbers.
- Degree includes each incident edge once. A is the symmetric adjacency matrix of G.
- The theorem specifies the standard sufficient assumptions requested by the source,
  and is independent of the choice of orientation.
-/

namespace OMA.S_mo_335193

theorem main :
    ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (B : Matrix V (Sym2 V) ℝ),
      (∀ v e, B v e * B v e = G.incMatrix ℝ v e) →
      (∀ v w e, v ≠ w →
       B v e * B w e = -(G.incMatrix ℝ v e * G.incMatrix ℝ w e)) →
      B * B.transpose = G.lapMatrix ℝ := by
  sorry

end OMA.S_mo_335193
