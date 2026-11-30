import Mathlib

/-!
# Expected spectrum and total eigenvalue expectation for random graph Laplacians

https://mathoverflow.net/questions/360365

For a finite random graph with common edge probability p, including the
Erdős–Rényi model, the expected combinatorial Laplacian has one zero
eigenvalue and n eigenvalues equal to (n + 1)p on n + 1 vertices, counted
with multiplicity. The sum of the expected eigenvalues is n(n + 1)p,
and with at least two vertices the expected largest eigenvalue is at least (n + 1)p.
-/

open Matrix Polynomial
open scoped Classical

namespace OMA.S_mo_360365

noncomputable def lap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Matrix V V ℝ := by
  classical
  exact G.lapMatrix ℝ

noncomputable def lapLargest {n : ℕ} (G : SimpleGraph (Fin (n + 1))) : ℝ :=
  (G.isHermitian_lapMatrix ℝ).eigenvalues₀ 0

theorem main : ∀ {Ω : Type} [Fintype Ω] {n : ℕ}
    (G : Ω → SimpleGraph (Fin (n + 1))) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hmass : ∑ ω, w ω = 1)
    (p : ℝ)
    (hp : ∀ i j, i ≠ j → ∑ ω, w ω * (if (G ω).Adj i j then 1 else 0) = p),
    let mean := ∑ ω, w ω • lap (G ω)
    mean = Matrix.scalar _ (p * (n + 1)) - Matrix.of (fun _ _ ↦ p) ∧
    mean.charpoly = X * (X - C (p * (n + 1))) ^ n ∧
    (∑ ω, w ω * (lap (G ω)).charpoly.roots.sum) = p * (n + 1) * n ∧
    (0 < n → p * (n + 1) ≤ ∑ ω, w ω * lapLargest (G ω)) := by
  sorry

end OMA.S_mo_360365
