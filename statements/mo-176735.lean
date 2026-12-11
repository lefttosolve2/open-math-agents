import Mathlib

/-!
# No Cheeger-type upper bound for the maximal eigenvalue in terms of the max-cut ratio
Source: https://mathoverflow.net/questions/176735

The asker defines `Ψ_G = max_S 2|∂S| / vol(G)`, notes `λ_max ≥ 2 Ψ_G`, and asks for a matching
upper bound on the largest eigenvalue `λ_max` of the normalized Laplacian (a "Cheeger inequality
for λ_max").  We show that no such upper bound in terms of `Ψ_G` can exist, even for connected
graphs: for every `ε > 0` there is a connected finite graph with `Ψ_G ≤ 4/5` but `λ_max ≥ 2 - ε`.
(The right parameter is the bipartiteness ratio over *subsets*, as in later work of Trevisan.)

Conventions (all standard):
* `vol G = ∑ v, deg v`, and `cutSize G S` is the number of edges with exactly one endpoint in `S`
  (counted as ordered pairs `(u, v)`, `u ∈ S`, `v ∉ S`, adjacent).
* `Ψ_G = max_S 2 * cutSize / vol`.
* `λ_max` is the largest eigenvalue of `L = I - D^{-1/2} A D^{-1/2}`; by the Rayleigh principle (with
  `f = D^{-1/2} x`) it is the supremum over `f` with `∑ deg v * f v ^ 2 > 0` of
  `∑_{uv ∈ E} (f u - f v)^2 / ∑_v deg v * f v ^ 2`.
-/

namespace OMA.S_mo_176735

open Finset

/-- Volume of a graph: the sum of degrees. -/
noncomputable def vol {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ := ∑ v, (G.degree v : ℝ)

/-- Number of edges with exactly one endpoint in `S`. -/
def cutSize {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ((univ : Finset (V × V)).filter fun p => p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2).card

/-- `Ψ_G = max_S 2 |∂S| / vol(G)`. -/
noncomputable def Psi {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ := ⨆ S : Finset V, 2 * (cutSize G S : ℝ) / vol G

/-- The largest eigenvalue of the normalized Laplacian, via the Rayleigh quotient. -/
noncomputable def lambdaMax {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  sSup {r : ℝ | ∃ f : V → ℝ, 0 < ∑ v, (G.degree v : ℝ) * f v ^ 2 ∧
    r = ((1 / 2) * ∑ u, ∑ v, (if G.Adj u v then (f u - f v) ^ 2 else 0)) /
      ∑ v, (G.degree v : ℝ) * f v ^ 2}

theorem main : ∀ ε : ℝ, 0 < ε → ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    G.Connected ∧ Psi G ≤ 4 / 5 ∧ 2 - ε ≤ lambdaMax G := by
  sorry

end OMA.S_mo_176735
