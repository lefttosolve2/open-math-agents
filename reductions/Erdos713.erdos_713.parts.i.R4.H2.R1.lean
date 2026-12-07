import OMAReductions.R_Erdos713_erdos_713_parts_i_R4
import Mathlib

/-!
# Canonical `Fin r` Isomorphism Transfer & Minimum-Order/Edge-Count Bound (`Erdos713.parts.i.R4.H2.R1`)

We deepen `OMA.R_Erdos713_erdos_713_parts_i_R4.H2` (the connected, cyclic, minimum-degree-`≥ 2`
bipartite core of Erdős Problem 713 Part I) by transferring arbitrary `[Fintype V]` graphs to
canonical `SimpleGraph (Fin r)` graphs with `4 ≤ r` and `4 ≤ edgeFinset.card`:

1. **Canonical `Fin r` Transfer & Bipartite Minimum-Degree Lower Bound (`H1`)**:
   - **(Extremal-Number Isomorphism Invariance)**: for every `[Fintype V]`, `J : SimpleGraph V`,
     and bijection `e : V ≃ Fin (Fintype.card V)`, the transported graph `J' = J.map e.toEmbedding`
     preserves bipartiteness, connectedness, non-acyclicity, minimum degree `≥ 2`, and satisfies
     `∀ n, SimpleGraph.extremalNumber n J = SimpleGraph.extremalNumber n J'`;
   - **(Bipartite `minDegree ≥ 2` Order & Edge Bound)**: every nonempty bipartite graph `J` on
     `Fintype V` with `∀ v, 2 ≤ J.degree v` satisfies `4 ≤ Fintype.card V` and `4 ≤ J.edgeFinset.card`.
2. **Canonical `Fin r` (`4 ≤ r`) Core (`H2`)**: restricts the asymptotic limit problem strictly
   to canonical graphs `J : SimpleGraph (Fin r)` with `4 ≤ r` and `4 ≤ J.edgeFinset.card`.
-/

namespace OMA.R_Erdos713_erdos_713_parts_i_R4_H2_R1

open Filter SimpleGraph
open scoped Topology Classical

/-- Canonical `Fin r` isomorphism transfer preserving extremal numbers and graph properties,
together with the `4 ≤ r`, `4 ≤ |E|` bound for nonempty bipartite graphs of minimum degree `≥ 2`. -/
def H1 : Prop :=
  (∀ {V : Type} [Fintype V] (J : SimpleGraph V),
    J.IsBipartite → J.Connected → ¬ J.IsAcyclic → (∀ v, 2 ≤ J.degree v) →
    ∃ (r : ℕ) (J' : SimpleGraph (Fin r)),
      4 ≤ r ∧ 4 ≤ J'.edgeFinset.card ∧ J'.IsBipartite ∧ J'.Connected ∧
      ¬ J'.IsAcyclic ∧ (∀ v, 2 ≤ J'.degree v) ∧
      ∀ n : ℕ, extremalNumber n J = extremalNumber n J')

/-- Canonical `Fin r` (`4 ≤ r`, `4 ≤ |E|`) core for connected cyclic bipartite graphs of
minimum degree `≥ 2`. -/
def H2 : Prop :=
  ∀ (r : ℕ) (J : SimpleGraph (Fin r)), 4 ≤ r → 4 ≤ J.edgeFinset.card →
    J.IsBipartite → J.Connected → ¬ J.IsAcyclic → (∀ v, 2 ≤ J.degree v) →
    ∃ a c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => (extremalNumber n J : ℝ) / (n : ℝ) ^ a) atTop (𝓝 c)

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_i_R4.H2 := by
  intro h1 h2 V _ J hbip hconn hcyc hdeg
  obtain ⟨r, J', hr, hedge, hbip', hconn', hcyc', hdeg', heq⟩ := h1 J hbip hconn hcyc hdeg
  obtain ⟨a, c, hc, hlim⟩ := h2 r J' hr hedge hbip' hconn' hcyc' hdeg'
  refine ⟨a, c, hc, ?_⟩
  simpa only [heq] using hlim

end OMA.R_Erdos713_erdos_713_parts_i_R4_H2_R1
