import FormalConjectures.ErdosProblems.«713»
import Mathlib

/-!
# Isolated-vertex stripping and minimum-degree-1 reduction for Erdős Problem 713 (i)

Reduces Erdős Problem 713 (i) (`∀ bipartite G with ≥ 2 edges, ∃ α ∈ [1, 2), c > 0, ex(n, G) ~ c * n^α`)
to isolated-free bipartite graphs (`∀ v, 1 ≤ J.degree v`, `3 ≤ r`, `2 ≤ |E(J)|`):
- `H1`: Isolated-vertex stripping and exact eventual Turán equality — any bipartite
  `G : SimpleGraph (Fin q)` with `2 ≤ G.edgeFinset.card` restricts to its non-isolated
  vertices to yield a bipartite graph `J : SimpleGraph (Fin r)` with `3 ≤ r ≤ q`,
  `2 ≤ J.edgeFinset.card`, `∀ v, 1 ≤ J.degree v`, and `extremalNumber n G = extremalNumber n J`
  for all `n ≥ q`. (Provable.)
- `H2`: Open isolated-free bipartite Turán-asymptotics core.

Inside `main`, the eventual equality `extremalNumber n G = extremalNumber n J` (for all `n ≥ q`)
directly transfers `Asymptotics.IsEquivalent atTop` from `J` to `G`.
-/

namespace OMA.R_Erdos713_erdos_713_parts_i_R5

open Filter Asymptotics SimpleGraph
open scoped Classical

/-- Isolated-vertex stripping and exact eventual Turán equality `ex(n, G) = ex(n, J)` for `n ≥ q` (provable). -/
def H1 : Prop :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
    ∃ (r : ℕ) (J : SimpleGraph (Fin r)),
      3 ≤ r ∧ r ≤ q ∧ J.IsBipartite ∧ 2 ≤ J.edgeFinset.card ∧
      (∀ v : Fin r, 1 ≤ J.degree v) ∧
      ∀ n : ℕ, q ≤ n → extremalNumber n G = extremalNumber n J

/-- Open isolated-free bipartite Turán-asymptotics core (`3 ≤ r`, `∀ v, 1 ≤ J.degree v`, `2 ≤ |E(J)|`). -/
def H2 : Prop :=
  ∀ (r : ℕ) (J : SimpleGraph (Fin r)),
    3 ≤ r → J.IsBipartite → 2 ≤ J.edgeFinset.card → (∀ v : Fin r, 1 ≤ J.degree v) →
    ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (extremalNumber n J : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ α)

theorem main : H1 → H2 → type_of% @Erdos713.erdos_713.parts.i := by
  intro h1 h2 q G hbip hedges
  obtain ⟨r, J, hr3, _hrq, hJbip, hJedges, hJdeg, heq_ex⟩ := h1 q G hbip hedges
  obtain ⟨α, c, hα, hc, hequiv⟩ := h2 r J hr3 hJbip hJedges hJdeg
  refine ⟨α, c, hα, hc, ?_⟩
  have hfeq : (fun n : ℕ => (extremalNumber n G : ℝ)) =ᶠ[atTop]
      (fun n : ℕ => (extremalNumber n J : ℝ)) := by
    filter_upwards [eventually_ge_atTop q] with n hn
    exact_mod_cast heq_ex n hn
  exact hequiv.congr_left hfeq.symm

end OMA.R_Erdos713_erdos_713_parts_i_R5
