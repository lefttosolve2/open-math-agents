import FormalConjectures.ErdosProblems.«64»

-- Reduction Erdos64.erdos_64.R9 of Erdős Problem 64
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Canonical `Fin r` Connected Edge-Minimal `3`-Core Reduction of Erdős Problem 64

Eliminates universe polymorphism, disconnected components, and redundant high-degree edges from
Erdős Problem 64 (`G.minDegree ≥ 3 → ∃ k ≥ 2, cycle of length 2^k`):

1. `H1`: **Canonical `Fin r` Connected Edge-Minimal Subgraph Extraction** — every graph `G` on
   `Fin m` with `3 ≤ G.minDegree` contains an injective homomorphic copy `f : H →g G` of a
   connected graph `H` on `Fin r` (`4 ≤ r`) with `3 ≤ H.minDegree`, `3 * r ≤ 2 * H.edgeFinset.card`,
   and the edge-minimality property that every edge of `H` is incident to a degree-3 vertex
   (equivalently, the vertices of degree `≥ 4` form an independent set).
2. `H2`: **Connected Edge-Minimal `Fin r` `2^k`-Cycle Core** — every such canonical graph `H`
   contains a cycle of length `2 ^ k` for some `k ≥ 2`.

`main` transports any finite type `V : Type*` to `Fin (Fintype.card V)` via `Fintype.equivFin`,
extracts `H` via `H1`, finds a `2^k`-cycle in `H` via `H2`, and lifts it back to `G`.
-/

namespace OMA.R_Erdos64_erdos_64_R9

open SimpleGraph
open scoped Classical

/-- Canonical `Fin r` connected edge-minimal subgraph extraction from any `G : SimpleGraph (Fin m)`
with `3 ≤ G.minDegree`. -/
def H1 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)), 3 ≤ G.minDegree →
    ∃ (r : ℕ) (H : SimpleGraph (Fin r)) (f : H →g G),
      Function.Injective f ∧ 4 ≤ r ∧ H.Connected ∧ 3 ≤ H.minDegree ∧
      3 * r ≤ 2 * H.edgeFinset.card ∧
      ∀ u v : Fin r, H.Adj u v → H.degree u = 3 ∨ H.degree v = 3

/-- Connected edge-minimal `Fin r` `2^k`-cycle core: every connected graph on `Fin r` (`4 ≤ r`)
with `3 ≤ H.minDegree`, `3 * r ≤ 2 * H.edgeFinset.card`, and an independent set of degree-`≥ 4`
vertices contains a cycle of length `2 ^ k` (`k ≥ 2`). -/
def H2 : Prop :=
  ∀ (r : ℕ) (H : SimpleGraph (Fin r)),
    4 ≤ r → H.Connected → 3 ≤ H.minDegree → 3 * r ≤ 2 * H.edgeFinset.card →
    (∀ u v : Fin r, H.Adj u v → H.degree u = 3 ∨ H.degree v = 3) →
    ∃ (k : ℕ) (v : Fin r) (c : H.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → type_of% @Erdos64.erdos_64 := by
  intro h1 h2 V G _ _ hmin
  classical
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let G0 : SimpleGraph (Fin (Fintype.card V)) := G.comap e
  let iso : G0 ≃g G := SimpleGraph.Iso.comap e G
  have hmin0 : 3 ≤ G0.minDegree := by
    rw [iso.minDegree_eq]
    exact hmin
  obtain ⟨r, H, f, hf_inj, hr4, hconn, hHmin, hHedge, hHemin⟩ :=
    h1 (Fintype.card V) G0 (by convert hmin0)
  obtain ⟨k, v, c, hk2, hcyc, hlen⟩ := h2 r H hr4 hconn hHmin hHedge hHemin
  let g : H →g G := iso.toHom.comp f
  have hg_inj : Function.Injective g := iso.injective.comp hf_inj
  exact ⟨k, g v, c.map g, hk2, hcyc.map hg_inj, by simpa using hlen⟩

end OMA.R_Erdos64_erdos_64_R9
