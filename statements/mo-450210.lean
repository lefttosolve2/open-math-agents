import Mathlib

/-!
# Can the stabiliser of a 'parabolic end' of a group stabilise an invariant line?

Source: https://mathoverflow.net/questions/450210
Credit: @myonlinecode1988

The question (jpmacmanus): let $G$ act freely and cocompactly on an infinite-ended graph
$\Gamma$, and let $\omega \in \mathrm{Ends}(\Gamma)$ be a parabolic point: every non-torsion
element of $G$ fixing $\omega$ fixes no other end, and $\mathrm{Stab}(\omega)$ contains some
non-torsion element. Is it possible that there is a simple bi-infinite line $L \subset \Gamma$
with $\mathrm{Stab}(L) = \mathrm{Stab}(\omega)$?

This is an open yes/no question; the source does not claim an answer (it sketches why the answer
is no when $G$ is accessible). `main` states the affirmative answer (such a configuration
exists); a proof or a disproof of `main` settles the question.

Formalization choices.
* $G$ acts on the vertex type `V` by automorphisms of the simple graph `Γ`.
* Free: no nontrivial element fixes a vertex or inverts an edge (free action on the
  topological graph).
* Cocompact: finitely many orbits of vertices and finitely many orbits of edges.
* `Γ` is connected, and its space of ends (Mathlib's `SimpleGraph.end`) is infinite.
* `g` fixes an end `ω` (`FixesEnd`) iff `g • ω = ω`, where
  `(g • ω)(K) = g • ω(g⁻¹ K)` for every finite vertex set `K`.
* A simple bi-infinite line is an injective `f : ℤ → V` with `f n` adjacent to `f (n + 1)`;
  its setwise stabiliser consists of the `g` mapping its edge set onto itself.
-/

namespace OMA.S_mo_450210

open CategoryTheory

/-- `g` fixes the end `ω`: for every finite `K`, `g` maps the component of `Γ - g⁻¹ K`
chosen by `ω` onto the component of `Γ - K` chosen by `ω`; that is, `g • ω = ω`. -/
def FixesEnd {G V : Type} [Group G] [MulAction G V] (Γ : SimpleGraph V)
    (g : G) (ω : (K : (Finset V)ᵒᵖ) → Γ.ComponentCompl K.unop) : Prop :=
  ∀ K : Finset V,
    (fun v => g • v) '' (ω (Opposite.op (K.map (MulAction.toPerm g⁻¹).toEmbedding))).supp =
      (ω (Opposite.op K)).supp

/-- The edge set of the bi-infinite path `f : ℤ → V`. -/
def lineEdges {V : Type} (f : ℤ → V) : Set (Sym2 V) :=
  Set.range fun n : ℤ => s(f n, f (n + 1))

/-- The setwise stabiliser of the line `f`: elements mapping its edge set onto itself. -/
def lineStab {G V : Type} [Group G] [MulAction G V] (f : ℤ → V) : Set G :=
  {g | Sym2.map (fun v => g • v) '' lineEdges f = lineEdges f}

/-- The stabiliser of the end `ω`. -/
def endStab {G V : Type} [Group G] [MulAction G V] (Γ : SimpleGraph V)
    (ω : (K : (Finset V)ᵒᵖ) → Γ.ComponentCompl K.unop) : Set G :=
  {g | FixesEnd Γ g ω}

theorem main : ∃ (G : Type) (_ : Group G) (V : Type) (_ : MulAction G V) (Γ : SimpleGraph V),
    (∀ (g : G) (u v : V), Γ.Adj (g • u) (g • v) ↔ Γ.Adj u v) ∧
    (∀ (g : G) (v : V), g • v = v → g = 1) ∧
    (∀ (g : G) (u v : V), Γ.Adj u v → g • u = v → g • v = u → g = 1) ∧
    (∃ F : Finset V, ∀ v : V, ∃ g : G, ∃ w ∈ F, v = g • w) ∧
    (∃ E : Finset (Sym2 V), ↑E ⊆ Γ.edgeSet ∧
      ∀ e ∈ Γ.edgeSet, ∃ g : G, ∃ e₀ ∈ E, e = Sym2.map (fun v => g • v) e₀) ∧
    Γ.Connected ∧
    Γ.end.Infinite ∧
    ∃ ω ∈ Γ.end,
      (∀ g : G, ¬ IsOfFinOrder g → FixesEnd Γ g ω →
        ∀ η ∈ Γ.end, FixesEnd Γ g η → η = ω) ∧
      (∃ g : G, ¬ IsOfFinOrder g ∧ FixesEnd Γ g ω) ∧
      ∃ f : ℤ → V, Function.Injective f ∧ (∀ n : ℤ, Γ.Adj (f n) (f (n + 1))) ∧
        lineStab (G := G) f = endStab Γ ω := by
  sorry

end OMA.S_mo_450210
