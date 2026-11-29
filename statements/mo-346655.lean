import Mathlib.Combinatorics.SimpleGraph.Coloring
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Existence of a 2-planar graph with chromatic number at least 8

A finite simple graph is 2-planar if it can be drawn in the plane so that each edge
is crossed by at most two other edges. Since every 2-planar graph is 10-colorable,
having chromatic number 8, 9, or 10 is equivalent to not being 7-colorable.

Source: https://mathoverflow.net/questions/346655
-/

namespace OMA.S_mo_346655

/-- A finite simple graph G is 2-planar if it admits a plane drawing by simple Jordan arcs
between distinct vertex positions such that no edge passes through another vertex and each
edge intersects the interior of at most two other edges. -/
def IsTwoPlanar {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (pos : V → ℝ × ℝ)
    (γ : ∀ u v : V, G.Adj u v → Set.Icc (0 : ℝ) 1 → ℝ × ℝ),
    Function.Injective pos ∧
    (∀ u v (h : G.Adj u v), Continuous (γ u v h) ∧ Function.Injective (γ u v h)) ∧
    (∀ u v (h : G.Adj u v),
      γ u v h ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = pos u ∧
      γ u v h ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = pos v) ∧
    (∀ u v (h : G.Adj u v) (t : Set.Icc (0 : ℝ) 1),
      γ v u h.symm t = γ u v h ⟨1 - t.1, ⟨sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩⟩) ∧
    (∀ u v (h : G.Adj u v) (t : Set.Icc (0 : ℝ) 1),
      0 < t.1 → t.1 < 1 → ∀ w : V, γ u v h t ≠ pos w) ∧
    (∀ u v (h : G.Adj u v), ∃ e₁ e₂ : Sym2 V,
      ∀ u' v' (h' : G.Adj u' v'), s(u', v') ≠ s(u, v) →
        (∃ (t t' : Set.Icc (0 : ℝ) 1),
          0 < t.1 ∧ t.1 < 1 ∧ 0 < t'.1 ∧ t'.1 < 1 ∧ γ u v h t = γ u' v' h' t') →
        s(u', v') = e₁ ∨ s(u', v') = e₂)

/-- Does there exist a finite 2-planar graph that is not 7-colorable (hence has chromatic
number 8, 9, or 10)? -/
theorem main :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      IsTwoPlanar G ∧ ¬ Nonempty (G.Coloring (Fin 7)) := by
  sorry

end OMA.S_mo_346655
