import Mathlib

/-! # Unique structures in a class of connected directed hypergraphs
https://mathoverflow.net/questions/77949

Use the random walk of the underlying hypergraph: move uniformly to a different
vertex sharing a hyperedge. Its stationary probability is uniquely determined.
-/
namespace OMA.S_mo_77949

 def Adj {V : Type*} (F : V → Finset V) (u v : V) : Prop :=
  u ≠ v ∧ ∃ w, (u = w ∨ u ∈ F w) ∧ (v = w ∨ v ∈ F w)

noncomputable def nbr {V : Type*} [Fintype V] (F : V → Finset V) (u : V) : Finset V := by
  classical exact Finset.univ.filter (Adj F u)

 def Stationary {V : Type*} [Fintype V] (F : V → Finset V) (p : V → ℝ) : Prop :=
  (∀ u, 0 ≤ p u) ∧ (∑ u, p u) = 1 ∧
  ∀ u, p u = ∑ v ∈ nbr F u, p v / ((nbr F v).card : ℝ)

theorem main : ∀ (V : Type*) [Fintype V] [Nonempty V] (k : ℕ), 1 ≤ k →
    ∀ F : V → Finset V, (∀ v, v ∉ F v ∧ (F v).card = k) →
    (∀ a b, Relation.ReflTransGen (Adj F) a b) →
    ∃! p : V → ℝ, Stationary F p := by sorry

end OMA.S_mo_77949