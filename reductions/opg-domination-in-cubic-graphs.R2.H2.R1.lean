import OMAReductions.R_opg_domination_in_cubic_graphs_R2

-- Credit: @para1lel

/-!
A spanning union of vertex-disjoint paths yields a dominating set by choosing
one vertex per consecutive triple of each path and one for its final one or
two vertices. The bound follows when the individual rounded bounds sum to at
most the global rounded bound. A spanning path always meets this condition.
The residual splits according to whether the cubic graph is bipartite.
-/

namespace OMA.R_opg_domination_in_cubic_graphs_R2_H2_R1

open OMA.S_opg_domination_in_cubic_graphs
open scoped BigOperators

/-- A spanning path partition with total rounding cost within the global bound. -/
private def HasPathCover {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (len : I → ℕ) (e : (Σ i, Fin (len i)) ≃ V),
    (∀ (i : I) (a b : Fin (len i)), a.val + 1 = b.val → G.Adj (e ⟨i, a⟩) (e ⟨i, b⟩)) ∧
    (∑ i, (len i + 2) / 3) ≤ (Fintype.card V + 2) / 3

private def center {n : ℕ} (i : Fin ((n + 2) / 3)) : Fin n :=
  ⟨min (3 * i.val + 1) (n - 1), by have := i.isLt; omega⟩

private theorem nearCenter {n : ℕ} (a : Fin n) :
    ∃ j : Fin ((n + 2) / 3),
      a = center j ∨ a.val + 1 = (center j).val ∨ (center j).val + 1 = a.val := by
  have ha := a.isLt
  let j : Fin ((n + 2) / 3) := ⟨a.val / 3, by omega⟩
  refine ⟨j, ?_⟩
  rw [← Fin.val_inj]
  simp only [center, j]
  omega

private theorem dominateCover {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hc : HasPathCover G) :
    ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3 := by
  classical
  obtain ⟨I, _, len, e, adj, bound⟩ := hc
  let f : (Σ i, Fin ((len i + 2) / 3)) → V := fun ⟨i, j⟩ => e ⟨i, center j⟩
  let D := Finset.univ.image f
  have mem_center (i : I) (j : Fin ((len i + 2) / 3)) : e ⟨i, center j⟩ ∈ D :=
    Finset.mem_image.mpr ⟨⟨i, j⟩, Finset.mem_univ _, rfl⟩
  refine ⟨D, ?_, ?_⟩
  · intro v
    obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective v
    obtain ⟨j, hj | hj | hj⟩ := nearCenter a
    · subst a
      exact Or.inl (mem_center i j)
    · exact Or.inr ⟨e ⟨i, center j⟩, mem_center i j, adj i _ _ hj⟩
    · exact Or.inr ⟨e ⟨i, center j⟩, mem_center i j, (adj i _ _ hj).symm⟩
  · calc
      D.card ≤ Fintype.card (Σ i, Fin ((len i + 2) / 3)) := by
        simpa [D] using (Finset.card_image_le (s := Finset.univ) (f := f))
      _ = ∑ i, (len i + 2) / 3 := by simp [Fintype.card_sigma]
      _ ≤ (Fintype.card V + 2) / 3 := bound

/-- The residual bipartite case. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsKConnected G 3 → 5 ≤ Fintype.card V → ¬ HasPathCover G →
    G.IsBipartite → ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3

/-- The residual nonbipartite case. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsKConnected G 3 → 5 ≤ Fintype.card V → ¬ HasPathCover G →
    ¬ G.IsBipartite → ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3

theorem main : H1 → H2 → OMA.R_opg_domination_in_cubic_graphs_R2.H2 := by
  intro h1 h2 V _ _ G _ reg conn size
  by_cases cover : HasPathCover G
  · exact dominateCover G cover
  by_cases bip : G.IsBipartite
  · exact h1 V G reg conn size cover bip
  · exact h2 V G reg conn size cover bip

end OMA.R_opg_domination_in_cubic_graphs_R2_H2_R1
