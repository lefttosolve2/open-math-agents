import OMAReductions.R_opg_high_girth_low_degree_4_chromatic_graphs_R2

/-!
# Edge-critical obstructions for high-girth equality gadgets

Choose a minimal non-three-colorable spanning subgraph of a subquartic graph.
Its degree bound and girth lower bound survive edge deletion. Removing any
edge gives a three-colorable graph in which every three-coloring gives the
deleted endpoints equal colors, since otherwise that coloring would extend
over the edge. Conversely, adding the terminal edge recovers an obstruction.

The remaining tasks are to construct a girth-six seed and to raise the girth
of a subquartic edge-critical obstruction whose girth is exactly the current
bound. A graph with strictly larger girth already meets the next bound.
-/

-- Reduction opg-high-girth-low-degree-4-chromatic-graphs.R2.H1.R1 of step opg-high-girth-low-degree-4-chromatic-graphs.R2.H1
-- Credit: @para1lel

namespace OMA.R_opg_high_girth_low_degree_4_chromatic_graphs_R2_H1_R1

open SimpleGraph

/-- Take a minimal non-three-colorable spanning subgraph. -/
theorem critical_subgraph {V : Type} [Finite V] (G : SimpleGraph V)
    (hG : ¬ G.Colorable 3) :
    ∃ F ≤ G, ¬ F.Colorable 3 ∧ ∀ J < F, J.Colorable 3 := by
  classical
  let _ : WellFoundedLT (SimpleGraph V) := ⟨Finite.wellFounded_of_trans_of_irrefl _⟩
  obtain ⟨F, hFG, hF⟩ := exists_minimal_le_of_wellFoundedLT
    (fun J : SimpleGraph V => ¬ J.Colorable 3) G hG
  refine ⟨F, hFG, hF.1, fun J hJF => ?_⟩
  by_contra hJ
  exact hJF.ne (hF.eq_of_le hJ hJF.le)

/-- Every edge of a minimal obstruction gives an equality gadget. -/
theorem delete_critical_edge {V : Type} {F : SimpleGraph V} {x y : V}
    (hxy : F.Adj x y) (hF : ¬ F.Colorable 3) (hcritical : ∀ J < F, J.Colorable 3) :
    ∃ G : SimpleGraph V, G ⊔ edge x y = F ∧ G.Colorable 3 ∧
      ∀ c : G.Coloring (Fin 3), c x = c y := by
  let G := F \ edge x y
  have he : edge x y ≤ F := by
    rw [edge_le_iff]
    exact Or.inr hxy
  have hrestore : G ⊔ edge x y = F := sdiff_sup_cancel he
  have hstrict : G < F := by
    refine lt_of_le_not_ge sdiff_le (fun h => ?_)
    have hdel : (F \ edge x y).Adj x y := h hxy
    exact ((sdiff_adj F (edge x y) x y).mp hdel).2
      ((edge_adj x y x y).mpr ⟨Or.inl ⟨rfl, rfl⟩, hxy.ne⟩)
  refine ⟨G, hrestore, hcritical _ hstrict, fun c => ?_⟩
  by_contra hne
  apply hF
  refine ⟨Coloring.mk c (fun {u v} huv => ?_)⟩
  rw [← hrestore] at huv
  rcases (sup_adj G (edge x y) u v).mp huv with hOld | hEdge
  · exact c.valid hOld
  · rcases ((edge_adj x y u v).mp hEdge).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact Ne.symm hne

theorem gadget_iff_obstruction (g : ℕ) :
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x y : V),
      x ≠ y ∧ G.Colorable 3 ∧ (∀ c : G.Coloring (Fin 3), c x = c y) ∧
      (∀ v, Nat.card ((G ⊔ edge x y).neighborSet v) ≤ 4) ∧
      (g : ℕ∞) ≤ (G ⊔ edge x y).egirth) ↔
    (∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
      (∀ v, Nat.card (F.neighborSet v) ≤ 4) ∧ (g : ℕ∞) ≤ F.egirth ∧ ¬ F.Colorable 3) := by
  constructor
  · rintro ⟨V, hV, G, x, y, hxy, hColor, hEqual, hDegree, hGirth⟩
    exact ⟨V, hV, G ⊔ edge x y, hDegree, hGirth,
      (OMA.R_opg_high_girth_low_degree_4_chromatic_graphs_R2.terminal_chromatic
        G x y hxy hColor hEqual).2⟩
  · rintro ⟨V, hV, F, hDegree, hGirth, hColor⟩
    letI := hV
    obtain ⟨K, hKF, hK, hCritical⟩ := critical_subgraph F hColor
    have hEdge : ∃ x y : V, K.Adj x y := by
      by_contra! hEmpty
      exact hK ⟨Coloring.mk (fun _ => 0) (fun {_ _} hadj => (hEmpty _ _ hadj).elim)⟩
    obtain ⟨x, y, hxy⟩ := hEdge
    obtain ⟨G, hRestore, hColorG, hEqual⟩ := delete_critical_edge hxy hK hCritical
    refine ⟨V, hV, G, x, y, hxy.ne, hColorG, hEqual, ?_, ?_⟩
    · rw [hRestore]
      exact fun v => (Set.ncard_le_ncard (neighborSet_mono hKF v)).trans (hDegree v)
    · rw [hRestore]
      exact hGirth.trans (egirth_anti hKF)

/-- Initial subquartic obstruction of girth at least six. -/
def H1 : Prop :=
  ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
    (∀ v, Nat.card (F.neighborSet v) ≤ 4) ∧ (6 : ℕ∞) ≤ F.egirth ∧ ¬ F.Colorable 3

/-- Raise girth by one when the current obstruction is edge-critical and has exact girth. -/
def H2 : Prop :=
  ∀ (g : ℕ), 6 ≤ g → ∀ (V : Type) [Fintype V] (F : SimpleGraph V),
    (∀ v, Nat.card (F.neighborSet v) ≤ 4) → F.egirth = (g : ℕ∞) →
    ¬ F.Colorable 3 → (∀ J < F, J.Colorable 3) →
    ∃ (W : Type) (_ : Fintype W) (K : SimpleGraph W),
      (∀ w, Nat.card (K.neighborSet w) ≤ 4) ∧ ((g + 1 : ℕ) : ℕ∞) ≤ K.egirth ∧
      ¬ K.Colorable 3

theorem main : H1 → H2 → OMA.R_opg_high_girth_low_degree_4_chromatic_graphs_R2.H1 := by
  intro hSeed hRaise g hg
  apply (gadget_iff_obstruction g).mpr
  induction g, hg using Nat.le_induction with
  | base => exact hSeed
  | succ g hg ih =>
    obtain ⟨V, hV, F, hDegree, hGirth, hColor⟩ := ih
    let _ := hV
    obtain ⟨K, hKF, hK, hCritical⟩ := critical_subgraph F hColor
    have hDegreeK (v : V) : Nat.card (K.neighborSet v) ≤ 4 :=
      (Set.ncard_le_ncard (neighborSet_mono hKF v)).trans (hDegree v)
    have hGirthK : (g : ℕ∞) ≤ K.egirth := hGirth.trans (egirth_anti hKF)
    rcases lt_or_eq_of_le hGirthK with hLarge | hExact
    · exact ⟨V, hV, K, hDegreeK, by simpa using ENat.natCast_add_one_le_iff.mpr hLarge, hK⟩
    · exact hRaise g hg V K hDegreeK hExact.symm hK hCritical

end OMA.R_opg_high_girth_low_degree_4_chromatic_graphs_R2_H1_R1
