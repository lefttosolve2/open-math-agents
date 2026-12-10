import OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R1

-- Reduction opg-decomposing-a-connected-graph-into-paths.R1.H2.R1 of step opg-decomposing-a-connected-graph-into-paths.R1.H2
-- Credit: @para1lel

namespace OMA.R_opg_decomposing_a_connected_graph_into_paths_R1_H2_R1

open OMA.S_opg_decomposing_a_connected_graph_into_paths SimpleGraph

/-- Path families on two injective images can be joined even when they share vertices. -/
def H1 : Prop := ∀ {V A B : Type} {G : SimpleGraph V} {F : SimpleGraph A} {T : SimpleGraph B}
    (f : F →g G) (g : T →g G), Function.Injective f → Function.Injective g →
    Disjoint (Sym2.map f '' F.edgeSet) (Sym2.map g '' T.edgeSet) →
    G.edgeSet ⊆ (Sym2.map f '' F.edgeSet) ∪ (Sym2.map g '' T.edgeSet) →
    ∀ {m n : ℕ}, HasPathDecomposition F m → HasPathDecomposition T n → HasPathDecomposition G (m+n)

/-- Translation by the even residues partitions all cross edges into h simple paths. -/
def H2 : Prop := ∀ (r h : ℕ), r<2*h →
    HasPathDecomposition (completeBipartiteGraph (Fin r) (Fin (2*h))) h

/-- The remaining case has no removable K_(r,2h) whose deletion saves at least 2h vertices
and leaves either an edgeless graph or a smaller connected graph with a 3-core. -/
def H3 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    (¬ ∀ S : Set V, S.Nonempty → ∃ v ∈ S, (S ∩ G.neighborSet v).ncard ≤ 2) →
    (¬ ∃ (A : Type) (inst : Fintype A) (F : SimpleGraph A) (r h : ℕ) (f : F →g G)
        (g : completeBipartiteGraph (Fin r) (Fin (2*h)) →g G),
        r < 2*h ∧ @Fintype.card A inst + 2*h ≤ Fintype.card V ∧
        (F.edgeSet = ∅ ∨ F.Connected ∧
          ¬ ∀ S : Set A, S.Nonempty → ∃ v ∈ S, (S ∩ F.neighborSet v).ncard ≤ 2) ∧
        Function.Injective f ∧ Function.Injective g ∧
        Disjoint (Sym2.map f '' F.edgeSet) (Sym2.map g '' (completeBipartiteGraph (Fin r) (Fin (2*h))).edgeSet) ∧
        G.edgeSet ⊆ (Sym2.map f '' F.edgeSet) ∪ (Sym2.map g '' (completeBipartiteGraph (Fin r) (Fin (2*h))).edgeSet)) →
    ∃ m : ℕ, 2*m ≤ Fintype.card V+1 ∧ HasPathDecomposition G m

theorem main : H1 → H2 → H3 → OMA.R_opg_decomposing_a_connected_graph_into_paths_R1.H2 := by
  classical
  intro glue cyclic rem V hv G hc hd
  generalize hN : Fintype.card V = N
  induction N using Nat.strong_induction_on generalizing V with | h N ih =>
  rw [← hN]
  by_contra bad
  apply bad; apply rem V G hc hd
  rintro ⟨A,ha,F,r,h,f,g,hr,hs,hF,hf,hg,hdis,hu⟩
  have smaller : Fintype.card A < N := by omega
  have prev : ∃ m, 2*m ≤ Fintype.card A+1 ∧ HasPathDecomposition F m := by
    rcases hF with he | ⟨hc',hd'⟩
    · refine ⟨0,by omega,?_⟩
      exact ⟨Fin.elim0,fun i => i.elim0,by simp [he]⟩
    · exact ih _ smaller A F hc' hd' rfl
  obtain ⟨m,hm,hP⟩ := prev
  have hall := glue f g hf hg hdis hu hP (cyclic r h hr)
  exact bad ⟨m+h,by omega,hall⟩

end OMA.R_opg_decomposing_a_connected_graph_into_paths_R1_H2_R1
