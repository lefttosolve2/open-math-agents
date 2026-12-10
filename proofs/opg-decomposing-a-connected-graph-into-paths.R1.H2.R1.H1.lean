import OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R1_H2_R1
open OMA.S_opg_decomposing_a_connected_graph_into_paths SimpleGraph
namespace GallaiCyclic

private abbrev Route {V : Type*} (G : SimpleGraph V) := Σ a b : V, G.Walk a b
private def liftRoute {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (p : Route G) : Route H := ⟨f p.1,f p.2.1,p.2.2.map f⟩
private theorem lifted_mem {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (p : Route G) (e : Sym2 W) :
    e ∈ (liftRoute f p).2.2.edges ↔ ∃ d ∈ p.2.2.edges, Sym2.map f d = e := by
  simp [liftRoute, Walk.edges_map]

/-- Glue two edge-disjoint path decompositions in a common graph. The vertex images may overlap. -/
theorem glue {V A B : Type*} {G : SimpleGraph V} {F : SimpleGraph A} {H : SimpleGraph B}
    (f : F →g G) (g : H →g G) (hf : Function.Injective f) (hg : Function.Injective g)
    (hdis : Disjoint (Sym2.map f '' F.edgeSet) (Sym2.map g '' H.edgeSet))
    (hu : G.edgeSet ⊆ (Sym2.map f '' F.edgeSet) ∪ (Sym2.map g '' H.edgeSet))
    {m n : ℕ} (hm : HasPathDecomposition F m) (hn : HasPathDecomposition H n) :
    HasPathDecomposition G (m+n) := by
  classical
  obtain ⟨P,hP,hPe⟩ := hm
  obtain ⟨Q,hQ,hQe⟩ := hn
  let Z : Fin m ⊕ Fin n → Route G := Sum.elim (fun i => liftRoute f (P i)) (fun i => liftRoute g (Q i))
  let u : Fin m ⊕ Fin n ≃ Fin (m+n) := finSumFinEquiv
  refine ⟨fun k => Z (u.symm k),?_,?_⟩
  · intro k; change (Z (u.symm k)).2.2.IsPath; cases hh : u.symm k with
    | inl i => exact (hP i).map hf
    | inr j => exact (hQ j).map hg
  · intro e he
    suffices h : ∃! l, e ∈ (Z l).2.2.edges by
      obtain ⟨l,hl,hl'⟩ := h; refine ⟨u l,?_,?_⟩
      · change e ∈ (Z (u.symm (u l))).2.2.edges; rwa [u.symm_apply_apply]
      intro k hk; apply u.symm.injective; simpa using hl' (u.symm k) hk
    rcases hu he with ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩
    · obtain ⟨i,hi,hi'⟩ := hPe d hd
      refine ⟨.inl i,(lifted_mem f _ _).mpr ⟨d,hi,rfl⟩,?_⟩
      rintro (j|j) hj
      · obtain ⟨c,hc,hcd⟩ := (lifted_mem f _ _).mp hj
        have hh := (Sym2.map.injective hf) hcd; subst c; exact congrArg Sum.inl (hi' j hc)
      · obtain ⟨c,hc,hcd⟩ := (lifted_mem g _ _).mp hj
        exact (Set.disjoint_left.mp hdis ⟨d,hd,rfl⟩ ⟨c,(Q j).2.2.edges_subset_edgeSet hc,hcd⟩).elim
    · obtain ⟨i,hi,hi'⟩ := hQe d hd
      refine ⟨.inr i,(lifted_mem g _ _).mpr ⟨d,hi,rfl⟩,?_⟩
      rintro (j|j) hj
      · obtain ⟨c,hc,hcd⟩ := (lifted_mem f _ _).mp hj
        exact (Set.disjoint_left.mp hdis ⟨c,(P j).2.2.edges_subset_edgeSet hc,hcd⟩ ⟨d,hd,rfl⟩).elim
      · obtain ⟨c,hc,hcd⟩ := (lifted_mem g _ _).mp hj
        have hh := (Sym2.map.injective hg) hcd; subst c; exact congrArg Sum.inr (hi' j hc)

end GallaiCyclic
theorem OMA.solution : OMA.R_opg_decomposing_a_connected_graph_into_paths_R1_H2_R1.H1 := @GallaiCyclic.glue
