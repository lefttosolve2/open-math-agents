import OMAReductions.R_gillibert_fair_traversal_R1

/-!
# Fair traversal in the edge-transitive case

Problem source: Luc Gillibert, *Fair traversal conjecture*.
https://github.com/Gillibert/ConjecturesGillibert/blob/main/fair_traversal_conjecture.tex

Credit: @grp06
-/

open SimpleGraph

theorem OMA.solution : OMA.R_gillibert_fair_traversal_R1.H1 := by
  intro V _ _ G z16 z10 z11
  classical
  obtain ⟨a, b, p, hp⟩ := z11
  let A := G ≃g G
  letI : Finite A :=
    Finite.of_injective (fun α : A => (α : V → V))
      (fun _ _ h => RelIso.ext (congrFun h))
  letI : Fintype A := Fintype.ofFinite A
  let z2 : A := RelIso.refl G.Adj
  let z8 (α : A) : G.Walk (α a) (α b) := p.map α.toHom
  let Uses (e : Sym2 V) (α : A) : Prop := e ∈ (z8 α).edges
  let z1 (e : Sym2 V) : ℕ := Fintype.card {α : A // Uses e α}
  have z7 (e : Sym2 V) (he : e ∈ G.edgeSet)
      (e' : Sym2 V) (he' : e' ∈ G.edgeSet) : z1 e = z1 e' := by
    obtain ⟨φ, hφ⟩ := z10 e he e' he'
    let z4 : A ≃ A :=
      { toFun := fun α => α.trans φ
        invFun := fun α => α.trans φ.symm
        left_inv := fun α => RelIso.ext fun v => by
          change φ.symm (φ (α v)) = α v
          exact φ.symm_apply_apply (α v)
        right_inv := fun α => RelIso.ext fun v => by
          change φ (φ.symm (α v)) = α v
          exact φ.apply_symm_apply (α v) }
    have z3 (α : A) (d : Sym2 V) :
        Sym2.map (z4 α) d = Sym2.map φ (Sym2.map α d) :=
      (Sym2.map_map (f := (α : V → V)) (g := (φ : V → V)) d).symm
    have z15 : Function.Injective (Sym2.map φ) :=
      Sym2.map.injective φ.toEquiv.injective
    have z6 (α : A) : Uses e α ↔ Uses e' (z4 α) := by
      change e ∈ (p.map α.toHom).edges ↔ e' ∈ (p.map (z4 α).toHom).edges
      simp only [Walk.edges_map]
      change e ∈ p.edges.map (Sym2.map α) ↔ e' ∈ p.edges.map (Sym2.map (z4 α))
      constructor
      · intro h
        obtain ⟨d, hd, hde⟩ := List.mem_map.mp h
        exact List.mem_map.mpr ⟨d, hd, by rw [z3, hde, hφ]⟩
      · intro h
        obtain ⟨d, hd, hde⟩ := List.mem_map.mp h
        rw [z3, ← hφ] at hde
        exact List.mem_map.mpr ⟨d, hd, z15 hde⟩
    exact Fintype.card_congr (z4.subtypeEquiv z6)
  have z14 : 0 < p.edges.length := by
    rw [p.length_edges, hp.length_eq]
    omega
  let e₀ := p.edges[0]'z14
  have z12 : e₀ ∈ p.edges := List.getElem_mem z14
  have z13 : e₀ ∈ G.edgeSet := p.edges_subset_edgeSet z12
  have z5 : Uses e₀ z2 := by
    change e₀ ∈ (p.map z2.toHom).edges
    rw [Walk.edges_map]
    change e₀ ∈ p.edges.map (Sym2.map id)
    simpa only [Sym2.map_id, List.map_id] using z12
  have hr : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨z2⟩
  have hk : 0 < z1 e₀ := Fintype.card_pos_iff.mpr ⟨⟨z2, z5⟩⟩
  let z0 := (Fintype.equivFin A).symm
  refine ⟨Fintype.card A, z1 e₀, hr, hk, fun i => z0 i a, fun i => z0 i b,
    fun i => z8 (z0 i), ?_, ?_⟩
  · intro i
    exact Walk.IsHamiltonian.map (z0 i).toHom (z0 i).toEquiv.bijective hp
  · intro e he
    have z9 :
        Fintype.card {i : Fin (Fintype.card A) // Uses e (z0 i)} = z1 e :=
      Fintype.card_congr (z0.subtypeEquiv fun _ => Iff.rfl)
    calc
      _ = Fintype.card {i : Fin (Fintype.card A) // Uses e (z0 i)} := by
        symm
        apply Fintype.card_of_subtype
        intro i
        rw [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩
      _ = z1 e := z9
      _ = z1 e₀ := z7 e he e₀ z13
