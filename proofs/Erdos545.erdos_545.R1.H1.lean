import OMAReductions.R_Erdos545_erdos_545_R1

-- Credit: @Oceanswave
/-! Handshaking vertex bound and `Fin v` isomorphism canonicalization (`Erdos545.erdos_545.R1.H1`). -/

open SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos545_erdos_545_R1.H1 := by
  intro m V hfin G hdec hdeg hedge
  let v : ℕ := Fintype.card V
  let e : V ≃ Fin v := Fintype.equivFin V
  let G' : SimpleGraph (Fin v) :=
    { Adj := fun x y => G.Adj (e.symm x) (e.symm y)
      symm := ⟨fun _ _ h => G.adj_symm h⟩
      loopless := ⟨fun x h => G.loopless.irrefl (e.symm x) h⟩ }
  let iso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ G.Adj a b
        simp }
  have hv_le : v ≤ 2 * m := by
    have hsum1 : v ≤ ∑ x : V, G.degree x := by
      calc v = ∑ _x : V, 1 := by simp [v]
        _ ≤ ∑ x : V, G.degree x := Finset.sum_le_sum fun x _ => hdeg x
    have hhs : ∑ x : V, G.degree x = 2 * G.edgeFinset.card :=
      SimpleGraph.sum_degrees_eq_twice_card_edges G
    have hcard : G.edgeFinset.card = G.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    omega
  have hedge' : G'.edgeSet.ncard = m := by
    let f : Sym2 V → Sym2 (Fin v) := Sym2.map e
    have hfinj : Function.Injective f := Sym2.map.injective e.injective
    have himg : f '' G.edgeSet = G'.edgeSet := by
      ext s
      induction s using Sym2.ind with
      | _ x y =>
        simp only [Set.mem_image, SimpleGraph.mem_edgeSet]
        constructor
        · rintro ⟨s0, hs0, hfs⟩
          induction s0 using Sym2.ind with
          | _ a b =>
            have hab : G.Adj a b := hs0
            have hsym : s(e a, e b) = s(x, y) := hfs
            rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · change G.Adj (e.symm (e a)) (e.symm (e b)); simpa using hab
            · change G.Adj (e.symm (e b)) (e.symm (e a)); simpa using G.adj_symm hab
        · intro hxy
          refine ⟨s(e.symm x, e.symm y), hxy, ?_⟩
          change s(e (e.symm x), e (e.symm y)) = s(x, y)
          simp
    rw [← himg, Set.ncard_image_of_injective _ hfinj, hedge]
  have hram : SimpleGraph.diagonalGraphRamsey G = SimpleGraph.diagonalGraphRamsey G' := by
    unfold SimpleGraph.diagonalGraphRamsey SimpleGraph.graphRamsey
    congr 1
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h C
    · rcases h C with h1 | h2
      · exact Or.inl ((SimpleGraph.isContained_congr_left iso).mp h1)
      · exact Or.inr ((SimpleGraph.isContained_congr_left iso).mp h2)
    · rcases h C with h1 | h2
      · exact Or.inl ((SimpleGraph.isContained_congr_left iso).mpr h1)
      · exact Or.inr ((SimpleGraph.isContained_congr_left iso).mpr h2)
  refine ⟨v, G', hv_le, ?_, hedge', hram⟩
  intro x
  have hpos : 0 < G.degree (e.symm x) := hdeg (e.symm x)
  refine lt_of_lt_of_eq hpos ?_
  symm
  rw [SimpleGraph.degree, SimpleGraph.degree]
  refine Finset.card_bij (fun y _ => e.symm y) ?_ ?_ ?_
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy ⊢
    exact hy
  · intro y1 _ y2 _ h
    exact e.symm.injective h
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    refine ⟨e w, ?_, e.symm_apply_apply w⟩
    rw [SimpleGraph.mem_neighborFinset]
    change G.Adj (e.symm x) (e.symm (e w))
    simpa using hw
