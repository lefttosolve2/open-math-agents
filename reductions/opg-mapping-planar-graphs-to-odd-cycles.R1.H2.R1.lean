import OMAReductions.R_opg_mapping_planar_graphs_to_odd_cycles_R1

/-!
Reduction of `opg-mapping-planar-graphs-to-odd-cycles.R1.H2` (`k ≥ 2`) to connected,
non-bipartite planar graphs of minimum degree at least `2`, split into the `C_5` case (`k = 2`)
and the higher odd cycles (`k ≥ 3`).

We prove unconditionally:
1. Induced subgraphs preserve both `IsPlanar` and the girth lower bound `4k ≤ egirth`.
2. Any `2`-colourable graph admits a homomorphism to `cycleGraph (2k + 1)` (`k ≥ 1`).
3. A homomorphism to `cycleGraph (2k + 1)` (`k ≥ 2`) on `G - v` extends to `G` whenever
   `v` has degree at most `1`.
4. Homomorphisms assemble independently over connected components, so by strong induction on
   `|V|` every graph reduces to connected non-bipartite planar graphs of minimum degree `≥ 2`.
-/

namespace OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R1_H2_R1

open OMA.S_opg_mapping_planar_graphs_to_odd_cycles SimpleGraph
open scoped Classical

private lemma isPlanar_induce {V : Type} (G : SimpleGraph V) (S : Set V)
    (hpl : IsPlanar G) : IsPlanar (G.induce S) := by
  obtain ⟨pos, arc, hpos_inj, harc_inj, harc_ends, harc_vert, harc_disj⟩ := hpl
  let liftEdge : (G.induce S).edgeSet → G.edgeSet := fun e =>
    ⟨Sym2.map Subtype.val e.1, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        simpa [SimpleGraph.mem_edgeSet] using he⟩
  have hlift_inj : Function.Injective liftEdge := by
    intro e₁ e₂ hEq
    apply Subtype.ext
    have hval := congrArg Subtype.val hEq
    exact Sym2.map.injective Subtype.val_injective hval
  refine ⟨fun v => pos v.1, fun e => arc (liftEdge e),
    fun u v h => Subtype.ext (hpos_inj h),
    fun e => harc_inj (liftEdge e),
    ?_,
    fun e t ht v => harc_vert (liftEdge e) t ht v.1,
    fun e f hef => harc_disj (liftEdge e) (liftEdge f) (fun h => hef (hlift_inj h))⟩
  intro e
  have h1 := harc_ends (liftEdge e)
  simpa [liftEdge, Sym2.map_map] using h1

private lemma egirth_le_induce {V : Type} (G : SimpleGraph V) (S : Set V) :
    G.egirth ≤ (G.induce S).egirth := by
  have hmap : ∀ (v : S) (w : (G.induce S).Walk v v), w.IsCycle →
      ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = w.length := by
    intro v w hw
    exact ⟨v.1, w.map (Embedding.induce (G := G) S).toHom,
      hw.map (Embedding.induce (G := G) S).injective, Walk.length_map _ _⟩
  rw [SimpleGraph.egirth, SimpleGraph.egirth]
  apply le_iInf
  intro v
  apply le_iInf
  intro w
  apply le_iInf
  intro hw
  obtain ⟨u, p, hp, hlen⟩ := hmap v w hw
  calc
    (⨅ (u : V) (p : G.Walk u u) (_ : p.IsCycle), (p.length : ℕ∞)) ≤ (p.length : ℕ∞) :=
      iInf_le_of_le u (iInf_le_of_le p (iInf_le _ hp))
    _ = (w.length : ℕ∞) := by rw [hlen]

private lemma cycleGraph_adj_succ (k : ℕ) (hk : 1 ≤ k) (a : Fin (2 * k + 1)) :
    (cycleGraph (2 * k + 1)).Adj a (a + 1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  change (cycleGraph ((2 * k' + 1) + 2)).Adj a (a + 1)
  rw [cycleGraph_adj]
  right
  exact add_sub_cancel_left a 1

private lemma colorable_two_hom_cycle {V : Type} {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hc : G.Colorable 2) : Nonempty (G →g cycleGraph (2 * k + 1)) := by
  obtain ⟨f⟩ := hc
  refine ⟨⟨fun v => if (f v).val = 0 then (0 : Fin (2 * k + 1)) else (1 : Fin (2 * k + 1)), ?_⟩⟩
  intro u v huv
  have hne : f u ≠ f v := f.valid huv
  have h01 : ∀ x : Fin 2, x.val = 0 ∨ x.val = 1 := fun x => by omega
  have hadj01 : (cycleGraph (2 * k + 1)).Adj 0 1 := by
    simpa using cycleGraph_adj_succ k hk 0
  rcases h01 (f u) with hu | hu <;> rcases h01 (f v) with hv | hv
  · exact absurd (Fin.ext (hu.trans hv.symm)) hne
  · simp [hu, hv, hadj01]
  · simp [hu, hv, hadj01.symm]
  · exact absurd (Fin.ext (hu.trans hv.symm)) hne

private lemma extend_hom_deg_le_one {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) {v : V} (hdeg : G.degree v ≤ 1)
    (hf : Nonempty ((G.induce {x : V | x ≠ v}) →g cycleGraph (2 * k + 1))) :
    Nonempty (G →g cycleGraph (2 * k + 1)) := by
  obtain ⟨f⟩ := hf
  have hadj_succ : ∀ a : Fin (2 * k + 1), (cycleGraph (2 * k + 1)).Adj a (a + 1) :=
    cycleGraph_adj_succ k (by omega)
  let cv : Fin (2 * k + 1) :=
    if h : ∃ u : V, G.Adj v u then
      f ⟨Classical.choose h, (G.ne_of_adj (Classical.choose_spec h)).symm⟩ + 1
    else 0
  refine ⟨⟨fun x => if hx : x = v then cv else f ⟨x, hx⟩, ?_⟩⟩
  intro x y hxy
  by_cases hx : x = v
  · subst hx
    have hy : y ≠ x := (G.ne_of_adj hxy).symm
    have hex : ∃ u : V, G.Adj x u := ⟨y, hxy⟩
    have hchoose : Classical.choose hex = y := by
      let u := Classical.choose hex
      have hu : G.Adj x u := Classical.choose_spec hex
      by_contra hne
      have hcard : 2 ≤ (G.neighborFinset x).card := by
        have hsub : ({u, y} : Finset V) ⊆ G.neighborFinset x := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hzu | hzy
          · rw [hzu]; exact (G.mem_neighborFinset x u).mpr hu
          · rw [hzy]; exact (G.mem_neighborFinset x y).mpr hxy
        have h2 : ({u, y} : Finset V).card = 2 := Finset.card_pair hne
        exact h2 ▸ Finset.card_le_card hsub
      rw [G.card_neighborFinset_eq_degree] at hcard
      omega
    simp only [dif_neg hy, cv, dif_pos hex, dite_true]
    have hEq : (⟨Classical.choose hex, (G.ne_of_adj (Classical.choose_spec hex)).symm⟩ :
        {z : V // z ≠ x}) = ⟨y, hy⟩ := Subtype.ext hchoose
    rw [hEq]
    exact (hadj_succ (f ⟨y, hy⟩)).symm
  · by_cases hy : y = v
    · subst hy
      have hex : ∃ u : V, G.Adj y u := ⟨x, hxy.symm⟩
      have hchoose : Classical.choose hex = x := by
        let u := Classical.choose hex
        have hu : G.Adj y u := Classical.choose_spec hex
        by_contra hne
        have hcard : 2 ≤ (G.neighborFinset y).card := by
          have hsub : ({u, x} : Finset V) ⊆ G.neighborFinset y := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hzu | hzx
            · rw [hzu]; exact (G.mem_neighborFinset y u).mpr hu
            · rw [hzx]; exact (G.mem_neighborFinset y x).mpr hxy.symm
          have h2 : ({u, x} : Finset V).card = 2 := Finset.card_pair hne
          exact h2 ▸ Finset.card_le_card hsub
        rw [G.card_neighborFinset_eq_degree] at hcard
        omega
      simp only [dif_neg hx, cv, dif_pos hex, dite_true]
      have hEq : (⟨Classical.choose hex, (G.ne_of_adj (Classical.choose_spec hex)).symm⟩ :
          {z : V // z ≠ y}) = ⟨x, hx⟩ := Subtype.ext hchoose
      rw [hEq]
      exact hadj_succ (f ⟨x, hx⟩)
    · simp only [dif_neg hx, dif_neg hy]
      exact f.map_rel hxy

private lemma hom_of_components {V : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (hcomp : ∀ C : G.ConnectedComponent, Nonempty ((G.induce {v : V | G.connectedComponentMk v = C}) →g H)) :
    Nonempty (G →g H) := by
  let fC : ∀ C : G.ConnectedComponent, (G.induce {v : V | G.connectedComponentMk v = C}) →g H :=
    fun C => Classical.choice (hcomp C)
  have hcast : ∀ {C₁ C₂ : G.ConnectedComponent} (h : C₁ = C₂) (x : V)
      (hx : G.connectedComponentMk x = C₁),
      fC C₁ ⟨x, hx⟩ = fC C₂ ⟨x, hx.trans h⟩ := by
    rintro C _ rfl x hx
    rfl
  refine ⟨⟨fun v => fC (G.connectedComponentMk v) ⟨v, rfl⟩, ?_⟩⟩
  intro u v huv
  have hC : G.connectedComponentMk u = G.connectedComponentMk v :=
    ConnectedComponent.sound huv.reachable
  have hrel : (G.induce {x : V | G.connectedComponentMk x = G.connectedComponentMk u}).Adj
      ⟨u, rfl⟩ ⟨v, hC.symm⟩ := huv
  have hmap := (fC (G.connectedComponentMk u)).map_rel hrel
  rw [hcast hC v hC.symm] at hmap
  exact hmap

/-- The `C_5` case (`k = 2`): every connected, non-bipartite planar graph of girth at least `8`
and minimum degree at least `2` admits a homomorphism to `C_5`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsPlanar G → ((8 : ℕ) : ℕ∞) ≤ G.egirth → G.Connected → ¬ G.Colorable 2 →
    (∀ v : V, 2 ≤ G.degree v) →
    Nonempty (G →g cycleGraph 5)

/-- Higher odd cycles (`k ≥ 3`): every connected, non-bipartite planar graph of girth at least
`4k` and minimum degree at least `2` admits a homomorphism to `C_{2k+1}`. -/
def H2 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsPlanar G → ((4 * k : ℕ) : ℕ∞) ≤ G.egirth → G.Connected → ¬ G.Colorable 2 →
    (∀ v : V, 2 ≤ G.degree v) →
    Nonempty (G →g cycleGraph (2 * k + 1))

theorem main : H1 → H2 → OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R1.H2 := by
  intro h1 h2 k hk V _ G hpl hgirth _
  have reduce_all : ∀ n : ℕ, ∀ (V : Type) [Fintype V], Fintype.card V = n → ∀ (G : SimpleGraph V),
      IsPlanar G → ((4 * k : ℕ) : ℕ∞) ≤ G.egirth → Nonempty (G →g cycleGraph (2 * k + 1)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ hcard G hpl hgirth
      by_cases h2col : G.Colorable 2
      · exact colorable_two_hom_cycle (by omega) h2col
      · by_cases hlow : ∃ v : V, G.degree v ≤ 1
        · obtain ⟨v, hv⟩ := hlow
          let S : Set V := {x : V | x ≠ v}
          have hcardS : Fintype.card S < n := by
            rw [← hcard]
            have hsub : (Finset.univ.filter (fun x : V => x ∈ S)) ⊂ Finset.univ := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.subset_univ _, fun hEq => ?_⟩
              have : v ∈ Finset.univ.filter (fun x : V => x ∈ S) := by rw [hEq]; exact Finset.mem_univ v
              exact (Finset.mem_filter.mp this).2 rfl
            have hlt := Finset.card_lt_card hsub
            simpa [Fintype.card_subtype] using hlt
          have hsub := ih (Fintype.card S) hcardS S rfl (G.induce S)
            (isPlanar_induce G S hpl) (hgirth.trans (egirth_le_induce G S))
          exact extend_hom_deg_le_one hk hv hsub
        · push Not at hlow
          have hmin : ∀ v : V, 2 ≤ G.degree v := fun v => hlow v
          by_cases hconn : G.Connected
          · rcases eq_or_lt_of_le hk with rfl | hk3
            · exact h1 V G hpl hgirth hconn h2col hmin
            · exact h2 k hk3 V G hpl hgirth hconn h2col hmin
          · apply hom_of_components G (cycleGraph (2 * k + 1))
            intro C
            let S : Set V := {v : V | G.connectedComponentMk v = C}
            have hcardS : Fintype.card S < n := by
              rw [← hcard]
              have hne_all : ∃ w : V, w ∉ S := by
                by_contra hall
                push Not at hall
                apply hconn
                obtain ⟨v₀, _⟩ := C.exists_rep
                have : Nonempty V := ⟨v₀⟩
                exact ⟨fun a b => ConnectedComponent.exact ((hall a).trans (hall b).symm)⟩
              obtain ⟨w, hw⟩ := hne_all
              have hsub : (Finset.univ.filter (fun v : V => v ∈ S)) ⊂ Finset.univ := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨Finset.subset_univ _, fun hEq => ?_⟩
                have : w ∈ Finset.univ.filter (fun v : V => v ∈ S) := by rw [hEq]; exact Finset.mem_univ w
                exact hw (Finset.mem_filter.mp this).2
              have hlt := Finset.card_lt_card hsub
              simpa [Fintype.card_subtype] using hlt
            exact ih (Fintype.card S) hcardS S rfl (G.induce S)
              (isPlanar_induce G S hpl) (hgirth.trans (egirth_le_induce G S))
  exact reduce_all (Fintype.card V) V rfl G hpl hgirth

end OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R1_H2_R1
