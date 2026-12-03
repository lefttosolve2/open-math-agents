import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `Erdos128.erdos_128.R1.H2.R3.H2`

Applies the handshaking lemma `SimpleGraph.sum_degrees_eq_twice_card_edges` to the induced subgraph
`G.induce (S : Set V)`, identifying its edge set cardinality with `edgeFinset.card` and matching
each induced vertex degree `(G.induce S).degree ⟨v, hv⟩` bijectively with `(S.filter (G.Adj v)).card`.
-/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R3.H2 := by
  intro V _ _ G _ S
  classical
  rw [← SimpleGraph.coe_edgeFinset (G.induce (S : Set V)), Set.ncard_coe_finset,
    ← SimpleGraph.sum_degrees_eq_twice_card_edges (G.induce (S : Set V))]
  refine Finset.sum_bij (fun v _ => v.1) (fun v _ => v.2)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun x hx => ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩)
    (fun v _ => ?_)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    exact Finset.mem_filter.mpr ⟨w.2, hw⟩
  · intro w₁ _ w₂ _ h
    exact Subtype.ext h
  · intro x hx
    obtain ⟨hxS, hadj⟩ := Finset.mem_filter.mp hx
    refine ⟨⟨x, hxS⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hadj
