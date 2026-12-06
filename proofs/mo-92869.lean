import OMAStatements.S_mo_92869

open SimpleGraph
open scoped BigOperators

namespace Mo92869Proof

private lemma iso_degree_eq {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (v : V) : H.degree (e v) = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    have hw' : H.Adj (e v) (e (e.symm w)) := by simpa using hw
    exact e.map_adj_iff.mp hw'
  · intro w₁ _ w₂ _ h
    exact e.symm.injective h
  · intro w hw
    refine ⟨e w, ?_, by simp⟩
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact e.map_adj_iff.mpr hw

end Mo92869Proof

theorem OMA.solution : type_of% @OMA.S_mo_92869.main := by
  intro V _ _ G _ htrans ⟨f⟩
  have hdeg_eq : ∀ v w : V, G.degree v = G.degree w := by
    intro v w
    obtain ⟨e, he⟩ := htrans v w
    rw [← he, Mo92869Proof.iso_degree_eq e v]
  have hdeg : ∀ v : V, 2 * G.degree v + 1 = Fintype.card V := by
    intro v
    have h1 : Gᶜ.degree (f v) = G.degree v := Mo92869Proof.iso_degree_eq f v
    have h2 : Gᶜ.degree (f v) = Fintype.card V - 1 - G.degree (f v) := by
      rw [G.degree_compl]
    have h3 : G.degree (f v) = G.degree v := hdeg_eq (f v) v
    have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
    omega
  refine ⟨?_, hdeg⟩
  by_cases hV : Nonempty V
  · right
    obtain ⟨v₀⟩ := hV
    have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    have hconst : ∑ v : V, G.degree v = Fintype.card V * G.degree v₀ := by
      calc
        ∑ v : V, G.degree v = ∑ _v : V, G.degree v₀ :=
          Finset.sum_congr rfl fun v _ => hdeg_eq v v₀
        _ = Fintype.card V * G.degree v₀ := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hmul : Fintype.card V * G.degree v₀ = 2 * G.edgeFinset.card := hconst.symm.trans hsum
    have hdeg0 : 2 * G.degree v₀ + 1 = Fintype.card V := hdeg v₀
    have hd_even : G.degree v₀ % 2 = 0 := by
      by_contra hodd
      have h1 : G.degree v₀ % 2 = 1 := by omega
      have h2 : Fintype.card V % 2 = 1 := by omega
      have h3 : (Fintype.card V * G.degree v₀) % 2 = 1 := by
        rw [Nat.mul_mod, h2, h1]
      omega
    omega
  · left
    have : IsEmpty V := not_nonempty_iff.mp hV
    exact Fintype.card_eq_zero
