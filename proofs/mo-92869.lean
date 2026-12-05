import OMAStatements.S_mo_92869
open OMA.S_mo_92869
open SimpleGraph
open scoped BigOperators
namespace OMAAux_S_mo_92869

theorem main_aux : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v w, ∃ e : G ≃g G, e v = w) → Nonempty (G ≃g Gᶜ) →
    (Fintype.card V = 0 ∨ Fintype.card V % 4 = 1) ∧
    ∀ v, 2 * G.degree v + 1 = Fintype.card V  := by
  intro V _ _ G _ htr ⟨e⟩
  have hiso : ∀ (H : SimpleGraph V) (H' : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel H'.Adj]
      (f : H ≃g H') (v : V), H'.degree (f v) = H.degree v := by
    intro H H' _ _ f v
    rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
    exact (Fintype.card_congr (f.mapNeighborSet v)).symm
  have hreg : ∀ v w, G.degree v = G.degree w := by
    intro v w
    obtain ⟨f, hf⟩ := htr v w
    have := hiso G G f v
    rw [hf] at this
    exact this.symm
  have hmain : ∀ v, 2 * G.degree v + 1 = Fintype.card V := by
    intro v
    classical
    have h1 := hiso G Gᶜ e v
    rw [degree_compl, hreg (e v) v] at h1
    have h2 := G.degree_lt_card_verts v
    omega
  refine ⟨?_, hmain⟩
  by_cases h0 : Fintype.card V = 0
  · exact Or.inl h0
  · right
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h0)
    have h1 := hmain v
    have h2 := G.sum_degrees_eq_twice_card_edges
    rw [Finset.sum_congr rfl (fun w _ => hreg w v), Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
    have h3 : Even (Fintype.card V * G.degree v) := by rw [h2]; exact even_two_mul _
    rcases Nat.even_mul.mp h3 with h4 | h4
    · rw [← h1] at h4
      exact absurd h4 (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one _))
    · obtain ⟨m, hm⟩ := h4
      omega
end OMAAux_S_mo_92869

theorem OMA.solution : type_of% @OMA.S_mo_92869.main := by exact @OMAAux_S_mo_92869.main_aux
