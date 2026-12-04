import OMAStatements.S_mo_92869

namespace OMA.P_mo_92869

open OMA.S_mo_92869 SimpleGraph
open scoped BigOperators

theorem solution : type_of% @OMA.S_mo_92869.main := by
  intro V _ _ G _ htrans ⟨e⟩
  have hdeg_eq : ∀ v w : V, G.degree v = G.degree w := by
    intro v w
    obtain ⟨f, rfl⟩ := htrans v w
    exact (f.degree_eq v).symm
  have hdeg_comp : ∀ v : V, G.degree v + Gᶜ.degree v + 1 = Fintype.card V := by
    intro v
    have h1 := G.degree_compl v
    have hle : G.degree v ≤ Fintype.card V - 1 := G.degree_lt_card_verts v |> Nat.le_sub_one_of_lt
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  have h2d : ∀ v : V, 2 * G.degree v + 1 = Fintype.card V := by
    intro v
    have hev : G.degree v = Gᶜ.degree (e v) := (e.degree_eq v).symm
    have hcompl : Gᶜ.degree (e v) = Gᶜ.degree v := by
      have h1 := hdeg_comp (e v)
      have h2 := hdeg_comp v
      have h3 := hdeg_eq (e v) v
      omega
    have hsum := hdeg_comp v
    omega
  refine ⟨?_, h2d⟩
  by_cases hV : Fintype.card V = 0
  · exact Or.inl hV
  · right
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hV)
    have hsum_deg : ∑ w : V, G.degree w = Fintype.card V * G.degree v := by
      rw [Finset.sum_congr rfl fun w _ => hdeg_eq w v, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have heven : Even (Fintype.card V * G.degree v) := by
      rw [← hsum_deg]
      exact ⟨G.edgeFinset.card, by rw [← two_mul]; exact G.sum_degrees_eq_twice_card_edges⟩
    have hcard_eq : Fintype.card V = 2 * G.degree v + 1 := (h2d v).symm
    have hodd_V : Odd (Fintype.card V) := ⟨G.degree v, hcard_eq⟩
    have heven_d : Even (G.degree v) := by
      rcases Nat.even_mul.mp heven with h1 | h2
      · exact absurd h1 (Nat.not_even_iff_odd.mpr hodd_V)
      · exact h2
    rcases heven_d with ⟨k, hk⟩
    omega

end OMA.P_mo_92869

theorem OMA.solution : type_of% @OMA.S_mo_92869.main :=
  OMA.P_mo_92869.solution
