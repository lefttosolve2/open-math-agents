import OMAStatements.S_mo_92869
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_92869.main := by
  intro V _ _ G _ htrans ⟨φ⟩
  have hdeg : ∀ v w : V, G.degree v = G.degree w := by
    intro v w
    obtain ⟨e, he⟩ := htrans v w
    rw [← he]
    exact (e.degree_eq v).symm
  have h2 : ∀ v : V, 2 * G.degree v + 1 = Fintype.card V := by
    intro v
    have h1 : Gᶜ.degree (φ v) = G.degree v := φ.degree_eq v
    have h3 : Gᶜ.degree (φ v) = Fintype.card V - 1 - G.degree (φ v) := G.degree_compl (φ v)
    have h4 := hdeg v (φ v)
    have h5 := G.degree_lt_card_verts v
    omega
  refine ⟨?_, h2⟩
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · left
    exact Fintype.card_eq_zero
  · right
    have hs := G.sum_degrees_eq_twice_card_edges
    have hsum : ∑ v, G.degree v = Fintype.card V * G.degree v₀ := by
      rw [Finset.sum_congr rfl (fun v _ => hdeg v v₀)]
      simp
    have hn := h2 v₀
    rw [hsum] at hs
    have hev : Even (Fintype.card V * G.degree v₀) := by
      rw [hs]
      exact even_two_mul _
    have hodd : ¬ Even (Fintype.card V) := by
      rw [← hn]
      simp [Nat.even_add_one]
    have hd : Even (G.degree v₀) := by
      rcases Nat.even_mul.mp hev with h | h
      · exact absurd h hodd
      · exact h
    obtain ⟨k, hk⟩ := hd
    omega
