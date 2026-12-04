import OMAStatements.S_mo_379520
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_379520.main := by
  intro V _ _ G _
  constructor
  · rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1, h2, h3, h4⟩
    refine ⟨a, c, hac, ?_⟩
    have hsub : ({b, d} : Finset V) ⊆ Finset.univ.filter (fun x => G.Adj a x ∧ G.Adj c x) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp [h1, h2.symm]
      · simp [h4.symm, h3]
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hbd] at this
    omega
  · rintro ⟨a, c, hac, hcard⟩
    obtain ⟨b, hb, d, hd, hbd⟩ := Finset.one_lt_card.mp hcard
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hd
    exact ⟨a, b, c, d, G.ne_of_adj hb.1, hac, G.ne_of_adj hd.1, (G.ne_of_adj hb.2).symm, hbd,
      G.ne_of_adj hd.2, hb.1, hb.2.symm, hd.2, hd.1.symm⟩
