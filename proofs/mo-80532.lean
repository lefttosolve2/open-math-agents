import OMAStatements.S_mo_80532

namespace OMAPf
open OMA.S_mo_80532

abbrev A0 : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2)}

abbrev G0 : Finset (LeafVertex 3 × LeafVertex 3) :=
  {(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr (2, none))}

theorem hA0 : ∀ e ∈ A0, e.1 ≠ e.2 ∧ e.swap ∉ A0 := by decide

theorem out_sum : (∑ v : Fin 3, out A0 v) - 1 = 1 := by decide

theorem out_zero : ∀ v : Fin 3, out A0 v = 0 → v = 2 := by decide

theorem out_le : ∀ v : Fin 3, out A0 v ≤ 1 := by decide

theorem img1 : ∀ a ∈ A0, ((Sum.inl a.1, Sum.inl a.2) : LeafVertex 3 × LeafVertex 3) ∈ G0 := by
  decide

theorem gadget_sub : gadget A0 ⊆ G0 := by
  intro e he
  simp only [gadget, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at he
  rcases he with (⟨a, ha, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨vk, hvk, rfl⟩
  · exact img1 a ha
  · obtain rfl := out_zero v hv
    decide
  · have := out_le vk.1
    omega

theorem gadget_sub' : gadget A0 ⊆ G0 := by decide

theorem cut_mono {n : ℕ} {G H : Finset (LeafVertex n × LeafVertex n)} (h : G ⊆ H)
    (t : Finset (LeafVertex n)) : cut G t ≤ cut H t := by
  unfold cut
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem cut_G0 (t : Finset (LeafVertex 3)) : cut G0 t ≤ 2 := by
  unfold cut
  by_cases h1 : (Sum.inl 1 : LeafVertex 3) ∈ t
  · calc _ ≤ ({(Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr (2, none))} :
          Finset (LeafVertex 3 × LeafVertex 3)).card := by
          apply Finset.card_le_card
          intro e he
          simp only [G0, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at he ⊢
          rcases he with ⟨rfl | rfl | rfl, h2, h3⟩ <;> simp_all
      _ ≤ 2 := Finset.card_le_two
  · calc _ ≤ ({(Sum.inl 0, Sum.inl 1), (Sum.inl 2, Sum.inr (2, none))} :
          Finset (LeafVertex 3 × LeafVertex 3)).card := by
          apply Finset.card_le_card
          intro e he
          simp only [G0, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at he ⊢
          rcases he with ⟨rfl | rfl | rfl, h2, h3⟩ <;> simp_all
      _ ≤ 2 := Finset.card_le_two

end OMAPf

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_80532.main) := by
  intro h
  obtain ⟨-, -, h3⟩ := h 3 OMAPf.A0 OMAPf.hA0
  have hR : ∃ s : Finset (Fin 3), 2 ≤ s.card ∧ ∀ e ∈ OMAPf.A0, e.1 ∉ s ∨ e.2 ∉ s :=
    ⟨{0, 2}, by decide, by decide⟩
  obtain ⟨t, ht⟩ := ((h3 2).1).2 hR
  have hc : OMA.S_mo_80532.cut (OMA.S_mo_80532.gadget OMAPf.A0) t ≤ 2 :=
    le_trans (OMAPf.cut_mono OMAPf.gadget_sub t) (OMAPf.cut_G0 t)
  have ho := OMAPf.out_sum
  omega
